"""Shortfall for three records, including the square meeting the origin."""

from constants import I, K, beta, c, eT, ell, j0, r
from intervals import SCALE, imax

zero, one = I(0), I(1)


class Jet:
    """Value and both first partial derivatives over a rectangle."""

    def __init__(self, v, x=zero, y=zero):
        self.v = v if isinstance(v, I) else I(v)
        self.x, self.y = x, y

    def __add__(self, b):
        if not isinstance(b, Jet):
            b = Jet(b)
        return Jet(self.v + b.v, self.x + b.x, self.y + b.y)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.x, -self.y)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Jet):
            b = Jet(b)
        return Jet(
            self.v * b.v, self.x * b.v + self.v * b.x, self.y * b.v + self.v * b.y
        )

    __rmul__ = __mul__

    def exp(self):
        e = self.v.exp()
        return Jet(e, e * self.x, e * self.y)

    def pospart(self):
        if self.v.hi <= 0:
            return Jet(0)
        if self.v.lo >= 0:
            return self
        # Slopes on both sides of the kink bound all one-dimensional secants.
        return Jet(
            imax(zero, self.v),
            I.raw(min(0, self.x.lo), max(0, self.x.hi)),
            I.raw(min(0, self.y.lo), max(0, self.y.hi)),
        )


def loss(x, y, synchronous, recover):
    X, Y = x.exp(), (-y).exp()
    u = (-x).exp()
    Q = ((1 - u) * (3 - 2 * r) - (1 - u * u) * (r / 2) + x * r**2) * r**3
    W = ((X - 1) * (1 - u) - (X - 1 - x) * r) * (3 * r**4)
    old = (
        3 * Q
        + (u - u * Y) * (2 * r**3 * c)
        - ((x + y * I("1/3")).exp() - 1) * (3 * (r**2 - r**4 * c))
        + ((2 * x + y).exp() - 1) * r**3
        - W
    )
    # Integral of K u(1-u) between x and x+y.
    smooth = (3 * (1 - u) * (1 - u) + 2 * (u - u * Y) - (u * u - u * u * Y * Y)) * K
    smooth += X * (y.exp() - 1) * (K * c * r)
    boost = x * ((6 - 3 * r if recover else 6) * j0) + y * (2 * j0)
    boost += ((X - 1) * 3 + y * one.exp()) * (I("7/25") * (1 - eT) ** 2 * r**4)
    if synchronous:
        old -= (
            X * ((1 - u) * (2 * r) - (1 - u * u) * (r**2 / 2)) * (3 * r**3)
            - (2 * x + y).exp() * x * r**3
        )
        gap = (
            Jet(6 + c - 6 * r)
            - X * (9 * r - 6 * r**2)
            - (Jet(4) + X * (3 * r)) * (c / 2)
        )
    else:
        gap = Jet(6 + c - 6 * r) - X * (3 * r) - (Jet(4) + X * (3 * r)) * (c / 2)
    return old + smooth + boost + (-gap).pospart() * x * (r**3 * c)


def midpoint(v):
    z = (v.lo + v.hi) // 2
    return I.raw(z, z)


def check_three():
    small = I(".002")
    # The synchronous bracket is positive on the boost window in the
    # smaller rectangle, and 2x+y < 1 throughout the deduction rectangle.
    if (3 * (2 * r * eT - r**2 * eT**2) * I("-.41").exp() - 1).lo <= 0:
        raise ArithmeticError("boost recovery")
    Jx = lambda a: Jet(a, one, zero)
    Jy = lambda a: Jet(a, zero, one)
    sq = I(0, ".002")

    # Naive derivatives on the whole square may need subdivision.
    def visit(x, y, mode):
        if (x + y).lo > SCALE:
            return 1
        sync = mode != "arbitrary" and x.hi <= I(".21").hi and y.hi <= I(".30").hi
        rec = sync and y.hi <= I(".20").hi
        L = loss(Jx(x), Jy(y), sync, rec)
        if mode == "origin":
            if max(L.x.hi, L.y.hi) <= (-beta / small).lo:
                return 1
        else:
            cx, cy = midpoint(x), midpoint(y)
            value = loss(Jet(cx), Jet(cy), sync, rec).v
            upper = value + L.x * (x - cx) + L.y * (y - cy)
            target = ell if mode == "arbitrary" else -beta
            if min(upper.hi, L.v.hi) <= target.lo:
                return 1
        v = x if x.hi - x.lo >= y.hi - y.lo else y
        if v.hi - v.lo < SCALE // 10**9:
            raise ArithmeticError(
                f"{mode}: x={x}, y={y}, loss={L.v}, dx={L.x}, dy={L.y}"
            )
        mid = midpoint(v).lo
        halves = [I.raw(v.lo, mid), I.raw(mid, v.hi)]
        return sum(visit(h, y, mode) if v is x else visit(x, h, mode) for h in halves)

    origin = loss(Jet(zero), Jet(zero), True, True).v
    if (origin.lo, origin.hi) != (0, 0):
        raise ArithmeticError("loss must vanish at the origin")
    # Every summand is identically zero at (0,0); the derivative estimate
    # implies -beta once either coordinate reaches 1/500.
    total = visit(sq, sq, "origin")
    edgesx = ["0", ".002", ".21", "1"]
    edgesy = ["0", ".002", ".2", ".3", "1"]
    for xa, xb in zip(edgesx, edgesx[1:]):
        for ya, yb in zip(edgesy, edgesy[1:]):
            x, y = I(xa, xb), I(ya, yb)
            total += visit(x, y, "arbitrary")
            if xa != "0" or ya != "0":
                total += visit(x, y, "cover")
    print(f"Three records: both shortfall estimates passed on {total} boxes.")


if __name__ == "__main__":
    check_three()
