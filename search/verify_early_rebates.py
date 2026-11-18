"""Independent rational checks of the numerical bounds in the appendix."""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from constants import beta, G, H, I, K, T, U, b2, c, eT, j0, opening, r, rho
from intervals import SCALE, imax, positive

zero, one = I(0), I(1)
jmax = imax(K / 4, K * eT * (1 - eT) + j0)
E0 = I("3/500").exp()


def boost_p(y):
    return y / 2 + y**2 / (8 * c) + y**3 / (16 * c**2) + 5 * y**4 / (128 * c**3)


def mul_poly(a, b):
    out = {}
    for i, ai in a.items():
        for j, bj in b.items():
            out[i + j] = out.get(i + j, zero) + ai * bj
    return out


def early_integral(poly):
    # Laurent monomials in u=exp(-s), integrated from 0 to T.
    return sum(
        (a * ((1 - (-T * i).exp()) / i if i else T) for i, a in poly.items()), zero
    )


def two_records():
    # On the early window Y=(1-u)/2+j0/(r^3 c u).
    y = {0: I("1/2"), 1: I("-1/2"), -1: j0 / (r**3 * c)}
    power, poly = {0: one}, {}
    for coeff in (I("1/2"), 1 / (8 * c), 1 / (16 * c**2), 5 / (128 * c**3)):
        power = mul_poly(power, y)
        for i, a in power.items():
            poly[i] = poly.get(i, zero) + coeff * a
    yT = (1 - eT) / 2 + j0 / (r**3 * c * eT)
    pT, area = boost_p(yT), early_integral(poly)
    positive(area - pT**2, "two-date selector")
    gain = r**2 * early_integral(mul_poly(poly, {1: 2 * (1 + c) * r, 0: I(-1)}))
    positive(gain - I(".00008710506"), "two-date gain")
    positive(I(".00008710506") - b2, "two-date target")
    loss = (
        2 * r**2 * (2 * (1 + c) * r - 1) * pT
        + r**2 * I(".02").exp() * area
        + 2 * r**3 * (1 - eT) * I(".02").exp() * (yT + c * pT)
    )
    positive(I(".008") - loss, "two-date erasures")
    positive(I(".008") * I(".02") - b2, "large two-record overlap")
    positive((1 + c) - I(".02").exp() * (1 + pT), "new mass at most A")
    print("Two records: integrated gain, selector and erasure bounds passed.")


def local():
    positive(I(".444210995037080") - rho, "upper endpoint")
    positive(rho - I(".444210995037079"), "lower endpoint")
    positive(I("4/9") - I(".444210995037080"), "four ninths")
    positive(opening - c, "piece price floor")
    positive(opening - G - 3 * b2, "single record cover")
    for i in range(1000):
        s = I(F(i, 1000), F(i + 1, 1000))
        u = (-s).exp()
        a, lam = r * u, r / u
        j = K * u * (1 - u) + (j0 if i < 182 else zero)
        y = (1 - u) / 2 + (j0 / (r**3 * c * u) if i < 182 else zero)
        positive(c - y, "Y < c")
        positive(1 - a - 2 * y, "2Y <= 1-a")
        positive((1 - a) ** 2 - c * y, "cY < (1-a)^2")
        z = r**3 * u * (2 - a)
        positive(r**2 / 2 + r**3 * c * (u - r) - z - j - I(".004"), "two-record slack")
        positive(lam - (z + j) / a, "first slope below lambda")
    positive(r**2 / 2 - r**3 * c, "quadratic slack")
    print("Constants: strict ratio interval and 1,000 local date boxes passed.")


def triples():
    # Sum the lower kernel over cells into each of its 135 sections.
    n, step = 135, I("1/500")
    exp_right = [(-(i + 1) * step).exp() for i in range(n)]
    weights = []
    for i in range(n):
        a = i * step
        fraction = 2 * (1 + c / (2 * r)) * (1 - (-a).exp()) / (E0 * (I(".27") - a) ** 2)
        # At i=0 the exact numerator is zero.
        units = min(10**7, max(0, fraction.lo * 10**7 // SCALE))
        weights.append(I(F(units, 10**7)))
    sections = [zero for _ in range(n)]
    for i, j, h in combinations_with_replacement(range(n), 3):
        if i + j + h + 3 > n:
            continue
        k = r * (exp_right[i] + exp_right[j] + exp_right[h]) - E0
        if k.lo <= 0:
            continue
        term = weights[i] * I.raw(k.lo, k.lo) * step**2
        # Distinct permutations with each bin fixed as the first index.
        for a in {i, j, h}:
            rest = [i, j, h]
            rest.remove(a)
            sections[a] += (1 if rest[0] == rest[1] else 2) * term
    remaining = step * sum(sections, zero) - 3 * I("2/500") * imax(*sections)
    positive(r**3 * remaining - I(".00000222026"), "asynchronous triples")
    positive(I(".00000222026") - beta, "three-date target")
    print("Three-date selector: certified gain exceeds 0.00000222026.")


def harris(t, x):
    u = (-x).exp()
    V = U - c + 2 * r**3 * (u - r) - r**4 * (u**2 - r**2) / 2 + H - jmax * x
    return V, 1 - u + (u - r) / (u + (t - 1) * r) * (G - 1 + u)


def five_small(box):
    x, z, sigma, m = box
    if (
        (x + 3 * z / 5 - sigma).lo > 0
        or (x + z / 3 - m).lo > 0
        or (m - sigma).lo > 0
        or (x + z - 1).lo > 0
    ):
        return True
    u = (-x).exp()
    q = r / u
    v = 1 - q
    V, base = harris(5, x)
    elig = imax(c - x, 5 * (c - x) - 4 * (1 - (-z).exp()))
    premium = elig * r**3 * (1 - r * sigma.exp()) + 2 * r**5 * imax(
        zero, sigma - 3 * m
    ) * (sigma.exp() - m.exp())

    def joint(h):
        return v**2 + q**2 * ((h - x).exp() - 1)

    paired = v * joint(sigma) * joint(m)
    averaged = v * (v**4 + 2 * v**2 * q**2 * ((3 * z / 5).exp() - 1))
    shared = 1 - (-z).exp() - 5 * q * (1 - (-z / 5).exp())
    hits = imax(base, 1 - u + u * imax(paired, averaged, shared))
    return (5 * V + premium + hits - G).lo > 0


def certify_boxes(domain, predicate, weights=None):
    queue = [domain]
    count = 0
    weights = weights or [1] * len(domain)
    while queue:
        box = queue.pop()
        if predicate(box):
            count += 1
            continue
        j = max(range(len(box)), key=lambda i: weights[i] * (box[i].hi - box[i].lo))
        v = box[j]
        if v.hi - v.lo < SCALE // 10**9:
            raise ArithmeticError(f"unresolved box: {box}")
        mid = (v.lo + v.hi) // 2
        for part in (I.raw(v.lo, mid), I.raw(mid, v.hi)):
            queue.append(box[:j] + [part] + box[j + 1 :])
    return count


def many_records():
    for t in (5, 6, 7):

        def budget(box):
            V, hits = harris(t, box[0])
            return (t * V + hits - G).lo > 0

        certify_boxes([I("1/5" if t == 5 else 0, 1)], budget)
    for x in (zero, one):
        V, _ = harris(8, x)
        positive(V, "positive endpoint slope in record count")
        positive(8 * V + 1 - (-x).exp() - G, "eight-record endpoint")
    count = certify_boxes(
        [I(0, "1/5"), I(0, 1), I(0, 1), I(0, 1)], five_small, [10, 2, 2, 1]
    )
    print(f"Five through seven records: passed, including {count} small-overlap boxes.")
    print("Eight or more records: both endpoints passed.")


if __name__ == "__main__":
    local()
    two_records()
    triples()
    many_records()
