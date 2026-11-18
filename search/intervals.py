"""Rational interval arithmetic on a fixed decimal lattice, including exp."""

from fractions import Fraction
from functools import lru_cache

SCALE = 10**30


def ceildiv(a, b):
    return -((-a) // b)


class Interval:
    __slots__ = ("lo", "hi")

    @staticmethod
    def raw(lo, hi):
        obj = object.__new__(Interval)
        obj.lo, obj.hi = lo, hi
        return obj

    def __init__(self, a, b=None):
        if isinstance(a, float) or isinstance(b, float):
            raise TypeError("use rational endpoints")
        a, b = Fraction(a), Fraction(a if b is None else b)
        if a > b:
            raise ValueError("reversed interval")
        self.lo = a.numerator * SCALE // a.denominator
        self.hi = ceildiv(b.numerator * SCALE, b.denominator)

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        return self.raw(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return self.raw(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        vals = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return self.raw(min(vals) // SCALE, ceildiv(max(vals), SCALE))

    __rmul__ = __mul__

    def inv(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval contains zero")
        return self.raw(SCALE * SCALE // self.hi, ceildiv(SCALE * SCALE, self.lo))

    def __truediv__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        return self * other.inv()

    def __rtruediv__(self, other):
        return other * self.inv()

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("nonnegative integer powers only")
        if n == 0:
            return Interval(1)
        if n == 1:
            return self
        return self ** (n // 2) * self ** (n - n // 2)

    def exp(self):
        return self.raw(exp_at(self.lo).lo, exp_at(self.hi).hi)

    def __repr__(self):
        return f"[{Fraction(self.lo,SCALE)}, {Fraction(self.hi,SCALE)}]"


@lru_cache(maxsize=32768)
def exp_at(x):
    if x < 0:
        return exp_at(-x).inv()
    # Once subsequent term ratios are at most 1/2, twice the first
    # omitted term bounds the entire positive Taylor tail.
    term = total = Interval(1)
    a = Interval.raw(x, x)
    for i in range(1, 200):
        term = term * a / i
        if 2 * x <= (i + 1) * SCALE and term.hi < 5:
            return Interval.raw(total.lo, total.hi + 2 * term.hi)
        total = total + term
    raise ArithmeticError("Taylor range exceeded")


def imax(*xs):
    return Interval.raw(max(x.lo for x in xs), max(x.hi for x in xs))


def positive(x, label):
    if x.lo <= 0:
        raise ArithmeticError(f"{label}: lower endpoint {x}")
