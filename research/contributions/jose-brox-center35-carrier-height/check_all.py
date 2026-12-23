#!/usr/bin/env python3
"""Finite exact fixtures for the four fixed source maps and local order ledger."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product


@dataclass(frozen=True)
class Q2:
    """a + b*rho, rho**2 = 2."""

    a: F = F(0)
    b: F = F(0)

    @staticmethod
    def from_number(value):
        return value if isinstance(value, Q2) else Q2(F(value))

    def __add__(self, other):
        other = self.from_number(other)
        return Q2(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-self.from_number(other))

    def __rsub__(self, other):
        return self.from_number(other) - self

    def __mul__(self, other):
        other = self.from_number(other)
        return Q2(self.a * other.a + 2 * self.b * other.b,
                  self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def norm(self):
        return self.a * self.a - 2 * self.b * self.b

    def __truediv__(self, other):
        other = self.from_number(other)
        n = other.norm()
        assert n
        return self * Q2(other.a / n, -other.b / n)

    def __rtruediv__(self, other):
        return self.from_number(other) / self

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        out = Q2(F(1))
        for _ in range(exponent):
            out *= self
        return out


zero = Q2()
rho = Q2(F(0), F(1))
d = 7 - 4 * rho
Gamma = 3 * d**2
b = 12 - 7 * rho
theta = -1
R = (Q2(F(-1)), -b)
T = (zero, zero)
assert b**2 == Q2(theta) - Gamma / theta
assert Gamma.norm() == 51**2


def on_curve(P, c):
    return P is None or P[1]**2 == P[0]**3 + c * P[0]


def add(P, Q, c):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u and y + v == zero:
        return None
    if x == u:
        assert y == v
        m = (3*x*x + c)/(2*y)
    else:
        m = (v-y)/(u-x)
    xx = m*m - x - u
    yy = m*(x-xx) - y
    result = (xx, yy)
    assert on_curve(result, c)
    return result


def multiply(n, P, c):
    if n < 0:
        assert P is not None
        return multiply(-n, (P[0], -P[1]), c)
    result = None
    for _ in range(n):
        result = add(result, P, c)
    return result


def phi(P):
    x, y = P
    return (x - Gamma/x, y * (1 + Gamma/x**2))


def psi(P):
    if P is None or P == T:
        return None
    X, Y = P
    sigma = Y/X
    q = X - 4*Gamma/X
    out = (sigma**2/4, sigma*q/8)
    assert on_curve(out, -Gamma)
    return out


def root_U(e, H):
    if H is None:
        assert e == 1
        return Q2(F(1))
    X, Y = H
    sig = Y/X
    q = X - 4*Gamma/X
    assert q*q == sig**4 - 16*Gamma
    return sig/2 if e == 0 else (q - 2*b*sig)/(sig*sig - 4*theta)


def finite_sources():
    R1 = phi(R)
    assert on_curve(R, -Gamma) and on_curve(R1, 4*Gamma)
    assert psi(R1) == multiply(2, R, -Gamma)
    seen = set()
    count = at_identity = 0
    for n in range(-6, 7):
        if not n:
            continue
        e = n % 2
        H = multiply((n-e)//2, R1, 4*Gamma)
        C0 = add(psi(H), R if e else None, -Gamma)
        assert C0 == multiply(n, R, -Gamma)
        U = root_U(e, H)
        assert C0[0] == theta**e * U**2
        for torsion in (False, True):
            C = add(C0, T if torsion else None, -Gamma)
            assert C is not None and all(x != zero for x in C)
            x, y = C
            if torsion:
                assert x == -Gamma/C0[0]
            slope = y/x
            g = 1 - Gamma/x**2
            assert slope**2 == x*g
            if torsion:
                squared = (slope*U)**2/Gamma
                t = (slope*U).norm()/51
            else:
                squared = (slope/U)**2
                t = (slope/U).norm()
            assert squared == (-1)**(e+torsion)*g
            assert t and t*t == g.norm()
            seen.add((e, torsion))
            count += 1
            at_identity += int(H is None)
    assert seen == set(product((0, 1), (False, True)))
    assert (count, at_identity) == (24, 2)
    return count, at_identity


def finite_ledgers():
    count = 0
    for z, b_order, u in product(range(9), repeat=3):
        j = z + b_order + u
        assert int(z > 0) - int(z == 1 and b_order == 0) <= j - int(j > 0)
        if z == 1 and b_order == 0:
            assert z - 2*b_order == 1
        assert int(j > 0) - int(z > 0) <= b_order + u
        count += 1

    # (multiplicity in the full pullback, deleted reduced coefficient, order)
    cases = [(m, r, v)
             for m, r in ((0, 0), (1, 0), (2, 0), (3, 0), (2, 1), (3, 1))
             for v in range(4)]
    residual = 0
    for rows in product(cases, repeat=3):
        full = sum(m*v for m, r, v in rows)
        removed = sum(r*v for m, r, v in rows)
        assert removed <= full - int(full > 0)
        residual += 1
    assert (count, residual) == (729, 13824)
    return count, residual


if __name__ == "__main__":
    sources, identity = finite_sources()
    simple, residual = finite_ledgers()
    print("exact branch labels:", sources, "including H=O:", identity)
    print("finite contact ledgers:", simple)
    print("finite pullback-residual ledgers:", residual)
    print("exact finite checks passed")
