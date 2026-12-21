"""Replay the literal algebra used in the coefficient-bound note."""
from collections import Counter
from fractions import Fraction


class P:
    def __init__(self, value=0):
        self.terms = ({m: c for m, c in value.items() if c}
                      if isinstance(value, dict) else {(): value} if value else {})

    @staticmethod
    def of(value):
        return value if isinstance(value, P) else P(value)

    def __add__(self, other):
        out = Counter(self.terms)
        out.update(self.of(other).terms)
        return P(out)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + -self.of(other)

    def __rsub__(self, other):
        return self.of(other) + -self

    def __mul__(self, other):
        out = Counter()
        for m, c in self.terms.items():
            for n, d in self.of(other).terms.items():
                out[tuple(sorted(m+n))] += c*d
        return P(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = P(1)
        for _ in range(n):
            out *= self
        return out


def var(name):
    return P({(name,): 1})


def equal(a, b):
    assert not (a-b).terms


def main():
    S, Q, theta, b, Gamma = map(var, "S Q theta b Gamma".split())
    # Numerator before imposing Q²=S⁴-16Gamma and theta*b²=theta²-Gamma.
    A = S**2-4*theta
    lhs = (S*Q-8*theta*b)**2-(S**2+4*theta)*A**2
    equal(lhs-4*theta*(Q-2*b*S)**2,
          A*((Q**2-S**4+16*Gamma)-16*(theta*b**2-theta**2+Gamma)))

    L, D, a, s, t = map(var, "L D a s t".split())
    half = Fraction(1, 2)
    quarter = Fraction(1, 4)
    u, v, d, ell = s+t, s-t, D-half*a, 2*L+D+half*a
    z = D*(D-a)-quarter*a**2
    f = theta*s**2-L*(L+a)
    g = theta*t**2-L*(L+2*D)-a*D
    equal(theta*(u**2+v**2)+d**2-ell**2, 2*(f+g))
    equal(theta*u*v+ell*d-z, f-g)
    equal(d**4-z**2, D*(D-a)*a**2)

    X, u, v, d, ell, K4 = map(var, "X u v d ell K4".split())
    B = theta*u*v*d
    cubic = X**3-K4*X-(ell*X+B)**2
    factored = (X-theta*u**2)*(X-theta*v**2)*(X-d**2)
    equal(cubic-factored,
          (theta*(u**2+v**2)+d**2-ell**2)*X**2
          +(d**4-K4-(theta*u*v+ell*d)**2
            -d**2*(theta*(u**2+v**2)+d**2-ell**2))*X)
    print("five exact polynomial identities verified")


if __name__ == "__main__":
    main()
