"""Exact finite reduction certificates for the alternate Center 35 carrier."""
from math import gcd, isqrt

INFINITY = None


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def prime_divisors(n):
    result = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


class ResidueField:
    """F_p or F_p[rho]/(rho^2 - 2); elements are pairs of residues."""
    def __init__(self, p):
        self.p = p
        self.zero = (0, 0)

    def e(self, a, b=0):
        return a % self.p, b % self.p

    def add(self, x, y):
        return self.e(x[0] + y[0], x[1] + y[1])

    def sub(self, x, y):
        return self.e(x[0] - y[0], x[1] - y[1])

    def scale(self, n, x):
        return self.e(n * x[0], n * x[1])

    def mul(self, x, y):
        a, b = x
        c, d = y
        return self.e(a * c + 2 * b * d, a * d + b * c)

    def div(self, x, y):
        a, b = y
        return self.mul(x, self.scale(pow(a*a - 2*b*b, -1, self.p), (a, -b)))


def on_curve(F, c, P):
    x, y = P
    return F.mul(y, y) == F.mul(x, F.add(F.mul(x, x), c))


def add_point(F, c, P, Q):
    if P is INFINITY:
        return Q
    if Q is INFINITY:
        return P
    x, y = P
    a, b = Q
    if x == a:
        if F.add(y, b) == F.zero:
            return INFINITY
        slope = F.div(F.add(F.scale(3, F.mul(x, x)), c), F.scale(2, y))
    else:
        slope = F.div(F.sub(b, y), F.sub(a, x))
    s = F.sub(F.sub(F.mul(slope, slope), x), a)
    return s, F.sub(F.mul(slope, F.sub(x, s)), y)


def multiply(F, c, n, P):
    Q = INFINITY
    for bit in bin(n)[2:]:
        Q = add_point(F, c, Q, Q)
        if bit == "1":
            Q = add_point(F, c, Q, P)
    return Q


def point_count(p, c, squares):
    # #E(F_p) = 1 + sum_x (# y with y^2 = x^3 + c*x).
    result = p + 1
    for x in range(p):
        rhs = (x*x % p + c) * x % p
        if rhs:
            result += 1 if squares[rhs] else -1
    return result


def quadratic_residues(p):
    result = bytearray(p)
    for y in range(1, (p+1)//2):
        result[y*y % p] = 1
    return result


def split_data(p, expected):
    assert prime(p) and p not in (2, 3, 17)
    F = ResidueField(p)
    squares = quadratic_residues(p)
    for root, group_order, point_order in expected:
        assert root**2 % p == 2
        c = F.e(-3 * (7-4*root)**2)
        P = F.e(-1), F.e(-12+7*root)
        T = F.zero, F.zero
        assert c != F.zero and on_curve(F, c, P)
        assert point_count(p, c[0], squares) == group_order
        assert group_order % point_order == 0
        assert multiply(F, c, point_order, P) is INFINITY
        for ell in prime_divisors(point_order):
            assert multiply(F, c, point_order // ell, P) is not INFINITY
        if p in (7, 1249):
            assert multiply(F, c, point_order // 2, P) == T
        print(p, root, group_order, point_order)


def main():
    split_data(7, [(3, 8, 8), (4, 8, 8)])
    split_data(41, [(17, 34, 17), (24, 50, 5)])
    split_data(1249, [(50, 1280, 80), (1199, 1280, 80)])
    p = 5527441
    assert p == 1065**2 + 2096**2
    assert (1065 % 16, 2096 % 16, 1065 % 7, 2096 % 7) == (9, 0, 1, 3)
    assert pow(3, (p-1)//2, p) == 1 and pow(17, (p-1)//2, p) == p-1
    assert gcd(5529572*5525312, 3*7*17) == 1
    split_data(p, [(1851312, 5525312, 86333), (3676129, 5529572, 1382393)])
    assert 5525312 == 64*86333 and 5529572 == 4*1382393
    assert gcd(86333, 1382393) == 1

    p = 307
    assert prime(p) and pow(2, (p-1)//2, p) == p-1
    assert pow(17, (p-1)//2, p) == 1
    F = ResidueField(p)
    c = F.scale(-3, F.mul(F.e(7, -4), F.e(7, -4)))
    P = F.e(-1), F.e(-12, 7)
    T = F.zero, F.zero
    assert c != F.zero and on_curve(F, c, P)
    assert multiply(F, c, 77, P) == T
    assert multiply(F, c, 154, P) is INFINITY
    for ell in prime_divisors(154):
        assert multiply(F, c, 154 // ell, P) is not INFINITY
    print("307 inert: [77]R = T, order(R) = 154")


if __name__ == "__main__":
    main()
