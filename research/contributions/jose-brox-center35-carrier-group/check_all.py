"""Exact finite arithmetic used in the rank-one carrier proof."""
from math import gcd


def ring_mul(x, y):
    a, b = x
    c, d = y
    return a*c+2*b*d, a*d+b*c


def count(p, c):
    residues = {t*t % p for t in range(1, p)}
    return p+1+sum(
        0 if y == 0 else 1 if y in residues else -1
        for y in ((x*x+c)*x % p for x in range(p))
    )


def add(p, c, P, Q):
    if P is None or Q is None:
        return P if Q is None else Q
    x, y = P
    z, w = Q
    if x == z and (y+w) % p == 0:
        return None
    n, d = (3*x*x+c, 2*y) if x == z else (w-y, z-x)
    m = n*pow(d, -1, p) % p
    X = (m*m-x-z) % p
    return X, (m*(x-X)-y) % p


def main():
    d, b = (7, -4), (12, -7)
    assert ring_mul(d, (7, 4)) == (17, 0)
    Gamma = tuple(3*t for t in ring_mul(d, d))
    assert ring_mul(b, b) == (Gamma[0]-1, Gamma[1])
    assert pow(3, 8, 17) == pow(-12, 8, 17) == 16

    mod9 = lambda x: tuple(t % 3 for t in x)
    squares = {mod9(ring_mul((x, y), (x, y))) for x in range(3) for y in range(3)}
    assert (2, 0) in squares and (1, 1) not in squares

    data = []
    for p, r in [(7, 3), (41, 17)]:
        assert r*r % p == 2
        c = -(Gamma[0]+r*Gamma[1]) % p
        assert c
        data.append(count(p, c))
        if p == 7:
            P = ((-1) % p, (-12+7*r) % p)
            assert (P[1]**2-P[0]**3-c*P[0]) % p == 0
            P2 = add(p, c, P, P)
            P4 = add(p, c, P2, P2)
            assert P4 == (0, 0) and add(p, c, P4, P4) is None
    assert data == [8, 34] and gcd(*data) == 2 and data[1] % 7 and data[0] % 41

    assert 6**2 > 4**2*2  # 7 - 4 sqrt(2) > 1
    assert 51**3 * 2**58 < 17**27
    print("squareclass constants, two reduction counts, and strict height margin verified")


if __name__ == "__main__":
    main()
