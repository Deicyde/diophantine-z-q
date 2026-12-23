"""Finite exact regressions for the fixed-list split-sign proof.

No prime-density, packet-bound, normalization, or lifting theorem is
inferred from these cases. No files, third-party packages, or network
are used.
"""

from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm, prod


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def add(p, g, a, b):
    """Add on y^2 = x^3 - g*x modulo p. None denotes infinity."""
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % p == 0:
        return None
    if x == u:
        assert y == v
        m = (3 * x * x - g) * pow(2 * y, -1, p) % p
    else:
        m = (v - y) * pow(u - x, -1, p) % p
    z = (m * m - x - u) % p
    return z, (m * (x - z) - y) % p


def slot(p, rho):
    assert rho * rho % p == 2 and p % 4 == 1
    g = 3 * (7 - 4 * rho) ** 2 % p
    assert g
    r = (-1 % p, (7 * rho - 12) % p)
    assert (r[1] ** 2 - r[0] ** 3 + g * r[0]) % p == 0
    orbit = [None]
    for _ in range(p + 2 * isqrt(p) + 2):
        c = add(p, g, orbit[-1], r)
        if c is None:
            break
        orbit.append(c)
    else:
        raise AssertionError("orbit exceeded the Hasse bound")
    assert len(orbit) % 4 == 0 and orbit[len(orbit) // 2] == (0, 0)
    assert len(orbit) == len(set(orbit))
    return g, orbit


def angular(p, g, c):
    if c is None:
        return 1
    if c == (0, 0):
        return -pow(g, -1, p) % p
    x, y = c
    assert x and y  # No other point of order two occurs in the marked group.
    result = (1 - g * pow(x * x, -1, p)) % p
    assert result
    return result


def centres(p, slots, n, tau):
    return [(g, add(p, g, orbit[n % len(orbit)], tau)) for g, orbit in slots]


def signs():
    data = {}
    fixtures = {1249: (80, 80), 1801: (52, 156)}
    for q, orders in fixtures.items():
        assert prime(q)
        rho = min(r for r in range(q) if r * r % q == 2)
        slots = [slot(q, root) for root in (rho, q - rho)]
        assert tuple(sorted(len(orbit) for _, orbit in slots)) == orders
        data[q] = slots
    p = 1801
    assert min(r for r in range(p) if r * r % p == 2) == 813
    assert [g for g, _ in data[p]] == [535, 1752]
    assert [len(orbit) for _, orbit in data[p]] == [156, 52]
    c = centres(p, data[p], 26, None)
    assert [point for _, point in c] == [(1681, 1783), (0, 0)]
    a, b = [angular(p, g, point) for g, point in c]
    assert (a, b) == (293, 1654)
    assert a * b % p == 153 == 823 ** 2 % p
    assert pow(153, (p - 1) // 4, p) == p - 1

    # These are finite labels, not a prime packet satisfying the theorem's bound.
    qs = (1249, 1801)
    modulus = lcm(*(len(orbit) for p in qs for _, orbit in data[p]))
    roots = {p: {r*r % p: r for r in range(1, p)} for p in qs}
    vectors = set()
    admissible = [0, 0]
    for n, tau in product(range(modulus), (None, (0, 0))):
        v = []
        for p in qs:
            a, b = [angular(p, g, point) for g, point in centres(p, data[p], n, tau)]
            u = a * b % p
            if u not in roots[p]:
                break  # Only potentially realizable labels contribute.
            r = roots[p][u]
            char = pow(u, (p - 1) // 4, p)
            assert char in (1, p - 1)
            assert char == pow(r, (p - 1) // 2, p) == pow(p-r, (p - 1) // 2, p)
            v.append(1 if char == 1 else -1)
        if len(v) == len(qs):
            admissible[n % 2] += 1
            vectors.add(tuple(v))
    assert modulus == 3120 and admissible == [3120, 3120]
    assert tuple(sorted(vectors)) == ((-1, -1), (-1, 1), (1, -1), (1, 1))
    return 2 * modulus, tuple(admissible), tuple(sorted(vectors))


def vq(a, q):
    a = F(a)
    assert a
    result = 0
    n, d = abs(a.numerator), a.denominator
    while n % q == 0:
        n //= q
        result += 1
    while d % q == 0:
        d //= q
        result -= 1
    return result


def contact_square():
    shifts = (1, 3, 7)
    count = 0
    for A, ell, f, kappa in product(
        (F(-2), F(1, 3), F(5, 7)),
        (F(-7, 3), F(1), F(13, 11)),
        (F(-2), F(1, 3), F(8, 5)),
        (F(-13, 5), F(7, 3)),
    ):
        Q = (ell * f) ** 2
        P = (ell ** 2 - Q) / (4 * A)
        N = tuple(a * A + P / a + ell for a in shifts)
        if not all(N):
            continue
        B = kappa * N[0] * N[1] / N[2]
        chi = kappa * F(shifts[0] * shifts[1], shifts[2])
        delta = F(1)
        for a, Ni in zip(shifts, N):
            pair = (1 + 2*a*A/ell + f) * (1 + 2*a*A/ell - f)
            assert 4*a*A*Ni == ell**2 * pair
            delta *= pair
        assert chi * delta / (A * B) == (8*shifts[0]*shifts[1]*A*N[2] / ell**3)**2
        assert all((vq(delta, q) - vq(A * B, q) + vq(chi, q)) % 2 == 0
                   for q in (13, 17, 401))
        count += 1
    assert count == 54
    return count


def coefficient_orders():
    # 307 is just a distinct sample prime. This is not a coefficient search.
    ell = 307
    packet = (1249, 1801)
    total = prod(packet)
    gamma = F(7**10, 1 + 120*7**10)
    chi = F(total, ell)
    mu = F(1, ell * total)
    cs = [F(a + 1) + F(1, 4*a) for a in (1, 3, 7)]
    assert cs == [F(9, 4), F(49, 12), F(225, 28)]
    B0 = F(7, 3) * chi * ell * cs[0] * cs[1] / cs[2]
    Tg0 = gamma**2 * ell**2 / B0
    C0 = -mu * ell * (B0 + Tg0)
    for q in packet:
        assert all(vq(c, q) == 0 for c in cs)
        assert vq(gamma, q) == 0
        assert tuple(vq(x, q) for x in (ell, chi, mu, B0, Tg0, C0)) == (
            0, 1, -1, 1, -1, -2
        )
    return len(packet)


if __name__ == "__main__":
    labels, admissible, vectors = signs()
    print("mixed-pole q=1801: product 153, sign -1")
    print("finite labels:", labels, "admissible even/odd:", admissible,
          "vectors:", vectors)
    print("contact identity cases:", contact_square())
    print("coefficient-order cases:", coefficient_orders())
    print("exact finite checks passed")
