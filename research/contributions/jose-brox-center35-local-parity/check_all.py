"""Replay local parity identities and bounded valuation sanity checks."""
from collections import Counter
from itertools import product


def plus(*terms):
    out = Counter()
    for expr in terms:
        out.update(expr)
    return {m: c for m, c in out.items() if c}


def neg(expr):
    return {m: -c for m, c in expr.items()}


def times(a, b):
    out = Counter()
    for (m, c), (n, d) in product(a.items(), b.items()):
        out[tuple(sorted(m + n))] += c*d
    return {m: c for m, c in out.items() if c}


def variable(name):
    return {(name,): 1}


def identities():
    A, B, T, G, Y, U, V, P, Q, K, H = map(variable, "A B T G Y U V P Q K H".split())
    sq = lambda a: times(a, a)
    delta = plus(sq(A), neg(times(B, T)))
    first, second = plus(times(A, G), times(B, Y)), plus(times(T, G), times(A, Y))
    assert times(delta, G) == plus(times(A, first), neg(times(B, second)))
    assert times(delta, Y) == plus(times(A, second), neg(times(T, first)))

    l1, l2 = times(plus(A, P), U), times(plus(A, neg(P)), V)
    r1, r2 = times(plus(A, Q), K), times(plus(A, neg(Q)), K)
    projected = plus(times(H, plus(sq(A), neg(sq(P)))),
                     neg(times(sq(K), plus(sq(A), neg(sq(Q))))))
    factored = plus(times(plus(l1, neg(r1)), l2), times(r1, plus(l2, neg(r2))),
                    times(plus(H, neg(times(U, V))), plus(sq(A), neg(sq(P)))))
    assert projected == factored

    # Cancel the whole common comparison term, not just its leading part.
    NV, MR, JJ, KK, eta, phi, muW = map(
        variable, "NV MR JJ KK eta phi muW".split())
    first = plus(MR, neg(JJ), neg(phi))
    second = plus(NV, neg(KK), neg(times(eta, phi)), neg(muW))
    assert plus(second, neg(times(eta, first))) == plus(
        NV, neg(times(eta, MR)), neg(KK), times(eta, JJ), neg(muW))
    print("4 polynomial identities verified")


def valuation_sanity():
    # Finite sanity check only, with all fractional thresholds scaled by 4.
    band = range(-16, 17)
    odd = range(-15, 16, 2)
    cases = [0, 0, 0]
    matrix_count = 0
    for s, e in product(band, odd):
        L4 = 4*s-abs(e)
        t = 2*s-abs(e)-1
        assert t % 2 == 0 and 4*t < 2*L4
        for w in band:
            h = min(w, 2*w)
            if w < 0:
                u = 2*h-3
                assert u % 2 == 1
                value = min(t, u)
                assert value < min(2*h, -2)
                assert 4*value < min(8*h, 2*L4) <= 4*h+L4
                cases[0] += 1
            elif L4 <= -4:
                assert t <= -4 and t < min(0, -2, 4*w-3)
                assert 4*t < 2*L4 <= 4*h+L4
                cases[1] += 1
            else:
                assert 4*(w-1) < min(8*h, 4*h+L4)
                cases[2] += 1
        for r, d in product(band, band):
            m4 = min(4*r-4*s-e, 4*d-4*s+e)
            assert m4 != 0
            expr = 2*s-e+2*min(2*r, e+2*d)
            assert expr == 2*s+min(4*r-e, 4*d+e) and expr % 2 == 1
            if m4 < 0:
                # Take v(delta)=2*s; higher v(delta) can only decrease this.
                gy = expr-4*s
                assert gy == 2*s+m4 < min(2*s, r+d)
            else:
                assert 4*r > L4 and 4*d > L4
            matrix_count += 1
    print(f"comparison cases: {cases}")
    print(f"matrix valuation cases: {matrix_count}")


if __name__ == "__main__":
    identities()
    valuation_sanity()
