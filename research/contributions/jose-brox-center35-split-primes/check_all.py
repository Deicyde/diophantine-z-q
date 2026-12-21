"""Replay the small good-reduction counts used in the split-prime proof."""

def prime(p):
    return p >= 2 and all(p % d for d in range(2, p) if d*d <= p)


def main():
    for p, roots, expected in ((7, (3, 4), (8, 8)), (41, (17, 24), (34, 50))):
        assert prime(p)
        assert tuple(r for r in range(p) if r*r % p == 2) == roots
        assert any(i*i % p == p-1 for i in range(p)) == (p == 41)
        counts = []
        for r in roots:
            gamma = 3*(7-4*r)**2 % p
            assert 64*gamma**3 % p != 0
            x_r, y_r = -1, -(12-7*r)
            assert (y_r*y_r-x_r**3+gamma*x_r) % p == 0
            counts.append(1+sum((y*y-x**3+gamma*x) % p == 0
                                for x in range(p) for y in range(p)))
        assert tuple(counts) == expected
        traces = tuple(p+1-n for n in counts)
        if p == 7:
            assert traces == (0, 0)
        else:
            assert traces == (8, -8)
            for t in traces:
                disc = t*t-4*p
                assert disc == -100 and (disc//4) % 8 == 7
    print("Both marked slots at 7 and 41 verified.")


if __name__ == "__main__":
    main()
