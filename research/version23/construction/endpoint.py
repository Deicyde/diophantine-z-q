"""Exact height, contact and Pell bounds for the printed exponent ten."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, isqrt, prod

from direct import require


P = 193
S = (2, 3, 5, 7, 11, 13, 17, 37, 41, 2399)
GAMMA = S+(19, 23)
EXTRA = (P, 311, 359)
FIXED = GAMMA+EXTRA
CN = 2**68*3**16*5**16*7**4
C0 = Q(74712001, 10**6)
POSITIONS = (-77, 23, 21, -75, 51, 77)


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def E(primes):
    return prod(Q(q+1, q) for q in primes)


K = C0*CN*prod(FIXED)**2*E(FIXED)
SMALL = tuple(q for q in range(29, 98) if prime(q))
L = P**37
A0 = 26*L
D0 = 2*A0
B0 = A0*((P**7+1)//2)
T0 = Q(201, 100)*B0**3/D0
H = 51*K*E(SMALL)*179*Q(23, 20)
LEFT = H**2*T0
RIGHT = Q(9, 10)**2*B0**4


def supported(n, primes):
    # Rational inputs are allowed, with the test on both nonzero parts.
    n = Q(n)
    m = abs(n.numerator)*n.denominator
    if not m:
        return False
    for q in primes:
        while m % q == 0:
            m //= q
    return m == 1


def contacts():
    require(len(set(FIXED)) == len(FIXED) and all(map(prime, FIXED)), "prime supports")
    require(all(q in GAMMA for q in range(2, 29) if prime(q)), "small prime exceptions")
    require(prod(S) == 1857890364330 and prod(GAMMA) == 811898089212210,
            "fixed products")
    branches = [Q(0), Q(1), Q(2401), Q(-343, 32)]
    require(all(supported(a-b, S) for a, b in combinations(branches, 2)),
            "bad branch reduction")
    require(all(supported(a-b, GAMMA) for a, b in combinations(POSITIONS, 2)),
            "coincident positions")
    require(supported(1568*77+1127*32, GAMMA), "bad transformation")
    image = [Q(1127-49*b, b+77) if b != -77 else None for b in POSITIONS]
    require(image == [None]+branches+[Q(-189, 11)], "projective images")
    require(all(supported(-49-a, GAMMA) for a in branches), "slope infinity")
    require(max(1127+77, 1568+32) == 1600, "inverse height")
    for m, b, v in [(105, 0, Q(-7, 15)), (70, 1, Q(-160, 343)), (30, Q(-343, 32), Q(-15, 32))]:
        require((b-2401)/Q(5145) == v and supported(v, S), "section value")
        t = -v/m
        require(t > 0 and isqrt(t.numerator)**2 == t.numerator and
                isqrt(t.denominator)**2 == t.denominator, "section squareclass")
    require(105*49 == 5145 == 15*7**3 and 45441143 == 11*37*311*359 and
            13824 == 2**9*3**3, "input specialization")
    return dict(fixed=list(FIXED), positions=list(POSITIONS),
                images=[None if z is None else str(z) for z in image], slope_infinity=-49)


def binary_interval(value, lower, upper, scale=1000):
    # Prove lower/scale < log_2(value) < upper/scale.
    a = value.numerator**scale
    b = value.denominator**scale
    require((b << lower) < a < (b << upper), "binary interval")
    return [lower, upper, scale]


def verify():
    support = contacts()
    e0 = Q(2718, 1000)
    require(sum(Q(1, factorial(i)) for i in range(7+1)) > e0, "lower bound for e")
    require(prod(S) < e0**29 and prod(S) > 1152, "field bound")
    require(C0*CN*prod(S)**2*E(S)*29 < 2**237, "linear height")
    require(prod(EXTRA) < 2**25 and prod(EXTRA) < e0**18 and 19*2**262 < 2**270,
            "restoring omitted scalar contacts")
    require(105*2**20 < e0**19 and 2402 < e0**19 and 686 == 311+32+343 and
            5*686*(32+3*P**7) < e0**55 and 4*2**270+19+55 < 2**274,
            "input label height")
    require(prod(FIXED) < e0**52 and 1600 < e0**8 and 77 < e0**8, "ordinary heights")
    require(6+Q(5, 2)+1 < 10 and 12**2 < e0**5 and 7 < e0**2 and 128 < e0**5,
            "aggregate logarithms")
    require(54+3*Q(3, 2)+(2+2*Q(3, 2))+(2+4*Q(3, 2))+2*Q(3, 2) < 128,
            "aggregate affine map")
    require(2*2*3 == 12 and 2*(1+1+2) == 8 and 8*1000+10 < Q(1000**2, 68)
            and Q(1, 4)-Q(1, 68) == Q(4, 17), "aggregate principal parts")
    require(prime(101) and SMALL[-1] == 97 and all(not prime(i) for i in range(98, 101)),
            "Euler product cut")
    require(Q(98, 97)**448 > 97 and Q(102, 101)**448 < 101, "Euler product maximum")
    require(B0 > 2000 and 4*1000+2 < Q(1000**2, 100) and
            17*(3*(8+52*K)+5) < B0**2, "delta and empty lists")
    require(T0 < e0**508 and T0 < prod(SMALL)**4*Q(23, 20)**1792,
            "fourth root of T0")
    require(52+127 == 179 and Q(179, 100) > Q(3, 4) and
            Q(3, 4)*(2+Q(1, 448))+Q(1, 100) < 2, "exponent in w")
    require(493 == 17*3*8+85 and 493 < Q(B0**2, 10) and LEFT < RIGHT,
            "decisive endpoint inequality")
    require(Q(30, 29)**96 < 29 and Q(1, 96)+Q(1, 192) == Q(1, 64)
            and 192 < 128*(1+Q(140, 192)), "uniform height powers")
    A = 8+128*K
    require(A < 2**306 and 300*A+5000 < 2**315 and Q(128, 127)*317 < 400,
            "upper bound after nonzero input discrepancy")
    require(Q(128, 127)*(2-Q(129, 128)) == 1 and
            400+Q(129, 127)*2**274 < 2**275 and L > 8*2**275, "Pell comparison")
    return dict(contacts=support, ordinary_K=str(K), J0=str(prod(SMALL)), E0=str(E(SMALL)),
                L=str(L), D0=str(D0), B0=str(B0), T0=str(T0), H=str(H),
                left=str(LEFT), right=str(RIGHT),
                log2_left=binary_interval(LEFT, 1350749, 1350750),
                log2_right=binary_interval(RIGHT, 1350770, 1350771),
                log2_ratio=binary_interval(RIGHT/LEFT, 203, 204, 10000))
