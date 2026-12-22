"""Exact local data and algebraic identities used in both projections."""
from fractions import Fraction as Q
from itertools import product
import re

from direct import Field, Poly, require, x
from endpoint import P, L, A0, B0, D0, FIXED, SMALL


def carrier(tex):
    p = P
    mod = p*p
    table = []
    for r in range(mod):
        if (r*r-2) % mod:
            continue
        D = (11-6*r) % mod

        def add(a, b):
            X, Y = a
            U, V = b
            n, d = (3*X**2-D, 2*Y) if a == b else (V-Y, U-X)
            require(d % p, "reduction denominator")
            slope = n*pow(d, -1, mod) % mod
            X2 = (slope**2-X-U) % mod
            Y2 = (slope*(X-X2)-Y) % mod
            require((Y2**2-X2**3+D*X2) % mod == 0, "point reduction")
            return X2, Y2

        root = ((1+r) % mod, 2*r % mod)
        point = add(root, root)
        q2 = add(point, point)
        q4 = add(q2, q2)
        q8 = add(q4, q4)
        X, Y = add(add(q8, q4), point)
        require(point[0] % p and point[1] % p and Y % p == 0 and Y and
                (3*X*X-D) % p, "order 26 or depth one")
        table.append([r % p, r, *point, X, Y])
    printed = tex.split("In the following table work\nmodulo $p^2$", 1)[1]
    body = printed.split(r"\hline", 1)[1].split(r"\end{array}", 1)[0].strip()
    require(len(table) == 2 and table == [[int(s) for s in row.split("&")]
            for row in body.split(r"\\")], "printed reductions")

    # Exact lower bounds from strict inequalities and even abscissa valuations.
    mu, N, A, B = 21, 10, 1, 20
    require(mu == 2*N+1 and 3*N-12 == 18 and 18+2*7 > Q(3*mu, 2), "scalar tag")
    thresholds = [mu+2*A, Q(mu, 2)+2*B, Q(3*mu, 2)-18]
    depths = [int(z//2)+1 for z in thresholds]
    require(depths == [12, 26, 7] and L == p**(sum(depths[:2])-1) and
            A0 == 26*L and D0 == 2*A0 and B0 == ((p**depths[2]+1)//2)*A0, "anchor depths")
    require(6+2*N == 26 and 6+2*N-4*B+2*27 == 0 and 6-4*A == 2,
            "amplifications or scaled quotient")
    for m in (1, 3, 5, 7):
        require(sorted((-m*j) % 4 for j in (1, 2, 3)) == [1, 2, 3] and
                (4*m) % 8 == 4, "valuation classes")
    return dict(lifts=table, depths=depths, exponent=N)


def scalar():
    def r(x0):
        y = 2401+105*2**20*x0**2
        return y*(y-1)*(32*y+343)

    p = P
    residues = []
    for offset in (0, 45441143):
        acc = 1
        for k in range(p):
            acc = acc*(13824*r(k)-offset) % p
            require(acc, "bad residue at 193")
        residues.append(acc)
    require(residues == [21, 67], "anchor products")
    require(r(0) == 444713220000 and r(0)//32 % 8 == 5 and
            -45441143*pow(27, -1, 8) % 8 == 3 and
            7*p**21*5*pow(3, -1, 8) % 8 == 1 and 5+9 == 14, "dyadic input")
    require((45441143 % 3)*(45441143 % 7) and P % 8 == 1 and 105 % 7 == 0 and
            2401 % 7 == 0 and 26*2-3*14 == 10, "fixed places")
    require(147456*3*Q(45441143, 13824)/32 == 45441143 and
            2*45441143*p**7 == 906526294260864827720302, "input error coefficient")
    # These are the coefficients of (S0,S1) after eliminating both shifts.
    t0, t1, t2 = x(1), x(2), x(3)
    a = 2*(t1-t0)-64
    b = a-2*(t2-t1)+64
    require(Field(a+10, b-3) == Field(-54-2*t0+2*t1, -3-2*t0+4*t1-2*t2),
            "abscissa sum")
    squares = {i*i % 7 for i in range(1, 7)}
    require(3*3 % 7 == 2 and 6 not in squares and 3 not in squares and
            {(1+s*pow(3, -1, 7)) % 7 for s in (-1, 1)} == {3, 6} and
            4-Q(1, 2) == Q(7, 2), "three shift differences")
    return dict(modulus=p, residues_checked=p, products=residues,
                gamma_double=2*45441143*p**7)


def product_display(tex):
    """Check the intermediate equality as printed, in both field projections."""
    body = tex.split(r"\label{v23:product}", 1)[1].split(r"\label{v23:local}", 1)[0]
    compact = "".join(body.split())
    require(compact.count("W_j=1+cU^4-c^3V^4+c^2F^2+c^4G^4") == 1 and
            compact.count("c^2Y_j=W_j") == 1, "ordinary weight display")
    pattern = r"vY_j=v\^2\+M\^-M\^\+([+-])\(F/c\)\^2([+-])\(G\^2\)\^2,"
    prefix = "vY_j=v^2+M^-M^+"
    require(compact.count(prefix) == 1, "unique product row")
    a, b, f, g, c = (x(i) for i in range(1, 6))
    U, V, F = c*a, c*b, c*f
    W = 1+c*U**4-c**3*V**4+c**2*F**2+c**4*g**4
    plus, minus = a**2+c*b**2, a**2-c*b**2

    def evaluate(display):
        matches = re.findall(pattern, display)
        require(len(matches) == 1, "ordinary product syntax")
        sign = {"+": 1, "-": -1}
        i, j = (sign[z] for z in matches[0])
        # Multiply vY_j by c^4, with v = c^-2. Either inverse system
        # places the extra c in one member of the product.
        return 1+c**4*(c*minus*plus+i*f**2+j*g**4)

    require(evaluate(compact) == W, "ordinary product signs")
    rejected = 0
    for i, j in [("-", "+"), ("+", "-"), ("-", "-")]:
        changed = compact.replace(prefix+"+(F/c)^2+", prefix+i+"(F/c)^2"+j)
        require(changed != compact and evaluate(changed) != W, "missed product mutation")
        rejected += 1
    return rejected


def identities():
    # In the two linear systems first absorb one c in the scaled register.
    a, b, c = x(1), x(2), x(3)
    plus, minus = a**2+c*b**2, a**2-c*b**2
    require(plus+minus == 2*a**2 and plus-minus == 2*c*b**2 and
            c**5*plus*minus == c*(c*a)**4-c**3*(c*b)**4, "factor split")
    for sign in (-1, 1):
        require((a+b+sign*(a-b)) == 2*(a if sign == 1 else b), "split inverse")
    # Clear common denominators for the cubic error after imposing s_m L and s_n G_s.
    n, m, z, S = (x(i) for i in range(1, 5))
    ml = (m+2*S)*z+2*S*m
    left = n*(ml**2-(m*z)**2+4*S**2*m**2)-16*S**2*m*ml
    B = 2*S*z+2*S*m+m*z
    right = n*B**2-2*(4*S)*(2*S*m)*B+n*(2*S*m)**2-n*(m*z)**2
    require(left == right, "cleared Delta formula")
    y, z, n = x(1), x(2), x(3)
    t = n*z+y-1
    require((t+1)**2-2*n*z*(t+1)+z**2-1 == y**2-(n**2-1)*z**2-1, "Pell")
    # The ratios in the projective map. Remove the common denominator
    # (1+e)(u+v) and the nonzero s in the factored row.
    e, u, v = x(1), x(2), x(3)
    Ap, Am = (1+e)+(1-e), (1+e)-(1-e)
    Bp, Bm = (u+v)+(u-v), (u+v)-(u-v)
    require(Ap*Bm*u*e == Am*Bp*v and (1-e)*(1+e) == 1-e**2 and
            (u-v)*(u+v) == u**2-v**2, "projective pole map")
    # Norm identity on the second conic.
    A, B, g = x(1), x(2), x(3)
    q = A**2+g*B**2
    require(g*(q-A**2) == (g*B)**2, "second conic norm substitution")
    # Halving on E_D after eliminating each r_i^2 by the symmetric sums.
    r, s, t, X = x(1), x(2), x(3), x(4)
    S = r+s+t
    u = r*s+r*t+s*t
    require((X+r**2)*(X+s**2)*(X+t**2)-(r*s*t-S*X)**2 == X*(X-u)**2, "halving")
    for D, a, b, k in ((21, 28, 98, 2), (21*113, 23548, 3595130, 58)):
        require(b**2 == a**3-D**2*a and a == 7*k**2 and b, "point example")
    require(pow(113, 3, 7) == pow(7, 56, 113) == 1 and 113 % 8 == 1,
            "mutual residue example")
    return dict(point_examples=2, halving=True, field_factors=3, pell=True,
                projective_pole=True, second_norm=True)


def val(t, p):
    t = Q(t)
    if not t:
        return float("inf")
    n, d = abs(t.numerator), t.denominator
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def local_square(t, p):
    if not t:
        return True
    v = val(t, p)
    unit = t/Q(p)**v
    if p == 2:
        return not v % 2 and unit.numerator % 8 == unit.denominator % 8
    return not v % 2 and pow(unit.numerator*unit.denominator, (p-1)//2, p) == 1


def tower():
    """Regression cases on rational local parameters, separate from the proof."""
    a = Q(25, 16)
    counts = dict(fixed=0, first=0, second=0, third=0, fresh=0, zero=0, polar=0)

    def test(w, W, p):
        require(w != a and W not in (0, 1, a), "tower exceptional fiber")
        q = w*(w-1)/(w-a)
        S = 1+(w-Q(9, 16))*(W-1)
        J = W*(W-1)/(W-a)
        c = S*S/J
        require(c and 16*S == 25+16*w*W-16*w-9*W and local_square(q*W, p),
                "tower equations")
        return c, q

    for p, d in product(FIXED, (6, 10)):
        w, W = a+p**(2*d), a+p**(2*d+2)
        c, q = test(w, W, p)
        require(c > 0 and val(c, p) > 0 and
                all(local_square(t, p) for t in (q, W, W-1, c)), "fixed square box")
        counts["fixed"] += 1

    for p in SMALL:
        for unit in (1, 2, 3, 5):
            for d in (1, 3, 5):
                t = p**d*unit
                for tag, w in (("first", t), ("second", 1+t), ("fresh", a+t),
                               ("polar", Q(1, t))):
                    q = w*(w-1)/(w-a)
                    # Choose W of valuation one with qW square, even at a fresh prime.
                    W = Q(p)**(val(q, p)+1)/q
                    c, _ = test(w, W, p)
                    depth = val(c, p)
                    require(depth % 2 and (depth > 0) == (tag == "fresh"), "odd cover")
                    if tag in ("first", "second") and d == 1:
                        require(depth == -1 and val(q, p) == 1, "designated prime")
                    counts[tag] += 1
                c, q = test(a+p**(2*d), 1+t, p)
                require(val(c, p) == -d and local_square(q, p), "third list")
                counts["third"] += 1
                for w in (Q(0), Q(1)):
                    for W in (Q(1, t), Q(1+t)):
                        c, q = test(w, W, p)
                        require(q == 0 and val(c, p) == -d, "zero inner branch")
                        counts["zero"] += 1
    return counts


def verify(tex):
    return dict(carrier=carrier(tex), scalar=scalar(), identities=identities(),
                product_corruptions_rejected=product_display(tex), local_regressions=tower())
