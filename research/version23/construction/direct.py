"""Derive the 116 rows directly from the Version 23 field equations.

All scalars are integral sparse polynomials in the printed x_i. The two
components of a field polynomial are independent polynomials in that ring.
No search for a matching scale, permutation or sign is performed.
"""
from collections import defaultdict
from dataclasses import dataclass
from math import prod
from fractions import Fraction


def require(ok, why):
    if not ok:
        raise ValueError(why)


class Poly(dict):
    """Integer polynomials, keyed by the sorted tuple of indices with repetition."""

    def __init__(self, value=0):
        if isinstance(value, (int, Fraction)):
            value = {(): value}
        super().__init__((k, a) for k, a in value.items() if a)

    def __neg__(self):
        return Poly({m: -a for m, a in self.items()})

    def __add__(self, other):
        if isinstance(other, Field):
            return NotImplemented
        z = defaultdict(int, self)
        for m, a in Poly(other).items():
            z[m] += a
        return Poly(z)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, Field):
            return NotImplemented
        z = defaultdict(int)
        other = Poly(other)
        for m, a in self.items():
            for n, b in other.items():
                z[tuple(sorted(m + n))] += a*b
        return Poly(z)

    __rmul__ = __mul__

    def __pow__(self, k):
        require(type(k) is int and k >= 0, "nonintegral or negative exponent")
        return prod([self]*k, start=Poly(1))


def x(i):
    return Poly({(i,): 1})


@dataclass(frozen=True)
class Field:
    a: Poly
    b: Poly

    @staticmethod
    def of(f):
        return f if isinstance(f, Field) else Field(Poly(f), Poly())

    def bar(self):
        return Field(self.a, -self.b)

    def norm(self):
        return self.a**2 - 2*self.b**2

    def __add__(self, other):
        g = Field.of(other)
        return Field(self.a + g.a, self.b + g.b)

    __radd__ = __add__

    def __neg__(self):
        return Field(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        g = Field.of(other)
        return Field(self.a*g.a + 2*self.b*g.b, self.a*g.b + self.b*g.a)

    __rmul__ = __mul__

    def __pow__(self, k):
        require(type(k) is int and k >= 0, "field exponent")
        return prod([self]*k, start=Field.of(1))


def pair(i, scale=1):
    return Field(x(i), scale*x(i+1))


# This is the coefficient-table naming convention, not an extra set of variables.
def coordinate_order():
    def pairs(*bases):
        return [s + side for s in bases for side in "ab"]

    def pole(s, sep):
        return [s + sep + t for t in "PUVXZpq"]

    def chart(s):
        return pairs(*(s+t for t in "FGdhst"))

    names = ["x"+str(i) for i in
             (1, 2, 15, 16, 17, 18, 19, 20, 37, 50, 51, 68, 76, 86,
              99, 100, 150, 151, 155, 156, 157)]
    names += pairs("E0", "E1", "E2", "H0M", "H0P", "H1M", "H1P", "H2M", "H2P", "H", "Lt")
    names += ["ScNorm", "ScS"] + pairs("ScW", "VG0", "VG1", "VG2", "Zerror", "Zratio")
    names += ["contact"+i+"_"+t for i in "01" for t in ("partial", "root", "square")]
    names += ["cover"] + pairs("exsq0", "gS", "inputerror", "mmVG0VG1")
    names += chart("n") + ["ordinaryNorm"] + pole("ordinaryPole", "_") + ["ordinaryS"]
    names += pairs("pT", "pZ") + ["rinv"] + pole("scalarPole", "_")
    names += chart("t") + chart("z")
    names += ["slope2", "contact2_square", "contact2_root", "contact2_partial",
              "inner_inv_weight", "outer_cover", "inner_scaled_root", "linear_correction",
              "outer_linear_inv"]
    require(len(names) == len(set(names)) == 138, "coordinate ledger")
    return names


def direct_rows(reference):
    p = 193
    C = p**10
    D = Field(Poly(11), Poly(-6))
    out = {}

    def row(i, name, f):
        require(i not in out and isinstance(f, Poly) and f, f"bad row {i}")
        require(max(map(len, f)) <= 2, f"row {i} exceeds degree two")
        out[i] = (name, f)

    def both(i, name, f):
        row(i, name+".a", f.a)
        row(i+1, name+".b", f.b)

    X, X2, U, R, I = map(x, (1, 9, 13, 14, 98))
    f, S, Bsq, f2, T = pair(3), pair(5), pair(7, 2), pair(10, 2), pair(15)
    row(1, "inputSquare.definition", X**2-X2)
    row(2, "testSquare.40.0.0.definition", f.a*f.b-x(11))
    row(3, "testSquare.40.0.1.definition", (f*f).a-x(10))
    Wsc = 96*(2401+105*2**20*X2)+311
    K = 7*p*C**2
    row(4, "scalar.depressed.reciprocal", Wsc*U-1)
    row(5, "scalar.depressed.linearized", (Wsc-388947*U)*(R-K)-90882286*K*U**2)
    Y = 2401+105*2**20*X**2
    r = Y*(Y-1)*(32*Y+343)
    Wliteral = 96*Y+311
    require(27648*r == Wliteral**3-388947*Wliteral+90882286, "cubic depression")

    # Q6--Q11 use Version 22 rows 22--27, with T_H at indices 101 and 102.
    rename = dict(zip((15, 16, 17, 18, 19, 20, 50, 51, 101, 102),
                      (3, 4, 5, 6, 7, 8, 10, 11, 15, 16), strict=True))
    require(len(rename) == len(set(rename.values())) == 10, "reference permutation")
    for i, source in enumerate(reference[21:27], 6):
        fref = Poly()
        for term in source["terms"]:
            require(term["parameterPower"] == 0, "parameter in reference row")
            fref += int(term["coefficient"])*prod(x(rename[j]) for j in term["monomial"])
        row(i, source["name"], fref)

    c, u, v = x(19), x(20), x(21)
    row(12, "unit.c_inverse", c*u-1)
    row(13, "unit.c_inverse_square", v-u**2)
    w, q, W, r0, correction, J = map(x, (64, 134, 135, 136, 137, 138))
    row(107, "tower.inner", (16*w-25)*q-16*w*(w-1))
    row(108, "tower.inner_root", q*W-r0**2)
    row(109, "tower.correction", 16*(correction-1)-(16*w-9)*(W-1))
    row(110, "tower.outer_inv_weight", (16*W-25)*J-16*W*(W-1))
    row(111, "tower.common_weight", c*J-correction**2)
    for j, (start, t, t2, root, part, weight) in enumerate([
        (14, x(2), x(60), x(59), x(58), w),
        (17, x(12), x(63), x(62), x(61), w-1),
        (112, x(130), x(131), x(132), x(133), W-1),
    ]):
        def factors(a, b):
            return 32**2*t2-32*(a+b)*t+a*b

        label = f"joint.list{j}."
        row(start, label+"square", t2-t**2)
        row(start+1, label+"partial", root*part-factors(21, -75)*factors(51, 77))
        row(start+2, label+"factorized_cover", weight*root-factors(-77, 23)*part)

    def pole(start, prefix, base, scalar, den, s):
        P, A, B, Ux, Z, a, b = (x(i) for i in range(base, base+7))
        row(start, prefix+"p", den*scalar*P-7*a**2)
        row(start+1, prefix+"q", den*scalar*Z-7*b**2)
        row(start+2, prefix+"x", Ux-1+P*Z)
        row(start+3, prefix+"uv", den*(A*B-s**2)+7*scalar)
        row(start+4, prefix+"ratio", Ux*(A-B)+(P-Z)*(A+B))

    ordinary = pair(17)
    row(20, "ordinaryPole.norm", x(85)-ordinary.norm())
    row(21, "ordinaryPole.s", (x(93)-1)*x(85)-2*u*ordinary.a)
    pole(22, "ordinaryPole.", 86, c, 9, x(93))
    row(27, "Rinv", R*I-C**2)

    charts = []
    for j, (key, base) in enumerate((("n", 73), ("t", 106), ("z", 118))):
        F, G, d, h, s, t = (pair(i) for i in range(base, base+12, 2))
        i = 28+8*j
        pi = h+s+t
        # The z-chart uses unscaled F, and its d has only one factor c.
        scale, reciprocal = (c, v) if j < 2 else (1, u)
        both(i, key+"d1", c*d-pi*F)
        both(i+2, key+"d2", scale*d-h*G)
        both(i+4, key+"sum", D*(scale*F+c*G)-(s-t)*h+t**2)
        both(i+6, key+"unit", reciprocal-d*(s-t)+D*F*G)
        charts.append((F, G, s, t, h*pi))
    pn, pm, pz = charts[0][4], pair(94), pair(96)
    both(52, "pT", pm-charts[1][4])
    both(54, "pZ", pz-charts[2][4])
    err, Zreg = pair(54), pair(56)
    both(56, "zquot", p**27*pz*Zreg-S**2-D*f)
    both(58, "eqquot", p**2*pm*err-2**26*3**4*7**2*I*pz)
    E = [pair(22+2*i) for i in range(3)]
    for j, (_, _, s, t, _) in enumerate(charts):
        both(60+2*j, f"E{j}", E[j]-S*t.bar()+T.bar()*s)
    sn, sm, sz = (ch[2] for ch in charts)
    H, L, Gs, N = map(pair, (40, 42, 67, 69))
    # Recompute the full tagged row in both components. In particular the
    # three gamma coefficients are not found by a literal substitution.
    g = 1+2*(X2-X)
    both(66, "inputerror", 147456*(N-sn+4*S)*(1-7*p*I)-45441143*p**7*g*sn)
    both(68, "Lt", sm*L-(sm+2*S)*sz-2*S*sm)
    both(70, "gS", sn*Gs-4*S**2)
    both(72, "H", H-L**2+sz**2-4*S**2+4*Gs*L)

    Fn, Gn = charts[0][:2]
    Fm, Gm = charts[1][:2]
    Fz, Gz = charts[2][:2]
    sq = pair(65)
    both(78, "exsq0", v*sq-Fn**2)
    factors = [pair(i) for i in (48, 50, 52)]
    for j, (i, k, left, right, extra) in enumerate([
        (74, 80, E[0], E[1], Gm.bar()**2+sq**2),
        (82, 86, H, E[2], Gz.bar()**2+Bsq.bar()**2),
        (88, 92, Gn.bar()+Fz, N, Fm**2+f2**2)
    ]):
        minus, plus = pair(28+4*j), pair(30+4*j)
        if j == 1:
            total, diff = u*plus+minus, v*plus-u*minus
        else:
            total, diff = plus+u*minus, u*plus-v*minus
        both(i, f"H{j}s", total-2*left**2)
        both(i+2, f"H{j}d", diff-2*right**2)
        both(k, f"VG{j}", v*factors[j]-v**2-minus*plus-extra)
    both(94, "mmVG0VG1", v*pair(71)-factors[0]*factors[1])
    both(96, "Wfinal", v*ordinary-pair(71)*factors[2])

    Js = pair(46)
    both(98, "ScW", p**6*Js-p**26*(R+err**2)-Zreg**2-p**2*I*f2)
    row(100, "ScNorm", x(44)-Js.norm())
    row(101, "ScS", (x(45)-R)*x(44)-2*R*C**2*Js.a)
    pole(102, "scalarPole_", 99, R, 9*C**2, x(45))

    sig = pn+pm+pz
    row(115, "aggregate.real", 64+2*(x(2)-x(12))+sig.a)
    row(116, "aggregate.both", 64+2*(x(12)-x(130))+sig.a-sig.b)
    require(set(out) == set(range(1, 117)), "missing or repeated row")
    return [out[i] for i in range(1, 117)]
