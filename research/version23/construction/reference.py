"""Direct field reduction of the six retained reference equations."""
from fractions import Fraction as Q
from math import prod
import re
from direct import Field, Poly, pair, require, x


PIVOTS = ((5, 15), (5, 16), (3, 3, 15), (3, 3, 16), (3, 3, 7), (3, 3, 8))


def reduce_reference(rows):
    f = pair(3)
    squares = {10: (f*f).a, 11: f.a*f.b}
    a = [sum((k*prod(squares.get(j, x(j)) for j in m) for m, k in r.items()), Poly())
         for _, r in rows[5:11]]
    matrix = [[b.get(m, 0) for m in PIVOTS] for b in a]
    det = 1
    for i, m in enumerate(PIVOTS):
        j = next(k for k in range(i, 6) if a[k].get(m))
        if i != j:
            a[i], a[j] = a[j], a[i]
            det *= -1
        det *= a[i][m]
        a[i] = a[i]*Q(1, a[i][m])
        for j in range(6):
            if j != i:
                a[j] -= a[j].get(m, 0)*a[i]
    require(det and det.denominator == 1, "singular reference transformation")
    return matrix, int(det), (Field(a[0], a[1]), Field(a[2], a[3]), Field(a[4], 2*a[5]))


def K(a=0, b=0):
    return Field(Poly(a), Poly(b))


def coefficient(form, m):
    return K(form.a.get(m, 0), form.b.get(m, 0))


def split(form):
    # Restrict the four field variables to real coordinates, then lift
    # again to test every term, including all mixed components.
    alphabet = {3: pair(3), 5: pair(5), 7: pair(7, 2), 15: pair(15)}
    subs = {m: coefficient(form, m) for m in form.a.keys() | form.b.keys()
            if all(i in alphabet for i in m)}
    test = sum(t*prod(alphabet[i] for i in m) for m, t in subs.items())
    require(test == form, "non-field reference monomial")
    return subs


def linear(z, i):
    a = b = K()
    for m, c in z.items():
        require(m.count(i) <= 1, "expected linear form")
        if i in m:
            a += c*prod(x(j) for j in m if j != i)
        else:
            b += c*prod(x(j) for j in m)
    return a, b


D = K(11, -6)
f, S = x(3), x(5)


def determinant(mat):
    if not mat:
        return 1
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in mat[1:]])
               for j, x in enumerate(mat[0]) if x)


def printed_transform(tex, M, det, lines):
    src = tex.split(r"\label{v23:shift}", 1)[1].split(r"\end{proof}", 1)[0]
    entries = src.split(r"\begin{pmatrix}")[1].split(r"\end{pmatrix}")[0].strip()
    actual = [[int(e) for e in row.split("&")] for row in entries.split(r"\\")]
    require(actual == M and "$"+str(det)+"$" in src and determinant(actual) == det,
            "printed pivot matrix or determinant")
    adj = [[(-1)**(i+j)*determinant([r[:i]+r[i+1:] for r in M[:j]+M[j+1:]])
            for j in range(6)] for i in range(6)]
    for a, b in ((M, adj), (adj, M)):
        for i in range(6):
            for j in range(6):
                require(sum(a[i][k]*b[k][j] for k in range(6)) == (det if i == j else 0),
                        "cofactor inverse")
    # Parse the coefficients and monomials of the retained field forms.
    old = tex.split(r"\label{v222:reference}")[1]
    scalar = r"(-?)(?:\\frac\{(\d+)\}\{(\d+)\}|(\d+))"
    term = re.compile(r"\\left\("+scalar+r"([+-])"+scalar+r"\\rho\\right\)(.*)")
    variables = {"B": (3, 3), "f": (3,), "S": (5,), "w": (7,), "T": (15,)}

    def number(sign, n, d, k):
        return (-1 if sign else 1)*(Q(int(n), int(d)) if n else int(k))

    for index, expected in zip((1, 3, 2), lines, strict=True):
        raw = old.split("Q_"+str(index)+"&=", 1)[1].split(r"\end{align*}", 1)[0].strip()
        require(raw.endswith("."), "retained quadratic delimiter")
        terms = {}
        for summand in raw[:-1].split("\\\\\n&+"):
            m = term.fullmatch(summand.strip())
            require(m, "retained coefficient " + summand)
            t = m.groups()
            value = K(number(*t[:4]), (1 if t[4] == "+" else -1)*number(*t[5:9]))
            mono = tuple(sorted(j for var in t[-1].split() for j in variables[var]))
            require(mono not in terms, "repeated retained term")
            terms[mono] = value
        require(terms == expected, "field form differs at Q_"+str(index))


def verify(rows, tex):
    M, det, forms = reduce_reference(rows)
    line1, line3, line2 = map(split, forms)
    a, b = linear(line1, 15)
    c, d = linear(line3, 15)
    jac = a*d-b*c
    require(det == 3891345594914009253822182694156500992, "pivot determinant")
    require(jac == K(Q(-667923, 658952), Q(-72481, 329476))*(f*S**2+D*f**2-1),
            "reference eliminant")
    require(line1[(5, 15)] == K(1), "ST pivot")
    require(line2[(5, 7)].norm() == Poly(Q(414947904808977, 2612163717219896)),
            "Sw pivot")
    require(all(k.denominator % 193 for form in forms for part in (form.a, form.b)
                for k in part.values()), "193-integrality")
    require(414947904808977 % 193 and 2612163717219896 % 193, "nonunit at anchor")
    x0 = K(1, 1)
    y0 = K(0, 2)
    slope = (3*x0*x0-D)*y0*Q(1, 16)
    X = slope*slope-2*x0
    Y = slope*(x0-X)-y0
    require(y0**2 == x0**3-D*x0 and X == K(Q(57, 8), Q(-7, 2)) and
            Y == K(Q(-165, 8), Q(417, 32)), "carrier double")
    require(Y**2 == X**3-D*X and X.norm()[()].numerator % 193 and
            Y.norm()[()].numerator % 193, "reference point reduction")
    substitute((line1, line3, line2), X, Y)
    printed_transform(tex, M, det, (line1, line3, line2))
    chart()
    return dict(pivots=[list(m) for m in PIVOTS], matrix=M, determinant=det,
                shifted_remainders=3, retained_field_forms=[1, 3, 2],
                inverse_products=2, anchor=193)


def remainder(z):
    # Reduce S^2 to (1-D f^2)/f in K[f,f^-1,S].
    terms = []
    for m in z.a.keys() | z.b.keys():
        require(set(m) <= {3, 5}, "unexpected chord monomial")
        e, j = divmod(m.count(5), 2)
        terms.append((coefficient(z, m)*S**j*(1-D*f**2)**e, m.count(3)-e))
    offset = max([0] + [-j for _, j in terms])
    return sum((v*f**(j+offset) for v, j in terms), K())


def substitute(lines, X, Y):
    den = 1-X*f
    A = X+(X**2-D)*f+2*Y*f*S-D*X*f**2
    B = (Y+X*S)*den**2-(S+Y*f)*A
    require(remainder(f*A-f*(S+Y*f)**2+(1+f*X)*den**2) == K(), "chord x")
    require(remainder(f*B-(S+Y*f)*(den**2-f*A)+S*den**3) == K(), "chord y")
    for line in lines:
        result = K()
        for m, a in line.items():
            t, w = m.count(15), m.count(7)
            require(t+w <= 1, "reference denominator")
            result += (a*f**m.count(3)*S**m.count(5) * B**t * den**(1-t+4*w)
                       * A**(2-t-2*w))
        require(remainder(result) == K(), "shifted value does not solve reference rows")


def chart():
    F, G, h, s, t, d, A = (x(i) for i in range(1, 8))
    pi = h+s+t
    b, c = pi*F-d, h*G-d
    e = A*(F+G)-(s-t)*h+t**2
    g = d*(s-t)-A*F*G-1
    require(F*s**2+A*F**2-1 == F*e+b*(s-t)+g, "first reciprocal")
    require(G*t**2+A*G**2-1 == G*e+c*(s-t)+g, "second reciprocal")
    require((s+h)*(G-F)-s*G-t*F == c-b, "secant slope")
    require((s+h)**2-(s**2+t**2+A*(F+G))-h*pi == -e, "difference abscissa")
