"""Exact starting depths for the alternate Center 35 carrier."""
from fractions import Fraction as F

ZERO = (F(0), F(0))
ONE = (F(1), F(0))


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(n, x):
    return n*x[0], n*x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c+2*b*d, a*d+b*c


def norm(x):
    a, b = x
    return a*a-2*b*b


def div(x, y):
    return scale(1/norm(y), mul(x, (y[0], -y[1])))


def vp_integer(n, p):
    if n == 0:
        raise ValueError("valuation of zero not computed here")
    v = 0
    while n % p == 0:
        n, v = n//p, v+1
    return v


def vp(x, p):
    return vp_integer(x.numerator, p)-vp_integer(x.denominator, p)


def double(point, c):
    x, y = point
    slope = div(add(scale(3, mul(x, x)), c), scale(2, y))
    X = add(mul(slope, slope), scale(-2, x))
    Y = add(mul(slope, add(x, scale(-1, X))), scale(-1, y))
    return X, Y


def formal_parameter(point):
    x, y = point
    return div(scale(-1, x), y)


def split_depth(x, root_mod_7):
    a, b = x
    den = a.denominator*b.denominator
    A, B = int(den*a), int(den*b)
    den_v = vp_integer(den, 7)
    depth_cap = vp_integer(A*A-2*B*B, 7)
    r = root_mod_7
    m = 7
    for _ in range(depth_cap):
        (r,) = (r+j*m for j in range(7) if ((r+j*m)**2-2) % (7*m) == 0)
        m *= 7
    assert (r*r-2) % m == 0 and r % 7 == root_mod_7
    # The numerator cannot vanish mod m: otherwise its norm would also vanish.
    value = (A+B*r) % m
    assert value
    return vp_integer(value, 7)-den_v


def main():
    d = F(7), F(-4)
    c = scale(-3, mul(d, d))
    points = [(scale(-1, ONE), (F(-12), F(7)))]
    for _ in range(3):
        points.append(double(points[-1], c))
    for x, y in points:
        assert mul(y, y) == mul(x, add(mul(x, x), c))
    x2 = points[1][0]
    t4 = formal_parameter(points[2])
    t8 = formal_parameter(points[3])
    x2_plus_T = div(c, x2)
    assert vp(norm(x2), 2) == 2 and vp(norm(t4), 2) == 3
    assert vp(norm(x2_plus_T), 2) == -2
    assert split_depth(t8, 3) == 1 and split_depth(t8, 4) == 2
    print("rho: v(x(2R))=2, v(x(2R+T))=-2, v(t(4R))=3")
    print("7: v(t(8R))=1 at rho=3, v(t(8R))=2 at rho=4")


if __name__ == "__main__":
    main()
