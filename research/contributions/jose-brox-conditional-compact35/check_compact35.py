"""Replay the scoped alternate Center 35 compression using only the standard library."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import gcd, lcm, prod

N = 38  # 35 variables, ell, q, and rho
ZERO = (0,) * N

class Poly:
    """Sparse rational polynomial; exponent tuples use the fixed order above."""
    def __init__(self, value=0):
        self.terms = ({e: c for e, c in value.items() if c}
                      if isinstance(value, dict) else {ZERO: Q(value)} if value else {})

    @staticmethod
    def of(value):
        return value if isinstance(value, Poly) else Poly(value)

    def __add__(self, other):
        t = self.terms.copy()
        for e, c in self.of(other).terms.items():
            t[e] = t.get(e, 0) + c
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: -c for e, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-self.of(other))

    def __rsub__(self, other):
        return self.of(other) + (-self)

    def __mul__(self, other):
        t = {}
        for (u, a), (v, b) in product(self.terms.items(), self.of(other).terms.items()):
            w = tuple(i+j for i, j in zip(u, v, strict=True))
            t[w] = t.get(w, 0) + a*b
        return Poly(t)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (1 / Q(scalar))

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("nonnegative integral power required")
        p = Poly(1)
        for _ in range(n):
            p = p*self
        return p

def var(i):
    e = list(ZERO)
    e[i] = 1
    return Poly({tuple(e): Q(1)})

V = tuple(var(i) for i in range(35))
ell, q, rho = (var(i) for i in range(35, N))
X, a = V[:2]
D, E, lam, f, g, Z, s, t, L = (V[j]+rho*V[j+1] for j in range(2,20,2))
A,P,B,T,R,S,G,Y,Pp,Qp,pp,qp,K,U,Vp = V[20:]
gamma = Q(7**10,1+120*7**10)
Gamma = 3*(7-4*rho)**2
b = 12-7*rho
c1,c2,c3 = (i+1+Q(1,4*i) for i in (1,3,7))
bstar = Q(7,3)*c1*c2/c3
tstar = gamma**2/bstar
M = ell*q

def split(v):
    out = [{}, {}]
    for e, c in v.terms.items():
        parity = e[-1] % 2
        k = e[:-1] + (0,)
        out[parity][k] = out[parity].get(k, 0) + c * 2**(e[-1]//2)
    return tuple(Poly(t) for t in out)

def tr(v): return 2*split(v)[0]
def nm(v):
    x,y = split(v)
    return x*x-2*y*y

def fieldrows(*rows): return [v for r in rows for v in split(r)]

N1,N2,N3 = (i*A+P/i+ell for i in (1,3,7))
H = (1-gamma)**2*A*A+G*Y-2*R*S
contact2 = ell*B*N3-Q(7,3)*q*N1*N2
last = [gamma**2*A*A-B*T,R*R-A*G-B*Y,S*S-T*G-A*Y,
        B*Pp-pp*pp,B*Qp-qp*qp,H-U*Vp,(A+Qp)*K-(A+Pp)*U,(A-Qp)*K-(A-Pp)*Vp]

def old_rows():
    # Polynomial multiples of the original alternate carrier rows.
    phi = M**2*A*(B+T)+a*a-bstar*M**3-tstar*ell**5*q
    return ([a-X*X]+fieldrows(D*D-a*D-Gamma*E*E,E-lam*lam,
         f*g+lam*lam-4*(1+Gamma)*lam*Z,(f+g)**2+16*b*b*Z*(4*Z-lam),
         s*s+L*(L+a),t*t+L*L+(a+2*L)*D)
         +[4*A*P+nm(D)-ell**2,contact2,
           M**3*(tr(-rho*(s+t+f))*R-tr(f-s-t)**2)-phi,
           M**3*(tr(-lam-g)*S-tr(g-s+t)**2)-2*phi-M**2*X]+last)

def new_rows():
    # a is now the scaled square register; s,t are old s+t,s-t.
    phi = q*(A*(B+T)+a*a)-bstar*ell*q*q-tstar*ell**3
    rows = ([M*a-X*X]+fieldrows(D*D-M*M*a*a/4-Gamma*E*E,E-lam*lam,
         f*g+lam*lam-4*(1+Gamma)*lam*Z,(f+g)**2+16*b*b*Z*(4*Z-lam),
         s*s+t*t+4*D*L+4*L*L,2*s*t-4*D*L-M*M*a*a)
         +[4*A*P+nm(D+M*a/2)-ell**2,contact2,
           M*q*(tr(-rho*(s+f))*R-tr(f-s)**2)-phi,
           M*q*(tr(-lam-g)*S-tr(g-t)**2)-2*phi-q*X]+last)
    rows[1] += Q(81,56)*rows[2]
    rows[5] += rows[3]
    rows[7] -= 2*rows[5]
    rows[8] -= 2*rows[6]
    return rows

def substitute(row, mapping):
    total = Poly()
    for e, c in row.terms.items():
        term = Poly(c)
        for i, k in enumerate(e):
            if k:
                term *= mapping[i]**k
        total += term
    return total

def verify_equivalence(old, new):
    # Simultaneous triangular change; X and the two parameters stay fixed.
    sub = V + (ell, q, rho)
    sub = list(sub)
    sub[1] = M*a
    sub[2] = V[2]+M*a/2
    sub[18] = V[18]-M*a/2
    for i in range(2):
        sub[14+i] = (V[14+i]+V[16+i])/2
        sub[16+i] = (V[14+i]-V[16+i])/2
    r = [substitute(row, sub) for row in old]
    for i in (0,1):
        p,z = r[9+i],r[11+i]
        r[9+i],r[11+i] = 2*(p+z),2*(p-z)
    r[1] += Q(81,56)*r[2]
    r[5] += r[3]
    r[7] -= 2*r[5]
    r[8] -= 2*r[6]
    for i,(p,z) in enumerate(zip(r,new,strict=True)):
        assert not (p-(ell*ell*q if i in (15,16) else 1)*z).terms, i

def clear_denominators(terms):
    den = lcm(*(c.denominator for c in terms.values()))
    return {e: int(c*den) for e,c in terms.items()}

def specialize(row, l, k):
    acc = {}
    for e,c in row.terms.items():
        assert e[-1] == 0
        m = e[:35]
        acc[m] = acc.get(m, 0) + c*l**e[35]*k**e[36]
    terms = clear_denominators({m:c for m,c in acc.items() if c})
    content = gcd(*terms.values())
    return {e:c//content for e,c in terms.items()}

def stats(rows,l,k):
    rr = [specialize(r,l,k) for r in rows]
    assert len(rr)==25 and all(max(map(sum,r))==2 for r in rr)
    out = Counter()
    for r in rr:
        # Count each off-diagonal pair twice, without building a square.
        data = list(r.items())
        for i, (u,c) in enumerate(data):
            for j in range(i,len(data)):
                v,d = data[j]
                out[tuple(x+y for x,y in zip(u,v,strict=True))] += c*d*(1 if i==j else 2)
    out = {e:c for e,c in out.items() if c}
    square_sum = sum((Poly({e+(0,0,0): c for e,c in r.items()})**2 for r in rr), Poly())
    assert out == {e[:35]:c for e,c in square_sum.terms.items()}
    assert max(map(sum,out))==4 and out[(4,)+(0,)*34]==1
    assert len({i for e in out for i,k in enumerate(e) if k})==35
    assert gcd(*out.values())==1
    z = (1-gamma)*l
    zero = (0,)*20+(Q(l),Q(l,4),bstar*k,tstar*l*l/k)+(0,)*8+(z,z,z)
    assert len(zero)==35
    assert all(sum(c*prod(x**n for x,n in zip(zero,e,strict=True) if n)
                   for e,c in r.items())==0 for r in rr)
    h = max(map(abs,out.values()))
    return dict(terms=len(out),height=h,bits=h.bit_length(),
                sha256=sha256(json.dumps(sorted(out.items()),separators=(',',':')).encode()).hexdigest())

def main():
    old,new = old_rows(),new_rows()
    verify_equivalence(old,new)
    support = set()
    C = 0
    for p in new:
        r = clear_denominators(p.terms)
        assert all(e[-1] == 0 and ((e[35]<=2 and e[36]<=2) or (e[35]<=3 and e[36]==0))
                   for e in r)
        C += sum(abs(c) for c in r.values())**2
        s = {e[:35] for e in r}
        support.update(tuple(i+j for i,j in zip(u,v,strict=True)) for u,v in product(s,repeat=2))
    fixtures = []
    for l,k in [(307,1249),(307,1249*1601),(1000003,1249)]:
        o,n = stats(old,l,k),stats(new,l,k)
        assert n['terms']<=len(support) and n['height']<=C*max((l*k)**4,l**6)
        assert o['height']>=bstar**2*(l*k)**6 and o['height']>=tstar**2*l**10*k*k
        fixtures.append(dict(ell=l,qstar=k,old=o,new=n))
    print(json.dumps(dict(variables=35,quadratic_rows=25,degree=4,uniform_support_cap=len(support),
                          height_constant=C,formal_row_identities=25,fixtures=fixtures),indent=2))

if __name__ == '__main__':
    main()
