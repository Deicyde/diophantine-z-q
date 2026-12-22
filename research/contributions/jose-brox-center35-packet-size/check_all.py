"""Exact finite checks for the split-prime packet-size note."""
from fractions import Fraction as F
from math import gcd, isqrt

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

def local_tests():
    cases=0
    for p in (5,13,17,29):
        for a,b in ((1,1),(3,2),(4,7)):
            if a*b%p==0: continue
            for u,v in ((1,1),(2,3)):
                n=sum(x*y*(u+a*x)*(v+b*y)%p==0
                      for x in range(p) for y in range(p))
                assert F(n,p*p)==1-(1-F(2,p))**2
                cases+=1
    return cases

def weights():
    S=[p for p in (5,13,17,29)]
    ms={1:0}
    for p in S:
        ms.update({p*m:j+1 for m,j in tuple(ms.items())})
    g={m:F(1) for m in ms}
    h=dict(g)
    for m in ms:
        for p in S:
            if m%p==0:
                gp=1-(1-F(2,p))**2
                g[m]*=gp
                h[m]*=gp/(1-gp)
    for D in (5,17,60,150,500,5000):
        A=[m for m in ms if m<=D]
        J=sum(h[m] for m in A)
        s={m:(-1)**ms[m]*h[m]/J for m in A}
        w={a:sum((-1)**ms[m//a]*s[m] for m in A if m%a==0)/g[a]
           for a in A}
        assert w[1]==1 and all(abs(w[a])<=a for a in A)
        assert sum(w[a]*w[b]*g[a*b//gcd(a,b)] for a in A for b in A)==1/J
    return 6

def gaussian_tests():
    cases=0
    for q in range(5,150,4):
        if not prime(q): continue
        a,b=next((x,y) for x in range(1,isqrt(q)+1)
                 for y in range(1,isqrt(q)+1) if x*x+y*y==q)
        norms={(a-1)**2+b*b,(a+1)**2+b*b,a*a+(b-1)**2,a*a+(b+1)**2}
        sqs=[0]*q
        for y in range(q): sqs[y*y%q]+=1
        for gamma in range(1,q):
            order=1+sum(sqs[(x**3-gamma*x)%q] for x in range(q))
            assert order in norms
            cases+=1
    return cases

if __name__=="__main__":
    print(local_tests(),weights(),gaussian_tests(),"exact checks passed.")
