"""Exact inert seed over F_307[r]/(r^2-2); no third-party packages."""
p=307
ONE=(1,0)
ZERO=(0,0)

def add(A,B): return ((A[0]+B[0])%p,(A[1]+B[1])%p)
def neg(A): return ((-A[0])%p,(-A[1])%p)
def sub(A,B): return add(A,neg(B))
def mul(A,B):
    a,b=A
    c,d=B
    return ((a*c+2*b*d)%p,(a*d+b*c)%p)
def inv(A):
    a,b=A
    n=(a*a-2*b*b)%p
    assert n
    m=pow(n,-1,p)
    return (a*m%p,-b*m%p)
def sq(A): return mul(A,A)
def curve_add(P,Q,G):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    u,v=Q
    if x==u and y==neg(v): return None
    if x==u:
        assert y==v
        slope=mul(sub(mul((3,0),sq(x)),G),inv(mul((2,0),y)))
    else:
        slope=mul(sub(v,y),inv(sub(u,x)))
    X=sub(sub(sq(slope),x),u)
    return (X,sub(mul(slope,sub(x,X)),y))
def scale(n,P,G):
    R=None
    while n:
        if n%2: R=curve_add(R,P,G)
        P=curve_add(P,P,G)
        n//=2
    return R
def main():
    assert all(p%d for d in range(2,18))
    assert p%8==3 and pow(2,(p-1)//2,p)==p-1
    assert pow(17,(p-1)//2,p)==1
    for s in (-1,1):
        d=(7,-4*s)
        assert mul(d,(7,4*s))==(17,0)
        G=mul((3,0),sq(d))
        assert G!=ZERO
        R=((p-1,0),(p-12,7*s%p))
        T=(ZERO,ZERO)
        x,y=R
        assert sq(y)==sub(mul(sq(x),x),mul(G,x))
        assert scale(77,R,G)==T
        assert scale(77,curve_add(R,T,G),G) is None
    print("Both conjugate inert seeds at 307 verified.")
if __name__=="__main__":
    main()
