# The finite search for small points on $C$

Let $f(x)=x^3-\delta^2x$ with $\delta^2=11-6s$. Let $\mathcal Q$ be the set of integer triples
$(a,b,c)$ with $1\le a\le81$, $|b|\le162$, $|c|\le81$, $\gcd(a,b,c)=1$ and $b^2-4ac=2k^2$ for an
integer $1\le k\le162$; let $\mathcal X_2$ be the set of the numbers
$x=\frac{-b\pm ks}{2a}\in K_0$ for $(a,b,c)\in\mathcal Q$ and both signs; and let $\mathcal X_1$ be
the set of rationals $p/q$ with $\gcd(p,q)=1$, $|p|\le9$, $1\le q\le9$. Then:

1. $|\mathcal Q|=7004$, $|\mathcal X_2|=14008$ and $|\mathcal X_1|=111$;
2. for $x\in\mathcal X_1\cup\mathcal X_2$, $f(x)$ is a square in $K_0$ if and only if

    $$x\in\Bigl\{0,\ \delta,\ -\delta,\ 1+s,\ 23-17s,\ 2+4s,\ \tfrac{5-4s}{2}\Bigr\}.$$

Part of the proof is a finite computation over explicit finite sets.

**Proof sketch.** For $(a,b,c)\in\mathcal Q$ the relation $b^2-4ac=2k^2$ makes $b$ even, and then
$k$ even; writing $b=2b'$ and $k=2k'$, it becomes $ac=b'^2-2k'^2$. So $\mathcal Q$ corresponds
one-to-one to the triples $(a,b',k')$ with $1\le a\le81$, $|b'|\le81$ and $1\le k'\le81$ such
that $a$ divides $b'^2-2k'^2$ and $c=(b'^2-2k'^2)/a$ has $|c|\le81$ and $\gcd(a,2b',c)=1$; these
triples form a list without repetition, and a computation finds $7004$ of them. Distinct pairs of
a triple of $\mathcal Q$ and a sign give distinct roots: equal roots force equal signs (as
$a,k\ge1$) and proportional triples, and primitivity with $a\ge1$ makes the triples equal. So
$|\mathcal X_2|=2|\mathcal Q|=14008$. Distinct coprime pairs $(p,q)$ with $q\ge1$ give distinct
rationals $p/q$, and a computation counts $111$ such pairs with $|p|\le9$ and $q\le9$.

For item 2, let $x=(U+Vs)/a$ with integers $a\ne0$, $U$, $V$. Then $a^4f(x)=u+vs$ with the
integers $u=a\bigl(U^3+6UV^2-a^2(11U-12V)\bigr)$ and $v=a\bigl(3U^2V+2V^3-a^2(11V-6U)\bigr)$.
Each $x\in\mathcal X_2$ has this form with $U=-b'$ and $V=\pm k'$, and each $p/q\in\mathcal X_1$
with $a=q$, $U=p$, $V=0$. If $f(x)$ is a square, so is $u+vs$, say $u+vs=(y_0+y_1s)^2$ with
$y_0,y_1\in\mathbb Q$. Then $u=y_0^2+2y_1^2$ and $v=2y_0y_1$, so $u^2-2v^2=(y_0^2-2y_1^2)^2$ is
the square $t^2$ of an integer $t\ge0$; for one sign, $2(u\pm t)=(2y_0)^2$ is the square $r^2$ of
an integer $r$; and if $r=0$, then $y_0=0$ and $2u=(2y_1)^2$ is a perfect square. A computation
shows that this necessary condition fails at every $x\in\mathcal X_2$ other than $\pm\delta$,
$1+s$, $23-17s$, $2+4s$ and $\frac{5-4s}{2}$, and at every $x\in\mathcal X_1$ other than $0$; so
$f(x)$ is not a square there. Conversely, $f(0)=f(\pm\delta)=0$; the point $R=(1+s,2s)$ lies on
$C:y^2=f(x)$, so $f(1+s)=(2s)^2$; and $23-17s$, $2+4s$, $\frac{5-4s}{2}$ are the abscissas of
the three points $R+T$ of $C$ with $T\in\{(0,0),(\delta,0),(-\delta,0)\}$. So $f(x)$ is a square
at each of the seven listed values.

## Depends on

- [An exact square test in $K_0$](square-test.md)
- [The change of variables to $C$](../descent/coordinate-change.md)

## Proof depends on

- [The certificate for the point $R$](../descent/point-r-certificate.md)
- [The translates of $R$ by two-torsion](r-torsion-translates.md)

## Sources

- [Finite search](../../../sources/model-locators.md#finite-search)
