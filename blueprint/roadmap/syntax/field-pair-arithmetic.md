# Pair arithmetic represents the quadratic field

Fix $\xi:\mathbb N\to\mathbb Q$. Pairs and point codes have polynomial entries, read at $\xi$,
and formulas are evaluated at $\xi$, with a fresh variable reassigned where stated. For a pair
$u=(u_0,u_1)$ write $[u]=u_0(\xi)+u_1(\xi)s\in K_0$. For pairs $u,u'$ and a polynomial $k$:

1. $[u+u']=[u]+[u']$, $[-u]=-[u]$, $[ku]=k(\xi)[u]$, $[u\cdot u']=[u][u']$, $[\bar u]=\sigma[u]$
   where $\sigma$ is the conjugation $s\mapsto-s$, and $N(u)(\xi)=[u]\,\sigma[u]\in\mathbb Q$;
2. $u\doteq u'$ holds exactly when $[u]=[u']$, and for pairs $X,Y$ the curve atom
   $\mathrm{curve}(X,Y)$ holds exactly when $[Y]^2=[X]^3-d^2[X]$, where $d=75-53s$;
3. $\mathrm{NZ}_K(u)$ is satisfiable by its fresh variable exactly when $[u]\ne0$;
4. for pairs $n,d,q$: $\mathrm{Div}(n,d)$ with value $q$ holds for some value of its inverse-norm
   variable exactly when $[d]\ne0$ and $[q]=[n]/[d]$;
5. for a point code $p$ and pairs $\zeta$, $v$: $Z(p,\zeta)$ holds for some value
   of its fresh variable exactly when either $p=O$ and $[\zeta]=0$, or $p_0=0$,
   $[y(p)]\ne0$ and $[\zeta]=-[x(p)]/[y(p)]$; and $I\!X(p,v)$ holds exactly when either $p=O$ and
   $[v]=0$, or $p_0=0$ and $[x(p)][v]=1$.

**Proof sketch.** Part 1 is $s^2=2$ and the definition of $\sigma$. Part 2 is the linear
independence of $1,s$ over $\mathbb Q$; with part 1 and $[A]=-d^2$ it gives the curve atom.
Part 3 is the inverse-witness statement for pairs.
Part 4 combines 2 and 3 with $[d][q]=[n]$. Part 5 unfolds the two disjunctions and their
conjunctions (a disjunction holds when one of its members holds, a conjunction when all of them
hold) with parts 1 and 2; in $Z$ only $\mathrm{NZ}_K(y(p))$ contains the fresh variable, so part 3
turns it into $[y(p)]\ne0$, and then $[y(p)][\zeta]=-[x(p)]$ means $[\zeta]=-[x(p)]/[y(p)]$. The
branches are exclusive because $p_0=1$ in the first and $p_0=0$ in the second.

## Depends on

- [Quadratic-field pairs and point-code formulas](language/field-pair-gadgets.md)

## Proof depends on

- [Inverse witnesses](nonzero-gadgets.md)

## Sources

- [Appendix C.1](../../sources/syntax-locators.md#appendix-c1-scalar-nodes)
- [Section 3](../../sources/syntax-locators.md#section-3-point-codes)
