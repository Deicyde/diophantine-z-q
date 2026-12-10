# Reduction is injective on prime-to-$p$ torsion

Let $p$ be an odd prime, $\pi$ a prime element of $\mathbb Z[s]$ and
$\rho:\mathbb Z[s]\to\mathbb F_p$ a ring homomorphism with kernel $(\pi)$. Write $v_\pi$ for the
$\pi$-adic valuation on $K_0$ ($v_\pi(0)=\infty$); $\rho$ extends to the local ring
$\mathbb Z[s]_{(\pi)}=\{x\in K_0:v_\pi(x)\ge0\}$ by $\rho(a/b)=\rho(a)/\rho(b)$ for $\pi\nmid b$.
Let $A\in K_0$ with $v_\pi(A)\ge0$ and $\rho(A)\ne0$, let $W:y^2=x^3+Ax$ over $K_0$ and
$\widetilde W:y^2=x^3+\rho(A)x$ over $\mathbb F_p$ (elliptic curves, since $p$ is odd and
$\rho(A)\ne0$). Define $\operatorname{red}:W(K_0)\to\widetilde W(\mathbb F_p)$ by
$\operatorname{red}(O)=O$, $\operatorname{red}(x,y)=(\rho(x),\rho(y))$ if $v_\pi(x)\ge0$, and
$\operatorname{red}(x,y)=O$ otherwise. Then:

1. $\operatorname{red}$ is a group homomorphism;
2. if $T\in W(K_0)$ satisfies $nT=O$ for some $n\in\mathbb N$ with $\pi\nmid n$ (equivalently
   $p\nmid n$) and $\operatorname{red}(T)=O$, then $T=O$.
   Hence $\operatorname{red}$ is injective on every finite subgroup of $W(K_0)$ of order prime
   to $p$, and the order of such a subgroup divides $\#\widetilde W(\mathbb F_p)$.

(If $v_\pi(x)\ge0$ then $v_\pi(y)\ge0$ too, because $y^2=x^3+Ax$.)

**Proof sketch.** Call $(x,y)\in W(K_0)$ integral if $v_\pi(x)\ge0$ and a kernel point
otherwise. Part 1 is a case analysis. For integral $P_1,P_2$ whose reductions are not opposite,
the chord or tangent slope is integral and reduces to the slope over $\mathbb F_p$, so
$P_1+P_2$ is integral and reduces to $\operatorname{red}P_1+\operatorname{red}P_2$; if the
reductions are opposite, $P_1+P_2=O$ or the slope has negative valuation and $P_1+P_2$ is a
kernel point. A sum of two kernel points is $O$ or a kernel point, and a kernel point plus an
integral point $P$ is integral with the same reduction as $P$. For part 2, an integral $T$ has
$\operatorname{red}(T)\ne O$. A kernel point has $v_\pi(x)=-2m$, $v_\pi(y)=-3m$ with $m\ge1$;
put $t=x/y$, $w=1/y$ (and $t(O)=0$), so $v_\pi(t)=m$, $v_\pi(w)=3m$. If two points $P_1,P_2$
have $v_\pi(t(P_i))\ge m$, $v_\pi(w(P_i))\ge3m$ and $P_1+P_2\ne O$, the same bounds hold for
$P_1+P_2$ and $v_\pi\bigl(t(P_1+P_2)-t(P_1)-t(P_2)\bigr)\ge m+1$: the line through $P_1,P_2$ is
$\lambda x+\nu y=1$ with $v_\pi(\lambda)\ge2m$, $v_\pi(\nu)\ge3m$, and Vieta's relations for the
three abscissas give $t(P_1+P_2)-t(P_1)-t(P_2)=2A\lambda\nu/(1+A\lambda^2)$. By induction
$v_\pi\bigl(t(kT)-k\,t(T)\bigr)\ge m+1$ for all $k\ge1$. If $nT=O$ with $\pi\nmid n$, then
$v_\pi(n\,t(T))\ge m+1$, while $v_\pi(n\,t(T))=v_\pi(t(T))=m$. For the consequences, apply
part 2 to $P-Q$ with $n$ the order of the subgroup, and use Lagrange's theorem in
$\widetilde W(\mathbb F_p)$. This is an elementary form of Silverman, Propositions VII.2.1 and
VII.3.1(b), with the valuation on $K_0$ in place of the completion and the formal group.

## Depends on

- [The field $K_0=\mathbb Q(\sqrt2)$](../../curve/quadratic-field.md)
- [$\mathbb Z[\sqrt2]$ is a principal ideal domain](../field/integers-pid.md)

## Sources

- [Torsion bound](../../../sources/model-locators.md#torsion-bound)
- [Silverman](../../../sources/model-locators.md#silverman)
