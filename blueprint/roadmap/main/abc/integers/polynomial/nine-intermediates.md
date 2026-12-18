# Nine intermediate variables for the equation in the criterion

For $u>0$, after the invertible change to $(s_0,t_0,z_0)$ the
equation in the membership criterion has a quadratic presentation
with nine variables beyond $q,u,s_0,t_0,z_0$.

**Proof sketch.** Use three variables $h_1,h_2,g$ with
$h_1=(16q+8)^2$, $h_2=(h_1-1)(h_1-9)$, $g=h_2(h_1-25)$.
Use a fourth variable $c$ with $cg=u^2$, which forces $g\ne0$.
Use two variables $\sigma_1=s_0^2,\sigma_2=t_0^2$ and three more
with $\tau_1=\sigma_1^2-c^2$, $\tau_2=\sigma_2^2-c^2$,
$\tau=\tau_1\tau_2$. The final equation is $(1-c)\tau=z_0^2$.
Each relation is quadratic or linear. The gate values give witnesses
from the original equation, and the gates and inverse change of
variables recover a solution of the original equation.

## Depends on

- [The rational membership criterion](../criterion.md)

## Proof depends on

- [Nonvanishing of the sextic](../soundness/nonzero-sextic.md)
- [The invertible equation substitution](../soundness/equation-substitution.md)

## Sources

- [Remark 6.1, intermediate variables and count](https://arxiv.org/html/2611.16130v2#S6.Thmtheorem1.p1.1)
