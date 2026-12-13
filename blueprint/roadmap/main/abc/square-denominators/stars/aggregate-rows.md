# Summing the original rows gives the centre equations after the leaves are solved

For $D=n$ or $nk$, impose the inserted-prime rows and the equations
at the original leaves. For each star $i$, let $\overline A_{ih}$ be
the sum of $[q/p]$ for present original $p$ in $i$ and $q$ in the
other star $h$, with the diagonal fixed by zero row sums. Let
$\overline y_i,\overline z_i$ be the sums of $y_p,z_p$ over the
present original vertices of $i$. Then the remaining centre equations
are equivalent to
$$\overline A\,a=\operatorname{diag}(\overline y)b,\qquad
\overline A\,b=\operatorname{diag}(\overline y)b+
\operatorname{diag}(\overline z)a$$
on the vectors of common star labels.

**Proof sketch.** Sum the equations over the original vertices of
one star. A complete edge gives two identical inserted terms and
they cancel. A dangling edge has its inserted labels equal to the
centre labels, so its term vanishes. Same-star original differences
vanish. Once the leaf equations hold, the sum is the centre equation.

## Depends on

- [The two-star prime configuration](configuration.md)
- [The descent system (2.2)](../kummer/system.md)
- [The two twist parameters](twist-parameters.md)

## Proof depends on

- [Constant labels on each star](inserted-rows.md)
- [Solving the original leaf equations](original-leaves.md)

## Sources

- [Summing the equations over original vertices](https://arxiv.org/html/2611.16130v2#S2.p16.1)
