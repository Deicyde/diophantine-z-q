# Uniform comparison for a multiple of the generator

There is $B_E\ge0$ with
$$\big|h_F(x([m]P_j))-2m^2n_j^2\widehat h(P_0)\big|\le B_E$$
for all integers $m\ge1$ and $n_j$, where $P_j=[n_j]P_0$ and the identity has $x$-height zero.

The canonical height comparison is uniform over all $E(F)$. Apply it to $[m]P_j=[mn_j]P_0$ and use quadraticity. For the Tau Ceti declarations, divide the naïve height by $[F:\mathbb Q]$ and the canonical height by $2[F:\mathbb Q]$. This gives the factor $2$ in (5.9), including the zero case.

## Depends on

- [Point multiples and the identity convention](shift-list.md)
- [The absolute naïve height normalization](height-normalization.md)
- [The generator of the group of doubles](../../elliptic-model/cyclic-doubles.md)

## Sources

- [Equation (5.9)](https://arxiv.org/html/2611.16130v2#S5.SS3.p3.1)
- [Silverman, Arithmetic of Elliptic Curves, VIII.9](https://arxiv.org/html/2611.16130v2#S5.SS3.p3.2)
- [Mathlib Point.naiveHeight_eq_logHeight₁](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/Height/EllipticCurve.lean#L36-L47)
- [Tau Ceti abs_canonicalHeight_sub_naiveHeight_le](https://github.com/Deicyde/diophantine-z-q/blob/a523703cea890d5e909f0e41749af8e497c471e9/ZInQKernel/Contrib/TauCeti/AlgebraicGeometry/EllipticCurve/CanonicalHeight/Basic.lean#L192-L200)
- [Tau Ceti canonicalHeight_zsmul](https://github.com/Deicyde/diophantine-z-q/blob/a523703cea890d5e909f0e41749af8e497c471e9/ZInQKernel/Contrib/TauCeti/AlgebraicGeometry/EllipticCurve/CanonicalHeight/Basic.lean#L273-L282)
