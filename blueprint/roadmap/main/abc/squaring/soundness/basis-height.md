# Height of an element in the quadratic basis

For $a,b\in\mathbb Q$,
$$h_F(a+b\sqrt{13})\le h(a)+h(b)+h_F(\sqrt{13})+\log 2.$$
Apply the absolute height addition bound and then the product bound to $b\sqrt{13}$, and restrict the height on $a,b$ to the rational height. The $\log 2$ term uses division by the field degree in the absolute height.

## Depends on

- [The normalized height over F](height-normalization.md)

## Sources

- [Bounding the height from the two rational coefficients](https://arxiv.org/html/2611.16130v2#S5.SS3.p3.3)
- [Mathlib Height.logHeight₁_mul_le](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/Height/Basic.lean#L779-L783)
- [Mathlib Height.logHeight₁_add_le](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/Height/Basic.lean#L904-L912)
