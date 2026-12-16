# The von Mangoldt series bound for the class 17 modulo 312

There is a real $K$ such that for $1<x\le2$,
$$\sum_{n\equiv17\bmod312}\frac{\Lambda(n)}{n^x}\ge\frac{1}{96(x-1)}-K.$$
Here $\Lambda$ is the von Mangoldt function, with the term at zero set to zero. The class of $17$ is a unit modulo $312=8\cdot3\cdot13$, and $\varphi(312)=96$, so the Mathlib residue class bound specializes to this class.

## Depends on

None.

## Sources

- [The Dirichlet density step for the residue class](https://arxiv.org/html/2611.16130v2#S5.SS4.p2.1)
- [Mathlib ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L348)
