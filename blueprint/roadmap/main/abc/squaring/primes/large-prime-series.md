# The prime series retains a positive pole after the finite cutoff

For $D_0\ge1$ put
$$A_{D_0}=\{p\text{ prime}:p>\max(D_0,25),\ p\equiv17\bmod312\}.$$
There exists $K_{D_0}$ such that
$$\sum_{p\in A_{D_0}}\frac{\log p}{p^x}\ge\frac{1}{96(x-1)}-K_{D_0}\qquad(1<x\le2).$$

On primes $\Lambda(p)=\log p$. The series over nonprime terms of the class is bounded uniformly for $1<x\le2$ by its convergent value at $1$. The finitely many prime terms at or below the cutoff are also bounded by their sum at $1$. Subtract both bounds from the von Mangoldt lower bound.

## Depends on

None.

## Proof depends on

- [The von Mangoldt series bound for the class](weighted-class.md)

## Sources

- [The weighted prime density step above the finite cutoff](https://arxiv.org/html/2611.16130v2#S5.SS4.p2.1)
- [Mathlib summable_residueClass_non_primes_div](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L181)
- [The same prime-series comparison in the proof of phi_CL_lower](https://github.com/Deicyde/diophantine-z-q/blob/a523703cea890d5e909f0e41749af8e497c471e9/ZInQKernel/Density/Residues.lean#L289)
