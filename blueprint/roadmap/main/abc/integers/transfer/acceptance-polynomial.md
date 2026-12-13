# A natural-witness polynomial for the index test

There is an integer polynomial in four input variables and finitely
many witness variables whose natural zeros express the acceptance
condition of the short-interval program.

**Proof sketch.** The fixed program has a recursively enumerable acceptance set on
the four natural inputs. Apply the Davis–Putnam–Robinson–Matiyasevich
theorem over $\mathbb N$. If the presentation has a finite system of
equations, take their sum of squares over the integers. The four input
variables and all existential witnesses have natural values.

## Depends on

- [The decision program on indices](../interval-program.md)

## Sources

- [The use of DPRM in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
- [Davis–Putnam–Robinson, The decision problem for exponential Diophantine equations](https://arxiv.org/html/2611.16130v2#bib.bibx5)
- [Matiyasevich, Enumerable sets are Diophantine](https://arxiv.org/html/2611.16130v2#bib.bibx16)
- [Existing Lean specialization for arbitrary valid primitive programs](https://github.com/Deicyde/diophantine-z-q/blob/17a0285917528c45373becd3dfe4ce3f2f9807a0/ZInQKernel/Compiler/Circuits/Packed/Polynomial.lean#L681-L686)
