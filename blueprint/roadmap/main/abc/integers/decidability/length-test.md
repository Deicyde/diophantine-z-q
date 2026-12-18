# An integer arithmetic test for the length inequality

For a fixed integer $C_0>1$, rational $a,b$, and
$N=\operatorname{Num}(u)$, a register routine decides
$b-a<C_0^{-N^{24}}$.

**Proof sketch.** Compute $N^{24}$ by repeated multiplication and the positive
integer $e=C_0^{N^{24}}$ using a loop with that many multiplications
by $C_0$. Its invariant after $j$ steps is $e_j=C_0^j$.
For a representation $b-a=\alpha/\beta$ with $\beta>0$,
the desired inequality is $\alpha e<\beta$.

## Depends on

- [Exact rational representation](rational-representation.md)

## Proof depends on

- [Exact rational subtraction](rational-operations.md)
- [Signed integer register routines](../../../../compiler/natural/programs/ir-integer-routines.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
