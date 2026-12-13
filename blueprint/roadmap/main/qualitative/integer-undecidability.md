# Integer Hilbert 10 on the polynomial codes

The predicate `IntCodeSolvable` is undecidable on the total natural
polynomial codes in the H10 reduction.

Use DPRM on a fixed undecidable computably enumerable set $A$ of
natural numbers to obtain one integer polynomial $f(N,Y)$ with
$n\in A$ if and only if $f(n,Y)=0$ has a natural solution. For input
$n$, substitute the numeral $n$ and replace every natural witness
variable in $Y$ by a sum of four squares of integer variables.
Lagrange's four-square theorem gives the reverse substitution
for each natural witness. Encoding, numeral substitution and the
four-square substitution are computable on polynomial codes. A
decider for `IntCodeSolvable` would therefore decide $A$.

The H10 branch takes `¬ ComputablePred IntCodeSolvable` as a premise.
The remaining Lean work is the specialization of DPRM to a fixed
undecidable set and the encoding of this reduction on that exact type.

## Depends on

None.

## Sources

- [Integer solvability and the premise of the H10 reduction](https://github.com/Deicyde/diophantine-z-q/blob/346db1d67af1930d4eb91f82c7c21287c1f463e9/ZInQKernel/Contrib/H10Reduction.lean#L405)
- [The role of DPRM in the Lean roadmap](../abc/integers/transfer/README.md)
