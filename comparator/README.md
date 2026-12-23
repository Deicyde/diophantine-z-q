# The statements and their solution

Each of the three challenge files states one theorem and leaves its proof open: the file ends in a `sorry`. A
challenge imports only Mathlib, so its definitions and its final theorem are all that a reader has to check to
know what was proved.

| Challenge | Theorem | Statement |
| --- | --- | --- |
| [challenge.lean](challenge.lean) | `ZInQ.DegreeBound.headline_bounded` | One polynomial with integer coefficients defines ℤ in ℚ, within explicit limits on its number of variables, its degree and its coefficients |
| [Mazur.lean](Mazur.lean) | `ZInQ.Mazur.conjecture_false` | Mazur's conjecture on the topology of rational points is false |
| [Hilbert10Q.lean](Hilbert10Q.lean) | `ZInQ.Hilbert10.rationals_undecidable` | Hilbert's tenth problem over ℚ has a negative answer |

[solution.lean](solution.lean) proves the three theorems from the modules of [src/](../src/README.md). It
declares theorems of the same names as the challenges, so it does not import them. It takes the definitions
from [SolutionDefinitions/](SolutionDefinitions/), which repeats the definitions of each challenge word for
word.

## How a challenge is compared with the solution

The layout is the one of Lean's [Comparator](https://lean-lang.org/doc/reference/latest/ValidatingProofs/): a
challenge with a `sorry` for each proof, and a solution that states the same theorems and proves them. The
checker is [con-leche](https://github.com/leanprover/con-leche#--compare) with `--compare`. It treats the
theorem that a challenge leaves open as a hole. It accepts the hole if the solution has a theorem of the same
name and the same type, and every definition that the type mentions is the same in both. It checks the
solution's proof itself, and it rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`.

[scripts/lean/verify.sh](../scripts/lean/verify.sh) compiles each challenge apart from the project, with only
Mathlib and its dependencies on the search path, and then runs the comparison once for each challenge:

```sh
con-leche --verified --olean \
  --trusted-search-path=<the compiled challenges and the dependencies> --search-path=<the project> \
  --constant=<the theorem> --compare <the challenge> solution
```

[scripts/lean/README.md](../scripts/lean/README.md) gives the commands for a full run, and
[results.txt](../scripts/lean/results.txt) records the last one. The project compiles with Lean 4.34.1, which
has no `lake comparator`; the checker comes from Lean 4.37.0.

The comparison shows that the solution proves the statement of the challenge. Whether that statement says what
it is meant to say is for a reader of the challenge to judge.

## Expected failures

With `NEGATIVE=1`, `verify.sh` also gives the checker three wrong solutions of each challenge, and requires it
to reject each one for its own reason:

- the challenge itself, used as its own solution: its proof is a `sorry`;
- [ExpectedFailures/WeakenedStatement.lean](ExpectedFailures/WeakenedStatement.lean), which proves `True`
  under the name of each theorem: the statement differs;
- [ExpectedFailures/AlteredSemantics.lean](ExpectedFailures/AlteredSemantics.lean), which proves the same
  words after changing one definition in each statement: the definition differs.
