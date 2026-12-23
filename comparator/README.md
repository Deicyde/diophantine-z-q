# Challenges and solution

Each challenge imports only Mathlib, states its definitions and ends with one theorem whose proof is `sorry`.

| Challenge | Theorem | Statement |
| --- | --- | --- |
| [challenge.lean](challenge.lean) | `ZInQ.DegreeBound.headline_bounded` | One polynomial with integer coefficients defines ℤ in ℚ, within explicit limits on its number of variables, its degree and its coefficients |
| [Mazur.lean](Mazur.lean) | `ZInQ.Mazur.conjecture_false` | Mazur's conjecture on the topology of rational points is false |
| [Hilbert10Q.lean](Hilbert10Q.lean) | `ZInQ.Hilbert10.rationals_undecidable` | Hilbert's tenth problem over ℚ has a negative answer |

[solution.lean](solution.lean) proves the three theorems from the modules of [src/](../src/README.md). It does
not import the challenges.

[scripts/lean/verify.sh](../scripts/lean/verify.sh) compiles each challenge on its own and compares it with the
solution, using [con-leche](https://github.com/leanprover/con-leche#--compare):

```sh
con-leche --verified --olean --trusted-search-path=<challenges and Mathlib> --search-path=<project> \
  --constant=<theorem> --compare <challenge> solution
```

The checker accepts if the solution has a theorem of the same name and type, every definition in that type is
the same in both, and the proof uses no axiom other than `propext`, `Classical.choice` and `Quot.sound`.
[scripts/lean/README.md](../scripts/lean/README.md) has the commands for a full run and
[results.txt](../scripts/lean/results.txt) the last one.
