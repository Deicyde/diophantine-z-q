# Hilbert's tenth problem over ℤ from cameronfreer/hilbert10: notice

## Source

- Repository: cameronfreer/hilbert10 (https://github.com/cameronfreer/hilbert10), *Hilbert's tenth problem in
  Lean* by Cameron Freer, version 2.4.0 in its `CITATION.cff`.
- Commit: `53313aa90c6b75c43eb3b16b64ad32fce33042cf` (2026-10-10). The repository is on Lean 4.35.0-rc4.
- Files the port starts from: `Hilbert10/Endpoints.lean` and the 53 modules of `Hilbert10/` that it imports,
  directly or through other modules (13,424 lines together); one further file,
  `Hilbert10/Internal/ForMathlib/RightRename.lean`, from commit `c979f0267fc892730f87814d87a8c851aadd72eb`; and
  the repository's `LICENSE`, copied here as `LICENSE`. No other file of that repository is copied: its
  degree-four results, its universal polynomials, its staging library `Hilbert10Experimental` and its scripts
  are not here.

## License

Apache License, Version 2.0; see `LICENSE` in this directory. Every source file has the header
"Copyright (c) 2026 Cameron Freer. All rights reserved. Released under Apache 2.0 license as described in the
file LICENSE. Authors: Cameron Freer", kept in each file here. The repository has no notice file. The
modifications listed below are distributed under the same license.

The source's README says that the project was developed with substantial assistance from Claude-family and
OpenAI GPT/Codex models, and that its author selected the architecture, reviewed and revised the generated
material and takes responsibility for the resulting mathematics and code.

## What the source proves, and what is used here

The source proves the theorem of Davis, Putnam, Robinson and Matiyasevich, that a predicate on tuples of
natural numbers is Diophantine exactly when it is recursively enumerable, and from it that solvability of a
finitely encoded polynomial is many-one complete among recursively enumerable predicates, hence undecidable,
over `ℕ` and over `ℤ`. This repository uses one theorem of it:

```lean
theorem Hilbert10.not_computablePred_intSolvable : ¬ ComputablePred Hilbert10.IntSolvable
```

`proof/Corollaries/Hilbert10Z.lean`, which is original to this project, proves that `Hilbert10.IntSolvable`
and this repository's `ZInQ.Hilbert10.IntCodeSolvable` are many-one equivalent
(`ZInQ.Hilbert10.intCodeSolvable_manyOneEquiv_intSolvable`) and deduces
`ZInQ.Hilbert10.integers_undecidable : ZInQ.Hilbert10.Hilbert10Z`. The two encodings differ: the source's
`Hilbert10.PolynomialCode` lists terms as an integer coefficient with a vector of exponents, and this
repository's code lists them as a difference of two natural numbers with a list of variable indices, in a
stated number of variables.

## Files in this repository and modifications

The port is in `proof/ZInQKernel/Contrib/Hilbert10/`, with the source's folder layout below `Hilbert10/`: the module
`Hilbert10.X` is `ZInQKernel.Contrib.Hilbert10.X`. Namespaces, statements and proofs are unchanged; the
declarations keep their names in the namespace `Hilbert10`.

| Files here | Changes |
| --- | --- |
| All 55 | One comment line after the header names the source repository, commit and module. |
| The 44 that import other modules of the source | `import Hilbert10.X` → `import ZInQKernel.Contrib.Hilbert10.X`, and a comment line that says so. |
| `Internal/ForMathlib/RightRename.lean` | Restored from commit `c979f026`, the parent of `fddb9d6aa7621da39b60fa0fca52b3446c85bca8`. That commit removed the file when Mathlib gained its two lemmas, `MvPolynomial.exists_fin_right_rename` among them. The Mathlib revision pinned here, `d13f23b7`, does not have them. A comment line records this. |
| `NormalForm.lean` | Also imports the restored `RightRename.lean`, so that the name `exists_fin_right_rename` in it refers to `Hilbert10.exists_fin_right_rename`; a comment records this. |

The source compiles on Lean 4.35.0-rc4 with a newer Mathlib; the port compiles on Lean 4.34.1 with Mathlib
`d13f23b7` with no other change. No `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern` or
kernel-skipping option is in the source files or in the port. `#print axioms` reports `propext`,
`Classical.choice` and `Quot.sound` for `Hilbert10.not_computablePred_intSolvable` and for
`ZInQ.Hilbert10.integers_undecidable`.
