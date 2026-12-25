# Qualitative assembly from nasqret/z-in-q-lean: notice

## Source

- Repository: nasqret/z-in-q-lean (https://github.com/nasqret/z-in-q-lean), directory `bounded/`.
- Commit: `de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6` (2026-11-18). The repository is on Lean 4.35.0 and
  pins this kernel's upstream at elliotglazer/diophantine-z-q, commit
  `2358394558aafae202a1ce6d3bd1b536b79ad3d0`.
- Files the port starts from: `bounded/FinitePolynomial.lean`, `bounded/QualitativeMultiplication.lean`,
  `bounded/QualitativePrecision.lean` and `bounded/IntegerPolynomial.lean` (536 lines together), and the
  repository's `LICENSE`, copied here as `LICENSE`. No other file of that repository is copied.

## License

Apache License, Version 2.0; see `LICENSE` in this directory. The source files carry no copyright header
and the repository has no notice file; its commits are signed "Lean Edition". The modifications listed
below are distributed under the same license.

## What the source proves, and what is used here

The source proves that the integers are Diophantine over the rationals from a six-contact height estimate
with any constant and a rank statement for the congruent number curves. Its idea is that the kernel's
templates do not need the constant of hypothesis H to be fixed in advance: the multiplication guard
`(48 m)¹³` and the shift `mκ` of the precision relation can be chosen after a natural number `m` that
bounds the height constant. The four files below carry that argument over to this kernel's present
statements.

## Files in this repository and modifications

The port is in `ZInQKernel/Qualitative/`. Each file names its source file in its header comment and says
what was changed.

| File here | Source file | Changes |
| --- | --- | --- |
| `ZInQKernel/Qualitative/FinitePolynomial.lean` | `bounded/FinitePolynomial.lean` | Namespace `ZOverQ.Qualitative` → `ZInQ.Qualitative`; new header comment. Statements and proofs unchanged. |
| `ZInQKernel/Qualitative/Multiplication.lean` | `bounded/QualitativeMultiplication.lean` | Namespace. The slope representation of route AP is a hypothesis (`Mult.SlopeRepresentationAP`), so the file does not import the vendored Green–Tao library. The source's deduction of pole completeness from a rank statement of Route K (`ZInQKernel/RouteK/RankVariants.lean`, which this kernel no longer has) is left out. Two lemmas relating `UniformHeight` to the kernel's `SixContactMinExists` are added; direct imports of `Multiplication.Soundness.FiniteBox` and `Compiler.Translation.NaturalCode` were added after `Multiplication.Top.Exact` and `Assembly.Top` were pruned. |
| `ZInQKernel/Qualitative/Precision.lean` | `bounded/QualitativePrecision.lean` | Namespace; the height hypothesis is written with `UniformHeight`; direct imports of `Assembly.Local.TestCompleteness`, `Assembly.Close.{Soundness,Completeness}` and `ZInQ.RationalSeparation` were added after `Assembly.Top` was pruned. |
| `ZInQKernel/Qualitative/Headline.lean` | `bounded/IntegerPolynomial.lean` | Namespace. The conclusion is the kernel's `ZInQ.Headline` (`ZInQKernel/Target.lean`). The hypotheses are the kernel's `SixContactMinExists`, `PoleCompleteness` and `Mult.SlopeRepresentationAP`, where the source takes the rank statement. |

`ZInQKernel/MainQualitative.lean` is original to this repository: it supplies the slope representation
from the kernel's proofs and states the theorem `ZInQ.headline_of_sixContactMinExists_poleCompleteness`.

No `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern` or kernel-skipping option is in the source
files or in the port. `#print axioms ZInQ.headline_of_sixContactMinExists_poleCompleteness` reports
`propext`, `Classical.choice`, `Quot.sound`.
