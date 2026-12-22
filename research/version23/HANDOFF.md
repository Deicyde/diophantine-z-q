# Version 23 cumulative handoff

The [manuscript](../../manuscripts/quartic_v23.pdf) begins with the explicit 138-variable proof, followed by the retained Version 22 material and earlier constructions. The [source](../../manuscripts/quartic_v23.tex) is the only local TeX input. The edition is dated 21 December 2026. The reference point for preparation is [main at 9f3615f](https://github.com/elliotglazer/diophantine-z-q/commit/9f3615f9b866585bc8e7af1a4bc0ce0a1baecfb8), with [Version 22](https://github.com/elliotglazer/diophantine-z-q/releases/tag/quartic-175-version-22) as the preceding published manuscript.

## What changed

- Adopt the [merged 138-variable construction](https://github.com/elliotglazer/diophantine-z-q/pull/182) at `C = 193^10`. The input plus 137 witnesses give 116 quadratic residuals. Their sum of squares has 2,252 nonzero monomials, content one, maximum coefficient magnitude of 413 bits and [53,652 ASCII bytes](construction/inputs/expanded138.txt).
- Derive the simultaneous rational-point assertion following Bhargava and Burungale. The [printed statements](ARITHMETIC-AUDIT.md) cover both twists and the full genus index sets. The proof supplies the point premise for the retained pole lemma too. It imports no preprint height estimate.
- Prove the split-contact bound, the local tests and exact endpoint, then construct the witnesses in order with the two conics and weak approximation on the quartic surface. [Dependencies](DEPENDENCIES.md) gives the route through pp. 12–41 and the later inputs.
- Apply the [listed corrections](CORRECTIONS.md) in this edition. [RETAINED-EDITS.json](RETAINED-EDITS.json) accounts for every difference from the previous TeX, including the front insertion. The 195-variable construction and earlier results retain their individual parameter qualifications.

## How to check it

[Reproduction](README.md#construction-and-checks) starts from the three received files and the printed table. The construction job emits [the finite result](FINITE-CHECKS.json) and runs the preceding checker chain. The [application file](APPLICATIONS.json) identifies the exact comparison passages. The PDF builder and the independent CI rebuild use different engines. The [release manifest](RELEASE-MANIFEST.json) and [artifact inventory](ARTIFACTS.json) identify the prepared bytes.

For a published edition, use the [release page](https://github.com/elliotglazer/diophantine-z-q/releases) to locate the approved head, actual merge, check results, reviewer reports and dispositions, credit confirmation, acceptance record, cumulative source archive and checksums. This handoff is prepared before those decisions. It supplies no approval. The [preceding handoff](../version22/HANDOFF.md) remains a dated preparation record.
