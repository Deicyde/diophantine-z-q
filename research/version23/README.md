# Version 23 · A quartic in 138 variables

The [PDF](../../manuscripts/quartic_v23.pdf) and [TeX](../../manuscripts/quartic_v23.tex) give all 116 quadratic residuals. Their sum of squares has a rational zero over a given first coordinate exactly when that coordinate is an integer. This counts **one input and 137 witnesses**. The polynomial has degree four, content one, 2,252 nonzero monomials and a largest absolute coefficient of 413 bits.

- [Read the polynomial](construction/inputs/expanded138.txt) in 53,652 bytes of [plain notation](../../docs/explicit-record/README.md), or use the [quadratic rows](construction/inputs/quadrics.json) and [expanded terms](construction/inputs/polynomial.json).
- [Follow the proof](DEPENDENCIES.md) through the new part on pp. 12–41. The split-contact bound and simultaneous rational-point argument are proved there. [Source audit](ARITHMETIC-AUDIT.md) identifies the published results used and their hypotheses.
- [Review the changes](CORRECTIONS.md) against [Version 22](../version22/README.md). [RETAINED-EDITS.json](RETAINED-EDITS.json) identifies each changed range. Earlier releases keep their original files and qualifications.
- [Release manifest](RELEASE-MANIFEST.json), [artifact inventory](ARTIFACTS.json), [release notes](RELEASE-NOTES.md) and [handoff](HANDOFF.md) describe the prepared edition. Consult the [published releases](https://github.com/elliotglazer/diophantine-z-q/releases) and their acceptance records for release status.

## Construction and checks

Jose Brox with ChatGPT led the construction. Gemini 4 Carbon supplied the direct 141-variable compilation and reciprocal reduction. The Diophantine variable-bounds chat supplied the linear reduction to 138 and the depth tags. The [merged contribution](https://github.com/elliotglazer/diophantine-z-q/pull/182) fixes the member with `C = 193^10`. [INPUTS.json](construction/INPUTS.json) lists the three exact copies, with source paths, revisions, byte counts and digests. See also [credits](../../CREDITS.md) and [notices](../../THIRD_PARTY_NOTICES.md).

From the repository root, using Python 3.12 with assertions enabled, run

```sh
python -B research/version23/construction/check.py
python -B scripts/check_current_manuscript.py
python -B scripts/check_version_increment.py --base-ref 9f3615f9b866585bc8e7af1a4bc0ce0a1baecfb8
```

The first command verifies the retained ranges and runs the Version 22 checker, including its earlier checks. It parses 745 terms from the actual new table, regenerates the 116 rows directly in rational coordinates, compares both with the authenticated input, expands their squares and reconstructs the decimal bytes. It also checks the reference matrix and inverse products, both components of the tagged scalar equation, local identities, regression cases, and integer bounds at the tight endpoint. The checker rejects seven deliberate changes to the table. It also reads the two signs in the intermediate equation for $vY_j$ on page 23 and rejects each incorrect sign and their combination. The verifier reads the contributed files as data. Its [reference output](FINITE-CHECKS.json) can be compared with `build/version23/construction.json`.

The Research checks workflow runs this verifier on the branch and on pull requests. The earlier compilers and their own `check_all.py` remain in the contribution and can be tested separately through the sandboxed [Contribution checks](../../.github/workflows/contribution-checks.yml). This edition retires the path-specific unsandboxed job. Neither the finite computations nor a successful PDF build establishes the arithmetic implications.

## PDF

The release builder took three serial passes of pdfTeX 1.40.29 (TeX Live 2026) with no additional project TeX inputs. [BUILD.json](BUILD.json) records engine, package hashes, command, auxiliary stability and output digests. Use a disposable checkout with a fresh build directory to reproduce it, since the command writes the PDF and build record.

```sh
python -I -S -B -X utf8 research/version18/build_pdf.py --version 23 --source manuscripts/quartic_v23.tex --pdf manuscripts/quartic_v23.pdf --record research/version23/BUILD.json --build-dir build/paper/release-v23 --source-date-epoch 1797850800 --min-pages 856 --expect-text 'Version 23'
```

The CI builder `scripts/build_paper.py` independently selects the [current profile](../../docs/current-manuscript.json) and uses Tectonic. The release build record identifies `research/version18/build_pdf.py`. The non-author correspondence review has its own scope under the [audit protocol](../../docs/audit-history/PROTOCOL.md).
