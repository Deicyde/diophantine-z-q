# Verification of the bounded polynomial

**Lean and both con-leche checks passed for
`ZInQ.DegreeBound.headline_bounded : ZInQ.Bounds.target`.**
All three inequalities concern the same polynomial. The [challenge](../../comparator/challenge.lean)
contains only Mathlib imports and definitions. The [solution](../../comparator/solution.lean)
has no hypotheses.

## What was checked

| Check | Result |
| --- | --- |
| [Lake build](run-bounded.log.gz) | 26,464 jobs completed, including both files in the comparator and the four new proof modules. |
| [Lean tests](tests.log) | The general proposition has the requested expansion. Making any one limit zero is impossible. |
| [Axiom report](extract.log) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Solution alone](solution.log) | con-leche accepted 487,083 declaration records in verified mode. |
| [Comparison](compare.log) | The checker matched the one requested theorem with the complete proof. It accepted 487,084 solution records in this run. |
| [Negative control](negative.log) | The checker rejected a proof of `True` with the correct name and the wrong type. |
| [Declaration audit](graph.txt) | 500,640 reachable constants and 22,489,892 distinct direct references. No `sorryAx` or extra mathematical assumptions. |

The standalone check selects just the theorem and its dependencies. The comparison also
loads the requested declaration. The two record counts come from those different inputs.
Lean's graph counts each declaration individually, including constructors and recursors
that the checker can process as part of a single inductive block.

## What “1 axioms justified” means

The [verification script](../../verify.sh) first builds the solution. It then writes a
temporary module outside the project to ask con-leche for a proof of the named statement.
The [request log](request.log) records the placeholder warning from that temporary module.
The checker calls this single request an axiom and requires the solution to justify it.
The last line of the [comparison log](compare.log) names the theorem it verified.

The solution never imports the temporary module. The [standalone run](solution.log) reads
only the solution, with no request on its search path. The [extraction](../Extract.lean)
checks the exact type, the expanded polynomial statement and the axiom list.
For the negative control, the candidate module imported the challenge and supplied
`theorem ZInQ.DegreeBound.headline_bounded : True := trivial`. The comparison exited with code 1.

## Reproduction

Follow the [Linux setup](../../README.md#rebuild-on-linux). The run used the
[pinned Lean compiler](lean-version.log), con-leche from Lean 4.37.0 and the
dependency revisions recorded in the [input manifest](../inputs.sha256).
The Linux build first [compiled the inherited project](build.log.gz) in an empty
project build directory with cached pinned dependencies and the effective abc module.
After the move to `src/`, Lake [checked the relocated inputs](rel-build.log.gz),
reused unchanged artifacts and [built the bounded solution](run-bounded.log.gz).
Some replayed diagnostics therefore show the earlier `source/` path.
The dependency setup applies the pinned compatibility patches, which produce Lake warnings
about local changes in the dependency repositories. Machine-specific paths in these logs
have been abbreviated.

The reproduction command on the verification host used `PARALLEL=1 JOBS=20 ./verify.sh`
with `CON_LECHE` set as in the root README. The default runs the checks sequentially.
The [script digests](scripts.sha256) identify the tools used here.
The four [graph digests](graph.sha256) cover the uncompressed tables. The distributed
[closure](../closure/) matches all four digests. Of 1,375 local modules in the import
closure, 666 contribute the 18,248 local declarations reached from the theorem.
The rest of the declarations come from external libraries.

This verification covers the bounded theorem's dependency closure. Earlier checks of the
qualitative theorem are [archived separately](../qualitative/).
