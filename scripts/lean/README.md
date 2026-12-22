# Building and checking the Lean proof

These tools build the root Lean project and check the four theorems of [comparator/](../../comparator/)
with [con-leche](https://github.com/leanprover/con-leche#--compare), Lean's independent checker.

| File | Purpose |
| --- | --- |
| [setup.sh](setup.sh) | Fetches openai/math at the revision in `openai-math.rev` into `openai-math/` |
| [verify.sh](verify.sh) | Builds the project, runs the tests, checks the four theorems and the dependency graph |
| [check_source.py](check_source.py) | Checks the statements and the solution's import closure; with `--recorded`, every source against `inputs.sha256` |
| [ComparatorTest.lean](ComparatorTest.lean) | Tests that the challenge files mean what they say |
| [ReferenceTest.lean](ReferenceTest.lean) | The same tests for the reference statement of the fourth theorem, compiled apart from the project |
| [test_checks.py](test_checks.py) | Tests `check_source.py` and `scripts/check_target.py` on altered copies of the tree |
| [Extract.lean](Extract.lean), [check_graph.py](check_graph.py) | Extract and check the declaration graph of the bounded theorem |
| [inputs.sha256](inputs.sha256), [scripts.sha256](scripts.sha256), [graph.sha256](graph.sha256) | Digests of the checked sources, these scripts and the graph tables |
| [results.txt](results.txt) | The last Linux run |

## Build and check on Linux

Use Git 2.35 or later, Python 3.9 or later, Bash, GNU coreutils and elan. Allow at least 100 GB of free
space and adjust parallelism to the available memory: each con-leche run peaked at about 37 GiB. The pinned
Mathlib revision is [`d13f23b7`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Run `lake update` only inside the pinned OpenAI project, whose lakefile patches its dependencies. From the
repository root:

```sh
python3 -B scripts/lean/check_source.py --recorded
scripts/lean/setup.sh
(cd openai-math/lean && lake update && lake exe cache get)
LEAN_NUM_THREADS=48 lake build
```

`lake build challenge` checks the three definition-only statements alone. The reference statement of the
fourth theorem is not a Lake target, because it ends in a `sorry`; `verify.sh` compiles it. Use the checker
from Lean 4.37.0 while keeping the project compiler at 4.34.1:

```sh
elan toolchain install leanprover/lean4:v4.37.0
export CON_LECHE="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 elan which con-leche)"
NEGATIVE=1 scripts/lean/verify.sh
```

`verify.sh` runs the tests, then con-leche three times in verified mode with `--olean` and one `--constant` for
each theorem: once on `Hilbert10.Solution` alone, with all four theorems; once with `--compare` against a
request built from the three challenges, with `solution` as the solution; and once with `--compare` against the
reference statement, with `Hilbert10.Solution` as the solution. It then extracts the dependency graph of the
bounded theorem and compares its four table digests with [graph.sha256](graph.sha256). With `NEGATIVE=1` it also
checks that a theorem of type `True` under each of the three requested names is rejected, and that three wrong
solutions of the reference statement are rejected, each for its own reason (below). Logs and tables go under
`.lake/recheck/`. Set `PARALLEL=1` only if the machine can run three checkers and the extractor at once.

The optional `LEAN4EXPORT` variable adds an export-based solution-only check and a comparison of theorem-only
exports:

```sh
git clone https://github.com/leanprover/lean4export .lake/lean4export
git -C .lake/lean4export checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
(cd .lake/lean4export && ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export)
export LEAN4EXPORT="$PWD/.lake/lean4export/.lake/build/bin/lean4export"
scripts/lean/verify.sh
```

The export comparison covers the three definition-only challenges, not the reference statement, and has not
been run for these theorems; [results.txt](results.txt) records the checks that were.

## What the comparisons establish

Each of the three challenge files imports at most three Mathlib modules and contains definitions only: no
axiom, theorem or placeholder. The solution and the challenges compile as separate entry modules. After the build, `verify.sh`
writes a temporary file that imports only the challenges and uses one `sorry` per theorem to ask the checker for
a proof of each named theorem; the checker reports these requests as "axioms justified" and names each theorem it
matched. The script deletes the temporary file on exit, and the proof imports neither it nor any test.

The solution-only check accepts the proof with no request present. [Extract.lean](Extract.lean) checks the type of
each of the four theorems and of `ZInQ.Hilbert10.integers_undecidable`, and that each depends only on Lean's
`propext`, `Classical.choice` and `Quot.sound`, and the
[graph check](check_graph.py) rejects `sorryAx` and the Cassels–Tate assumptions in the bounded theorem's graph. An all-imports check stops at
con-leche's 32-bit exponent limit in the private theorem `ZInQ.ExplicitCutoffBounds.d_def`, a module with no
reachable declarations in that graph. The checks cover the named theorems and their dependencies, not every
declaration of every imported file.

## The reference statement of the fourth theorem

[comparator/Hilbert10/Challenge.lean](../../comparator/Hilbert10/Challenge.lean) states Hilbert's tenth problem
over ℚ in one file that imports three Mathlib modules: five definitions and the theorem
`ZInQ.Hilbert10.rationals_undecidable`, whose proof is a `sorry`. The layout follows the comparator challenges of
Cameron Freer's projects: a reader checks one short file, and the checker shows that the solution proves it.

* [check_source.py](check_source.py) requires that the file holds exactly its imports, those five definitions and
  that theorem, that each definition is the text of the same definition in
  [Hilbert10Q.lean](../../comparator/Hilbert10Q.lean), and that no module of the solution imports the file.
* `verify.sh` compiles the file as the module `Challenge` with only the dependencies on the search path, and
  accepts one message, the warning for the open proof. [ReferenceTest.lean](ReferenceTest.lean) then checks, with
  the same path, what the definitions mean on examples.
* con-leche compares that module with `Hilbert10.Solution`: the solution must contain a theorem of the same name
  and type, with every definition in the type declared alike, and must use no axiom beyond the standard three.
* With `NEGATIVE=1`, three solutions must fail. The reference itself, used as its own solution, is declined
  for its use of `sorryAx`. [WeakenedStatement.lean](../../comparator/Hilbert10/ExpectedFailures/WeakenedStatement.lean)
  proves `True` under the theorem's name and is rejected for its type.
  [AlteredSemantics.lean](../../comparator/Hilbert10/ExpectedFailures/AlteredSemantics.lean) proves the same
  words after redefining `RatCodeSolvable` as the halting problem, and is rejected because the definitions
  differ.

## In CI

The `Headline` workflow cannot build the project on a hosted runner. It checks the shell scripts' syntax, these
scripts against `scripts.sha256`, every source and Lake file against `inputs.sha256`, the statements and the
import closure, and the frozen target with `scripts/check_target.py`, and [test_checks.py](test_checks.py) tests those
checks on altered copies. The digests come with each pull request, so CI shows consistency, not approval: no CI
job builds the Lean proof or checks it with con-leche.
