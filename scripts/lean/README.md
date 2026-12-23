# Building and checking the Lean proof

These tools build the root Lean project and check the three theorems of [comparator/](../../comparator/)
with [con-leche](https://github.com/leanprover/con-leche#--compare), Lean's independent checker.

| File | Purpose |
| --- | --- |
| [setup.sh](setup.sh) | Fetches openai/math at the revision in `openai-math.rev` into `openai-math/` |
| [verify.sh](verify.sh) | Builds the project, runs the tests, compares each challenge with the solution and checks the dependency graph |
| [check_source.py](check_source.py) | Checks the statements and the solution's import closure; with `--recorded`, every source against `inputs.sha256` |
| [ComparatorTest.lean](ComparatorTest.lean) | Tests that the challenge files mean what they say, compiled apart from the project |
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

The three challenge files are not Lake targets, because each ends in a `sorry`; `verify.sh` compiles them. Use
the checker from Lean 4.37.0 while keeping the project compiler at 4.34.1:

```sh
elan toolchain install leanprover/lean4:v4.37.0
export CON_LECHE="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 elan which con-leche)"
NEGATIVE=1 scripts/lean/verify.sh
```

`verify.sh` compiles the three challenges and runs the tests, then runs con-leche four times in verified mode
with `--olean`: once on `solution` alone, with one `--constant` for each of the three theorems, and once with
`--compare` for each challenge, with that challenge's theorem as the `--constant` and `solution` as the
solution. It then extracts the dependency graph of the bounded theorem and compares its four table digests with
[graph.sha256](graph.sha256). With `NEGATIVE=1` it also checks that three wrong solutions of each challenge are
rejected, each for its own reason (below). Logs and tables go under `.lake/recheck/`. Set `PARALLEL=1` only if
the machine can run four checkers and the extractor at once.

The optional `LEAN4EXPORT` variable adds an export-based solution-only check and a comparison of theorem-only
exports:

```sh
git clone https://github.com/leanprover/lean4export .lake/lean4export
git -C .lake/lean4export checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
(cd .lake/lean4export && ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export)
export LEAN4EXPORT="$PWD/.lake/lean4export/.lake/build/bin/lean4export"
scripts/lean/verify.sh
```

The export comparison has not been run for these theorems; [results.txt](results.txt) records the checks that
were.

## The challenges and the solution

Each challenge file of [comparator/](../../comparator/README.md) imports at most three Mathlib modules, holds
the definitions that its statement needs and ends with one theorem whose proof is a `sorry`. The layout is the
one of Lean's Comparator and of the comparator challenges of Cameron Freer's projects: a reader checks one
short file, and the checker shows that the solution proves it.

| Challenge | Open theorem | Type |
| --- | --- | --- |
| [challenge.lean](../../comparator/challenge.lean) | `ZInQ.DegreeBound.headline_bounded` | `ZInQ.Bounds.target` |
| [Mazur.lean](../../comparator/Mazur.lean) | `ZInQ.Mazur.conjecture_false` | `¬ MazurConjecture` |
| [Hilbert10Q.lean](../../comparator/Hilbert10Q.lean) | `ZInQ.Hilbert10.rationals_undecidable` | `¬ ComputablePred RatCodeSolvable` |

[solution.lean](../../comparator/solution.lean) declares theorems of the same three names, so it cannot import
the challenges. Its definitions come from [SolutionDefinitions/](../../comparator/SolutionDefinitions/), one
module for each challenge with the same imports and the same definitions; the modules for the last two add the
names that the proof is written with (`ZInQ.Mazur.target`, `ZInQ.Hilbert10.IntCodeSolvable`, `Hilbert10Z`,
`Hilbert10Q` and `ZInQ.Hilbert10.target`).

* [check_source.py](check_source.py) requires that each challenge holds exactly its Mathlib imports, its
  definitions and its open theorem, that its copy in `SolutionDefinitions/` has the same imports and namespaces
  and no declaration other than definitions, that each definition of the challenge is the text of the same
  definition in the copy, and that no module of the solution imports a challenge.
* `verify.sh` compiles each challenge as a module of its own name with only the dependencies on the search
  path, and accepts one message, the warning for the open proof. [ComparatorTest.lean](ComparatorTest.lean)
  then checks, with the same path, what the definitions mean on examples.
* con-leche compares each compiled challenge with `solution`. It reads the challenge and its imports from the
  trusted directories only (the compiled challenges, the dependencies and Lean's own library). The solution
  must contain a theorem of the same name and type, with every definition in the type declared alike, and must
  use no axiom beyond the standard three. The checker reports the open theorem as "1 axioms justified by the
  solution" and names it.
* With `NEGATIVE=1`, three solutions of each challenge must fail. The challenge itself, used as its own
  solution, is declined for its use of `sorryAx`.
  [WeakenedStatement.lean](../../comparator/ExpectedFailures/WeakenedStatement.lean) proves `True` under the
  name of each theorem and is rejected for its type.
  [AlteredSemantics.lean](../../comparator/ExpectedFailures/AlteredSemantics.lean) proves the same words after
  changing one definition in each statement, and is rejected because the definitions differ: `BoundedHeadline`
  without its three limits and its converse direction, `MazurConjecture` about the closure itself in place of
  its connected components, and `RatCodeSolvable` as the halting problem.

The solution-only check accepts the proof with no challenge present. [Extract.lean](Extract.lean) checks the
type of each of the three theorems, of `ZInQ.Hilbert10.rationals_of_integers` and of
`ZInQ.Hilbert10.integers_undecidable`, and that each depends only on Lean's `propext`, `Classical.choice` and
`Quot.sound`, and the [graph check](check_graph.py) rejects `sorryAx` and the Cassels–Tate assumptions in the
bounded theorem's graph. An all-imports check stops at con-leche's 32-bit exponent limit in the private theorem
`ZInQ.ExplicitCutoffBounds.d_def`, a module with no reachable declarations in that graph. The checks cover the
named theorems and their dependencies, not every declaration of every imported file.

The comparison shows that the solution proves the theorem that a challenge states. Whether the definitions of a
challenge say what they are meant to say is for a reader of that file to judge.

## In CI

The `Headline` workflow cannot build the project on a hosted runner. It checks the shell scripts' syntax, these
scripts against `scripts.sha256`, every source and Lake file against `inputs.sha256`, the statements and the
import closure, and the frozen target with `scripts/check_target.py`, and [test_checks.py](test_checks.py) tests those
checks on altered copies. The digests come with each pull request, so CI shows consistency, not approval: no CI
job builds the Lean proof or checks it with con-leche.
