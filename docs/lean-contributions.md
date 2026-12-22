# Contributing to the Lean formalization

The root Lake project proves, with no hypotheses, that `ℤ` is Diophantine in `ℚ` with explicit bounds,
together with its corollaries on Mazur's conjecture and on Hilbert's tenth problem over `ℚ`. The statements are in `comparator/`, the proof is in `src/`, and the build and
check tools are in `scripts/lean/`. The project uses Lean 4.34.1, the Mathlib and dependency revisions in
`lake-manifest.json`, and OpenAI math at the revision in `openai-math.rev`. Do not update these pins
incidentally to a proof.

## Current mathematical scope

| Statement | Challenge | Solution |
|---|---|---|
| One integer polynomial defines `ℤ` in `ℚ` with at most 292,890,231,498 variables, degree at most `D` and coefficients at most `2^D` | `ZInQ.Bounds.target` in `comparator/challenge.lean` | `ZInQ.DegreeBound.headline_bounded` |
| Mazur's conjecture on the topology of rational points is false | `ZInQ.Mazur.target` in `comparator/Mazur.lean` | `ZInQ.Mazur.conjecture_false` |
| Hilbert's tenth problem over `ℚ` has a negative answer if it has one over `ℤ` | `ZInQ.Hilbert10.target` in `comparator/Hilbert10Q.lean` | `ZInQ.Hilbert10.rationals_of_integers` |
| Hilbert's tenth problem over `ℚ` has a negative answer | `ZInQ.Hilbert10.rationals_undecidable` in `comparator/Hilbert10/Challenge.lean` | `ZInQ.Hilbert10.rationals_undecidable` |

Here `D = T^65536` with `T = 2^(2^(3·2^41600000))`. The first three challenge files import only Mathlib and
contain definitions only; `comparator/solution.lean` proves all three. The negative answer over `ℤ`, the
theorem of Davis, Putnam, Robinson and Matiyasevich, is a hypothesis of the third statement.

The fourth statement has no hypothesis. `comparator/Hilbert10/Challenge.lean` is its reference statement: it
imports only Mathlib, repeats the definitions of `comparator/Hilbert10Q.lean` that the statement needs, and
ends with the theorem, proved by `sorry`. `comparator/Hilbert10/Solution.lean` proves the theorem and does not
import the reference. Its proof combines the third theorem with `ZInQ.Hilbert10.integers_undecidable`
(`src/Corollaries/Hilbert10Z.lean`), which rests on `Hilbert10.not_computablePred_intSolvable` of
[cameronfreer/hilbert10](https://github.com/cameronfreer/hilbert10), ported in
`src/ZInQKernel/Contrib/Hilbert10/`. The two files under `comparator/Hilbert10/ExpectedFailures/` are solutions
that the checker must reject.

This does not formalize the manuscript's explicit quartics. The frozen target,
`docs/frozen-target/BoundedIntegerPolynomial.lean` (292,890,231,905 variables, degree below `2↑↑7`,
coefficients below `2↑↑8`), remains unproved. `scripts/check_target.py` checks that `ZInQ.FrozenTarget` in
`src/ZInQKernel/Target.lean` states it token for token. The earlier root kernel project, its five registered
premises and the accepted helper snapshot `lean/` were removed from the tree and remain in its history.

## Submit a focused proof

Put new modules in `src/` with imports of the specific declarations they use, and import them from
`comparator/solution.lean`, from `comparator/Hilbert10/Solution.lean` or from a module one of them imports:
`scripts/lean/check_source.py` rejects modules outside the import closure of `Hilbert10.Solution`, which
imports `solution`. A change to a challenge file or to the reference statement in `comparator/` changes a
statement. Keep it separate and explain why it is needed. The reference statement must keep its definitions
identical to those of `comparator/Hilbert10Q.lean`; the same script checks this.

## Build and check

On Linux, from the repository root, with about 100 GB of free disk:

```sh
scripts/lean/setup.sh
(cd openai-math/lean && lake update && lake exe cache get)
lake build
elan toolchain install leanprover/lean4:v4.37.0
export CON_LECHE="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 elan which con-leche)"
NEGATIVE=1 scripts/lean/verify.sh
```

`verify.sh` runs the statement tests, then checks the four theorems with con-leche in verified mode, alone,
against requests built from the challenges and against the reference statement, and compares the dependency
graph of the bounded theorem with `scripts/lean/graph.sha256`. A pull request that changes Lean sources records its run in
`scripts/lean/results.txt` and updates `scripts/lean/inputs.sha256` (and `scripts/lean/scripts.sha256` when
a script changes).

The `Headline` workflow cannot build the project on a hosted runner. It checks the scripts against
`scripts.sha256`, every Lean source and Lake file against `inputs.sha256`, the statements and the solution's
import closure, and the frozen target, and tests these checks on altered copies. The digests come with each
pull request, so CI shows consistency, not approval: no CI job builds the Lean proof or checks it with
con-leche, and reviewers compare the sources and the recorded run with the base. See
[scripts/lean/README.md](../scripts/lean/README.md).

## Acceptance

Lean PRs follow the active [Protocol B contributor guide](research-review/README.md):
both approved models review the exact revision. Qualifying Lean-only changes use
the [Lean profile](research-review/protocol-b-setup.md#lean-profile): models check
statements, definitions, hypotheses, axioms, published-leaf assumptions, pins
and contract changes, using the recorded build and checker output. They do not re-prove
theorem proof bodies. Temporary Option A
also requires inspection of every changed Lean hunk, including proofs and
generated or vendored code, for execution and checking-environment effects.
Missing inspection is recorded as incomplete scope. Mixed manuscript, record
or gate changes use full review.
A PR that changes the package under `qualitative/`, or a file under `src/`,
follows the
[owner-attested Lean evidence](research-review/protocol-b-setup.md#owner-attested-lean-evidence)
lane. The configured hosted runners build no Lean project from either folder,
so a repository
admin first posts a record of a local build and an independent kernel check.
Reviewers then check the registered statement, the axioms, the PR's own
statement file and every other changed file in full. Two things are outside
their required reading: the proof bodies of the package's own changed Lean
modules, and new files in `src/ZInQBridge/TauCetiMW/` or
`src/ZInQKernel/Contrib/TauCeti/` that the gate found byte-identical to a
source in the package's input list. Any other file under `src/` has no build
evidence and gets ordinary review.
One paid round is followed by a maintainer decision; another review requires a
write collaborator's `/protocol-b review`. Only a repository admin can override
a finding or incomplete-scope item, with affected claims not outside reviewed.
Editorial notes do not block. There is no mandatory second human or CODEOWNERS
approval. Compilation or queuing alone does not replace the required review.

The repository's default-branch workflow publishes `Protocol B / review` through
the designated App; the former protected controller is retired. The
[dated operator readback](research-review/reviews/activation-2026-11-13/README.md)
records the App binding, computation requirements and up-to-date protection
observed for the public repository, with their verification limits.

Proof-only PRs need not rewrite the manuscript. A PR promoting a new polynomial
record still needs the complete current TeX and matching PDF required by
`docs/release-policy.md`. Licenses and third-party attribution remain as stated
in the repository. The Apache 2.0 licence in `src/` covers only the Deicyde fork's
original material in `comparator/`, `src/` and `scripts/lean/` (see `src/NOTICE`); it grants
no licence to any other material.
