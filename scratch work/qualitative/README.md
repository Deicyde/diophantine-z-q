# Archived qualitative proof

The [original checkout](https://github.com/Deicyde/diophantine-z-q/tree/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9) contains the exact
source paths and Lake configuration used for the qualitative check. This directory
preserves the old statement, generation scripts, closure and verification logs.
Run its historical commands in that checkout. The active bounded proof is described
in the [root README](../../README.md).

# ℤ is Diophantine in ℚ

The theorem [`ZInQ.Bridge.headline`](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source/ZInQBridge/RootNumber/Sign.lean) proves that one polynomial
P with integer coefficients has the following property. For each rational q, there is a rational tuple w
with P(q, w) = 0 exactly when q is an integer. The theorem quantifies over the number of witnesses and over P.
It imposes no explicit bounds on the number of witnesses, the degree or the coefficients.

```lean
import ZInQBridge.RootNumber.Sign

example : ZInQ.Headline := ZInQ.Bridge.headline
```

The starting point was [PR #583](https://github.com/Deicyde/diophantine-z-q/pull/583), merged at
[`30e94efb0`](https://github.com/Deicyde/diophantine-z-q/commit/30e94efb0f485dc9484c8a8b8135924f8416c9d1).
The [target](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source/ZInQKernel/Target.lean) and the proof are unchanged. The build uses Lean 4.34.1,
Mathlib `d13f23b7` and openai/math `25d68c07`.

## What to inspect

| Location | Contents |
| --- | --- |
| [source](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source/) | The 1,369 project modules reachable by imports from `ZInQBridge.RootNumber.Sign`. |
| [source/closure](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source/closure/) | The names and direct references of the 496,680 constants reachable from the theorem, including dependencies in other packages. |
| [comparator](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/comparator/) | Only the [statement that ℤ is Diophantine in ℚ](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/comparator/Challenge.lean). |
| [scratch work](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/) | The [original project](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/original/), extraction tools, input checksums and verification records. |

The [statement](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/comparator/Challenge.lean) imports three Mathlib modules and defines one proposition,
`ZInQ.Headline`. It declares no axioms and contains no proof or placeholder.
The [solution](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source/ZInQBridge/RootNumber/Sign.lean) proves that proposition independently.
Lean [reports](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/extract.log) only its standard foundations
`propext`, `Classical.choice` and `Quot.sound` for the proof.

The [manuscript](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/original/diophantine_zq.pdf),
[blueprint](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/original/blueprint/), [contributors](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/original/CONTRIBUTORS.md)
and [research board](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/original/docs/one-proof/OPEN.md) live with the original project.
Its Lean 4.35 build and contribution checks run from that directory.

## Verification

**The [proof alone](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/solution-only.log) and both comparisons passed in verified mode.**
The statement was also checked on its own. As a negative test, the checker rejected a proof of `True` with the same name as the solution.

| Comparison | Theorem checked | Accepted solution records |
| --- | --- | ---: |
| [Compiled dependencies](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/modules.log) | `ZInQ.Bridge.headline` | 483,181 |
| [Theorem-only exports](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/exports.log) | `ZInQ.Bridge.headline` | 483,180 |

The [verification record](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/README.md) includes the build inputs and logs.
The first build compiled all 16,068 imported openai/math modules from source. The second used that
pinned dependency version and rebuilt the project with the statement-only challenge.

A separate check of **every declaration in every imported module** stopped on the checker’s 32-bit
exponent limit in the private theorem `ZInQ.ExplicitCutoffBounds.d_def`. That module contributes zero
declarations to the headline. The [scope note](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/README.md#scope-of-the-check)
records the diagnostic.

## Read the closure

The [module table](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source/closure/modules.tsv) lists each module loaded for the solution, whether its
source is in this project and how many reachable declarations it contains. An import can contain
declarations the proof never uses. All imported project files remain intact so that Lean can elaborate
their syntax, notation, attributes, instances and tactics.

The declaration graph follows references in types, proofs, definitions and opaque bodies. It also tracks
inductive constructors, their parent types and the inductives associated with recursors. Row zero is the
headline. Each row of `declarations.tsv.gz` gives an ID, Lean name, module and kind. The matching row of
`dependencies.tsv.gz` lists the IDs that declaration directly references. IDs are assigned in breadth-first
order. This graph uses the same rules as the proof audit in #583. The independent export also includes the
complete inductive blocks needed by the checker.

```sh
python3 'scratch work/check_graph.py'
python3 'scratch work/why.py' ZInQ.Bridge.RootNumber.rank_curve_959
python3 'scratch work/why.py' OAI.NumberTheory.BSD.RADCOM.independent
```

## Rebuild on Linux

Start at the project root, with elan, Python 3 and Git installed. Use a large machine and allow at least
100 GB of free space for compilation, dependency caches and the two optional raw exports.

```sh
python3 -B 'scratch work/check_source.py'
./setup.sh
(cd openai-math/lean && lake update && lake exe cache get)
LEAN_NUM_THREADS=48 lake build
```

The three pinned inputs are `lean-toolchain`, `lake-manifest.json` and `openai-math.rev`.
Only run `lake update` in `openai-math/lean`. Its lakefile applies the compatibility patches to its dependencies.
The build here has two default targets, the solution library and the single challenge.

To check the compiled modules and regenerate the graph, use a con-leche binary from Lean 4.37.0.
Keep the project's own toolchain at 4.34.1. Fresh results go under `.lake/recheck/`.

```sh
elan toolchain install leanprover/lean4:v4.37.0
export CON_LECHE="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 elan which con-leche)"
./verify.sh
```

To repeat both comparisons, also build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680)
using the project's compiler. In the same shell, run these commands to write the large NDJSON files
under `.lake/recheck/exports`.

```sh
git clone https://github.com/leanprover/lean4export 'scratch work/lean4export'
git -C 'scratch work/lean4export' checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
(cd 'scratch work/lean4export' && ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export)
export LEAN4EXPORT="$PWD/scratch work/lean4export/.lake/build/bin/lean4export"
./verify.sh
```

### How the comparison works

A definition of a proposition alone gives [con-leche](https://github.com/leanprover/con-leche#--compare)
no theorem to check. After the build, [verify.sh](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/verify.sh) generates a temporary module that imports
`Challenge` and requests a proof of `ZInQ.Bridge.headline : ZInQ.Headline` using a `sorry` placeholder.
Only the checker reads that module as a goal. The solution has already compiled, and its exported proof
has no dependency on the temporary module or on `sorryAx`.

The checker counts every requested proof in its generic “axioms justified” total. The script requires
one requested proof, a successful exit in verified mode and the explicit result
`theorem ZInQ.Bridge.headline justified by the solution`. It removes the temporary module on exit.
For compiled modules `--constant=ZInQ.Bridge.headline` selects the theorem and its dependencies.
The NDJSON inputs contain the corresponding declarations and the blocks needed to check them.

## Provenance

At the reorganization, [scratch work/original](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/original/) preserved all 33,943 tracked files
of [the merged repository](https://github.com/Deicyde/diophantine-z-q/tree/30e94efb0f485dc9484c8a8b8135924f8416c9d1).
The original Git tree is `b78b8cdb208697946c8d9cbf524eb474d1568cad`.
The root Lake project imports no modules from that directory.
Run `python3 -B 'scratch work/check_source.py' --original` to replay the 65 compatibility changes
in memory and compare all 1,369 active Lean files byte for byte.

The [headline workflow](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/.github/workflows/headline.yml) checks the source correspondence, challenge,
graph and recorded digests. Rebuilding and running the external checker require the Linux setup above.
The separate research, contributor and Pages workflows use the project under `scratch work/original`.

See [NOTICE](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/NOTICE), [LICENSE](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/LICENSE) and [third-party notices](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/THIRD_PARTY_NOTICES.md).
Original upstream material with no stated licence keeps that status.
