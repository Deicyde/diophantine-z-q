# A Lean proof that ℤ is Diophantine in ℚ

[**Read the statement**](comparator/Challenge.lean) · [**Go to the proof**](proof/ZInQBridge/RootNumber/Sign.lean#L181-L182) · [**Contributors**](CONTRIBUTORS.md) · [**Linux rerun**](audit/results.txt) · [**Verification record**](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/README.md)

There is one polynomial with integer coefficients such that, for every rational number
$q$, its equation at $q$ has a rational witness tuple exactly when $q$ is an integer.
Both the polynomial and the number of witnesses are chosen before $q$.

```lean
import ZInQBridge.RootNumber.Sign

example : ZInQ.Headline := ZInQ.Bridge.headline
```

The theorem has no hypotheses. Its [definition](proof/ZInQKernel/Target.lean) uses
`Fin.cons q w` to put the tested rational in the first coordinate. It gives no numerical bound
on degree, variables or coefficients. The repository’s bounded target and manuscript records are unchanged.

## How the proof fits together

1. **Height.** [ClassicalABC](proof/ZInQBridge/ClassicalABC.lean) converts the strict, pairwise-coprime
   abc inequality in [OpenAI math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2)
   to the kernel’s formulation. Coprimality with the sum follows from coprimality of the summands.
   The radicals agree by definition and replacing the constant $K$ by $\max(K,1)$ ensures positivity.
   [Height](proof/ZInQBridge/Height.lean) uses the [six-contact identity](proof/ZInQKernel/Contrib/OneProof/BhargavaBurungale/HeightFromABC.lean)
   to obtain `SixContactMinExists`, with a constant that may be chosen after applying abc.
2. **Sign.** For positive squarefree $\ell\equiv11\pmod{12}$, consider
   $E_\ell\colon y^2=x(x-\ell)(x+3\ell)$. The proof uses modularity of $E_{-1}$,
   the [twisted functional equation](proof/ZInQBridge/RootNumber/TwistFE.lean) and
   [agreement of Euler factors away from the bad primes](proof/ZInQBridge/RootNumber/Rigidity.lean).
   With the Fricke convention $f\mid W_N=-wf$ and $N=2^a3^b$, the sign is
   $-w(2/\ell)^a$ in Jacobi notation. The [rank-one curves at 959 and 1139](proof/ZInQBridge/RootNumber/Calibration.lean)
   have opposite Jacobi symbols and both have sign $-1$. [Sign](proof/ZInQBridge/RootNumber/Sign.lean)
   therefore gives sign $-1$ throughout the family.
3. **Poles.** [RootNumber](proof/ZInQBridge/RootNumber.lean#L72-L145) deduces vanishing at the centre
   $s=1$, identifies the L-function on $\operatorname{Re}(s)>3/2$ and applies
   `BSD.RADCOM.independent` at lower bound one to obtain a rational point of infinite order.
   For the curves whose explicit 2-Selmer system has eight elements, descent and the simultaneous
   construction give `PoleCompleteness`. The alternative Cassels–Tate square hypothesis is absent from the proof’s dependencies.
4. **Assembly.** [MainQualitative](proof/ZInQKernel/MainQualitative.lean) combines the height and pole
   results with the slope representation proved using Green–Tao and the good-prime density theorem.
   The [qualitative construction](proof/ZInQKernel/Qualitative/) chooses its multiplication guard
   and precision shift after the height constant, then produces a single integer polynomial.

## What is in this directory

This is a separate **Lean 4.34.1** project. Run its commands from `qualitative/`.
The parent project keeps its own Lean 4.35.0 toolchain, targets and dependency versions.
The proof comes from [fork PR 583](https://github.com/Deicyde/diophantine-z-q/pull/583) and the [checked source snapshot](https://github.com/Deicyde/diophantine-z-q/tree/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9) in [PR 584](https://github.com/Deicyde/diophantine-z-q/pull/584).

[prepare.py](prepare.py) assembles exactly 1,369 Lean modules under the ignored `source/` directory.
It checks each file against [the input hashes](audit/inputs.sha256) before copying it.

| Modules | Origin |
| ---: | --- |
| 128 | [proof/](proof/) contains 88 modules absent from the parent checkout and 40 variants of parent modules. |
| 705 | Unchanged files in [ZInQKernel](../ZInQKernel/), [lean/ZInQ](../lean/ZInQ/) and [ThirdParty/GreenTao](../ThirdParty/GreenTao/). |
| 536 | The two Tau Ceti ports from the [pinned fork](https://github.com/Deicyde/diophantine-z-q/tree/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source), fetched by sparse Git checkout. Set `TAU_SOURCE` to an existing checkout’s absolute `source/` path to reuse a local copy. |

The assembler refuses to overwrite differing generated files. To repeat from scratch, move any existing generated
`source/` directory aside first. [check_source.py](audit/check_source.py) checks the full import closure, the statement
and the other build inputs. A modified parent file will fail its hash check. Use the PR revision to reproduce this result.

## Build and check on Linux

Use Git, Python 3.9 or later, Bash, GNU coreutils and elan. Allow at least 100 GB of free space and
adjust parallelism to available memory. The pinned Mathlib revision is
[`d13f23b7`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Run `lake update` only inside the pinned OpenAI project, whose lakefile patches its dependencies.

```sh
cd qualitative
python3 -B prepare.py
python3 -B audit/check_source.py
./setup.sh
(cd openai-math/lean && lake update && lake exe cache get)
LEAN_NUM_THREADS=48 lake build
```

Use the checker from Lean 4.37.0 while keeping the project compiler at 4.34.1.

```sh
elan toolchain install leanprover/lean4:v4.37.0
export CON_LECHE="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 elan which con-leche)"
./verify.sh
```

This runs [con-leche](https://github.com/leanprover/con-leche#--compare) with
`--verified --olean --constant=ZInQ.Bridge.headline --compare`, extracts the dependency graph,
checks its axioms and compares all four [graph digests](audit/graph.sha256). The logs and tables
go under `.lake/recheck/`. The [published graph](https://github.com/Deicyde/diophantine-z-q/tree/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source/closure)
has 496,680 reachable constants, including declarations from external libraries.

To repeat the **solution-only check** and **export comparison**, also set `LEAN4EXPORT` in the same shell.

```sh
git clone https://github.com/leanprover/lean4export .lake/lean4export
git -C .lake/lean4export checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
(cd .lake/lean4export && ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export)
export LEAN4EXPORT="$PWD/.lake/lean4export/.lake/build/bin/lean4export"
./verify.sh
```

## What the comparisons establish

The [challenge](comparator/Challenge.lean) imports three Mathlib modules and defines only `ZInQ.Headline`.
It contains no axiom, theorem or placeholder. The solution and challenge compile as separate entry modules.
After the build, [verify.sh](verify.sh) creates a temporary file importing only `Challenge`. It uses
a single `sorry` to ask the checker for a proof of the named theorem. The checker calls that request
“1 axioms justified” and explicitly records the theorem it matched. The script deletes the temporary file
on exit. The proof imports neither that file nor the challenge.

The [solution-only check](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/solution-only.log) accepted the proof with no challenge present.
Both the [compiled comparison](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/modules.log) and [export comparison](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/exports.log)
passed on the pinned inputs. A [negative test](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/negative.log) rejected a same-name proof of `True`.
The [extracted dependencies](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/graph.txt) include only Lean’s standard `propext`,
`Classical.choice` and `Quot.sound` as axioms. There is no `sorryAx` dependency.

A separate [all-imports diagnostic](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/scratch%20work/verification/all-imports.log) reached con-leche’s 32-bit exponent
limit in the private theorem `ZInQ.ExplicitCutoffBounds.d_def`. The
[module table](https://github.com/Deicyde/diophantine-z-q/blob/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9/source/closure/modules.tsv) records zero reachable declarations from that module.
The checks above cover the named theorem and its dependencies. No claim is made for every unrelated declaration
in every imported file.

See [contributors](CONTRIBUTORS.md) and [third-party notices](THIRD_PARTY_NOTICES.md) for authorship, adaptations and licences.
