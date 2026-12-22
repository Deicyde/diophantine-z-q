# A Lean proof that ℤ is Diophantine in ℚ, with explicit bounds

[**Read the statement**](comparator/challenge.lean) · [**Go to the proof**](comparator/solution.lean) · [**Contributors**](CONTRIBUTORS.md) · [**Linux rerun**](audit/results.txt) · [**Verification record**](https://github.com/Deicyde/diophantine-z-q/blob/abbf6066d340594257f5ceca0844a57f58a83610/scratch%20work/verification/README.md)

There is one polynomial $P(q,w_1,\ldots,w_n)$ with integer coefficients such that, for every rational
number $q$, the equation $P = 0$ has a rational witness tuple exactly when $q$ is an integer.
The polynomial and the number of witnesses are chosen before $q$. The same polynomial meets
all three bounds below.

Let $T = 2^{2^{3\cdot 2^{41\,600\,000}}}$ and $D = T^{65\,536}$.

| Quantity | Inclusive upper bound | Setting in [challenge.lean](comparator/challenge.lean) |
| --- | ---: | --- |
| Variables, including $q$ | 292,890,231,498 | `maxVariables` |
| Total degree | $D$ | `maxDegree` |
| Absolute value of every coefficient | $2^D$ | `maxAbsCoefficient` |

```lean
import solution

example : ZInQ.Bounds.target := ZInQ.DegreeBound.headline_bounded
```

The theorem has no hypotheses. These are upper bounds: the proof establishes existence without
writing out the coefficients. The unbounded statement [`ZInQ.Headline`](proof/ZInQKernel/Target.lean)
and its proof [`ZInQ.Bridge.headline`](proof/ZInQBridge/RootNumber/Sign.lean#L181-L182) remain in the
project. The repository’s frozen target in [ZInQKernel/Target.lean](../ZInQKernel/Target.lean) asks for at
most 292,890,231,905 variables, total degree below $2\uparrow\uparrow 7$ and coefficients below $2\uparrow\uparrow 8$.
This result uses fewer variables but much larger degree and coefficient bounds, so neither statement
implies the other. The frozen target and the manuscript records are unchanged.
The directory keeps the name under which it was first submitted.

## The statement and how to change a bound

The [comparator](comparator/) contains exactly two Lean files.

* [challenge.lean](comparator/challenge.lean) imports three Mathlib modules. It defines
  `ZInQ.BoundedHeadline v d c`, the reference functions `ZInQ.Bounds.referenceDegree` and
  `ZInQ.Bounds.referenceCoefficient`, the three current limits and `ZInQ.Bounds.target`.
  It contains no axiom, proof declaration or placeholder.
* [solution.lean](comparator/solution.lean) combines the estimates and proves
  `ZInQ.DegreeBound.headline_bounded : ZInQ.Bounds.target` without hypotheses.

The three `max…` definitions at the end of the challenge set the target. Each accepts any natural
number expression. The degree and coefficient settings use separate calls to the reference
functions, so changing `maxDegree` leaves `maxAbsCoefficient` unchanged. Keep large numbers
symbolic. The proof in solution.lean is stated for the current values, so changing any limit, even
to a weaker one, needs a matching change there, and a lower target needs a proof of the improved
estimate. `lake build challenge` checks an edited statement on its own.
[check_source.py](audit/check_source.py), which verify.sh runs first, compares challenge.lean with
[the input hashes](audit/inputs.sha256) and reports any edit until that file is updated.
The [tests](audit/ComparatorTest.lean) expand the general proposition and prove that each zero limit
is impossible, independently of the other two.

## How the proof fits together

1. **Height.** [ConstantsBound](proof/ConstantsBound.lean) evaluates the
   [pinned effective abc theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Effective/Main.lean)
   at $\delta=1/11$: the cutoff is $3^T$. [HeightBound](proof/HeightBound.lean) then proves the
   six-contact height estimate with the explicit multiplier $m=4T$. Its primitive-triple construction
   adapts the [six-contact identity](proof/ZInQKernel/Contrib/OneProof/BhargavaBurungale/HeightFromABC.lean).
   The unbounded `ZInQ.Bridge.headline` instead uses [ClassicalABC](proof/ZInQBridge/ClassicalABC.lean)
   and [Height](proof/ZInQBridge/Height.lean), whose constant is only shown to exist. The bounded
   theorem does not depend on them.
2. **Sign.** For positive squarefree $\ell\equiv11\pmod{12}$, consider
   $E_\ell\colon y^2=x(x-\ell)(x+3\ell)$. The proof uses modularity of $E_{-1}$,
   the [twisted functional equation](proof/ZInQBridge/RootNumber/TwistFE.lean) and
   [agreement of Euler factors away from the bad primes](proof/ZInQBridge/RootNumber/Rigidity.lean).
   With the Fricke convention $f\mid W_N=-wf$ and $N=2^a3^b$, the sign is
   $-w(2/\ell)^a$ in Jacobi notation. The [rank-one curves at 959 and 1139](proof/ZInQBridge/RootNumber/Calibration.lean)
   have opposite Jacobi symbols and both have sign $-1$. [Sign](proof/ZInQBridge/RootNumber/Sign.lean)
   therefore gives sign $-1$ throughout the family.
3. **Poles.** [RootNumber](proof/ZInQBridge/RootNumber.lean#L72-L135) deduces vanishing at the centre
   $s=1$, identifies the L-function on $\operatorname{Re}(s)>3/2$ and applies
   `BSD.RADCOM.independent` at lower bound one to obtain a rational point of infinite order.
   For the curves whose explicit 2-Selmer system has eight elements, descent and the simultaneous
   construction give `PoleCompleteness`. The alternative Cassels–Tate square hypothesis is absent from the proof’s dependencies.
4. **Assembly.** [SizeAssembly](proof/SizeAssembly.lean) produces the single integer polynomial from
   the height estimate, `PoleCompleteness` and the slope representation `Mult.slopeRepresentationAP` of
   [MainQualitative](proof/ZInQKernel/MainQualitative.lean), proved using Green–Tao and the good-prime
   density theorem. It follows the [qualitative construction](proof/ZInQKernel/Qualitative/) and tracks
   the witness count, total degree and coefficients through every step. [TemplateBound](proof/TemplateBound.lean)
   bounds the three polynomial templates. The unbounded headline is assembled by MainQualitative itself.

| Source | What it proves |
| --- | --- |
| [ConstantsBound](proof/ConstantsBound.lean) | At $\delta=1/11$ the effective abc cutoff is $3^T$. The product of the relevant primes is at most $2^{2^{4618}}$. |
| [HeightBound](proof/HeightBound.lean) | The six-contact height estimate holds with the explicit multiplier $m=4T$. |
| [TemplateBound](proof/TemplateBound.lean) | With $B=(48m)^{13}+1$, the three polynomial templates satisfy the required size estimates and $B^{2048}\le D$. |
| [SizeAssembly](proof/SizeAssembly.lean) | Substitution, sums of squares, projection and the six exceptional values preserve the bounds. The coefficient estimate follows from a bound on the sum of absolute coefficients. |

The variable count includes 15 point coordinates, up to 35,282 value-test witnesses,
one scalar witness, up to 292,890,196,199 closeness witnesses, and the distinguished input.

## What is in this directory

This is a separate **Lean 4.34.1** project. Run its commands from `qualitative/`.
The parent project keeps its own Lean 4.35.0 toolchain, targets and dependency versions.
The proof comes from fork PRs [583](https://github.com/Deicyde/diophantine-z-q/pull/583),
[584](https://github.com/Deicyde/diophantine-z-q/pull/584) and [585](https://github.com/Deicyde/diophantine-z-q/pull/585),
at the [checked source snapshot](https://github.com/Deicyde/diophantine-z-q/tree/abbf6066d340594257f5ceca0844a57f58a83610).

[prepare.py](prepare.py) assembles exactly 1,373 Lean modules under the ignored `src/` directory.
It checks each file against [the input hashes](audit/inputs.sha256) before copying it.

| Modules | Origin |
| ---: | --- |
| 132 | [proof/](proof/) contains 92 modules absent from the parent checkout, including the four bound modules, and 40 variants of parent modules. |
| 705 | Unchanged files in [ZInQKernel](../ZInQKernel/), [lean/ZInQ](../lean/ZInQ/) and [ThirdParty/GreenTao](../ThirdParty/GreenTao/). |
| 536 | The two Tau Ceti ports, checked in under [src/](../src/) at the repository root. They were imported from the [pinned fork](https://github.com/Deicyde/diophantine-z-q/tree/abbf6066d340594257f5ceca0844a57f58a83610/src), whose commit `prepare.py` records as `REV`. Nothing is fetched from the fork. |

The assembler refuses to overwrite differing generated files. To repeat from scratch, move any existing generated
`src/` directory aside first. [check_source.py](audit/check_source.py) checks the recorded inputs, the
three-parameter statement and the full import closure. A modified parent file fails its hash check.
The 705 parent files are also byte-identical in upstream `main` at
[`22f0e94f`](https://github.com/elliotglazer/diophantine-z-q/commit/22f0e94f039ccdc719d26a9144c550efac045209).

The comparator, [lakefile.toml](lakefile.toml), [setup.sh](setup.sh), [ComparatorTest.lean](audit/ComparatorTest.lean),
[Extract.lean](audit/Extract.lean) and [check_graph.py](audit/check_graph.py) are byte-identical to the fork’s files at
the snapshot, so their comments may name the fork’s layout. Run the last two through verify.sh, or set
`CLOSURE_DIR=.lake/recheck/closure` when running them by hand.

## Build and check on Linux

Use Git 2.35 or later, Python 3.9 or later, Bash, GNU coreutils and elan. Allow at least 100 GB of free space and
adjust parallelism to available memory: each con-leche run peaked at about 37 GiB. The pinned Mathlib revision is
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
NEGATIVE=1 ./verify.sh
```

[verify.sh](verify.sh) runs the tests, then [con-leche](https://github.com/leanprover/con-leche#--compare)
twice with `--verified --olean --constant=ZInQ.DegreeBound.headline_bounded`: once on the solution alone
and once with `--compare` against a request built from the challenge. It then extracts the dependency
graph, checks its axioms and compares all four [graph digests](audit/graph.sha256). With `NEGATIVE=1` it
also checks that a theorem of type `True` under the requested name is rejected. The logs and tables go
under `.lake/recheck/`. Use `PARALLEL=1` only if the machine can run two checkers and the extractor at once.
The graph has 500,640 reachable constants, including declarations from external libraries. Its digests
are those of the [published graph](https://github.com/Deicyde/diophantine-z-q/tree/abbf6066d340594257f5ceca0844a57f58a83610/scratch%20work/closure)
of the fork.

The optional `LEAN4EXPORT` variable adds an export-based solution-only check and a comparison of
theorem-only exports.

```sh
git clone https://github.com/leanprover/lean4export .lake/lean4export
git -C .lake/lean4export checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
(cd .lake/lean4export && ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export)
export LEAN4EXPORT="$PWD/.lake/lean4export/.lake/build/bin/lean4export"
./verify.sh
```

The export comparison has not been run for the bounded theorem; the [Linux rerun](audit/results.txt)
records the checks that were.

## What the comparisons establish

The [challenge](comparator/challenge.lean) imports three Mathlib modules and defines only
`ZInQ.BoundedHeadline`, the two reference functions, the three limits and `ZInQ.Bounds.target`.
It contains no axiom, theorem or placeholder. The solution and challenge compile as separate entry modules.
After the build, [verify.sh](verify.sh) creates a temporary file importing only `challenge`. It uses a single
`sorry` to ask the checker for a proof of the named theorem. The checker calls that request
“1 axioms justified” and explicitly records the theorem it matched. The script deletes the temporary file
on exit. The proof imports neither that file nor any test.

The solution-only check accepts the proof with no request present. The negative check supplies a theorem
with the same name and type `True` as the solution, and the checker rejects it. The extracted dependencies
include only Lean’s standard `propext`, `Classical.choice` and `Quot.sound` as axioms. There is no `sorryAx`
dependency, and the [graph check](audit/check_graph.py) also rejects the Cassels–Tate assumptions.

An all-imports check is known to stop at con-leche’s 32-bit exponent limit in the private theorem
`ZInQ.ExplicitCutoffBounds.d_def`. The [module table](https://github.com/Deicyde/diophantine-z-q/blob/abbf6066d340594257f5ceca0844a57f58a83610/scratch%20work/closure/modules.tsv)
records no reachable declarations from that module. The checks cover the named theorem and its
dependencies. No claim is made for every unrelated declaration in every imported file.

The kernel check is relative to the pinned OpenAI library. The theorem has no hypotheses because the proof
applies that library's Lean proofs of the abc theorem (in its effective form for the bounds), of
`BSD.RADCOM.independent`, which turns a zero of order at least one at $s=1$ into a rational point of
infinite order, of modularity and the functional equation for the curves used, and of the other results named in
[How the proof fits together](#how-the-proof-fits-together). Those proofs are recent and have not been refereed as
mathematics. The result in this directory has been checked by its contributors, as [results.txt](audit/results.txt)
records. It has not been reviewed upstream or by outside reviewers.

See [contributors](CONTRIBUTORS.md) and [third-party notices](THIRD_PARTY_NOTICES.md) for authorship, adaptations and licences.
