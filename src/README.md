# The Lean proof

This folder holds the proof of the four statements in [comparator/](../comparator/). Each statement file
imports only Mathlib; [solution.lean](../comparator/solution.lean) proves the first three from the modules here,
and [Hilbert10/Solution.lean](../comparator/Hilbert10/Solution.lean) the fourth.

| Statement | Challenge | Solution |
| --- | --- | --- |
| One integer polynomial defines ℤ in ℚ, with explicit bounds on its variables, degree and coefficients | `ZInQ.Bounds.target` | `ZInQ.DegreeBound.headline_bounded` |
| Mazur's conjecture on the topology of rational points is false | `ZInQ.Mazur.target` | `ZInQ.Mazur.conjecture_false` |
| Hilbert's tenth problem over ℚ has a negative answer if it has one over ℤ | `ZInQ.Hilbert10.target` | `ZInQ.Hilbert10.rationals_of_integers` |
| Hilbert's tenth problem over ℚ has a negative answer | `ZInQ.Hilbert10.rationals_undecidable` in the [reference statement](../comparator/Hilbert10/Challenge.lean) | `ZInQ.Hilbert10.rationals_undecidable` |

Each depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The
[Linux run](../scripts/lean/results.txt) records the build and the checks.

## How the proof fits together

1. **Height.** [ConstantsBound](ConstantsBound.lean) evaluates the
   [pinned effective abc theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Effective/Main.lean)
   at $\delta=1/11$: the cutoff is $3^T$ with $T=2^{2^{3\cdot 2^{41\,600\,000}}}$. [HeightBound](HeightBound.lean)
   proves the six-contact height estimate with the explicit multiplier $m=4T$. Its primitive-triple construction
   adapts the [six-contact identity](ZInQKernel/Contrib/OneProof/BhargavaBurungale/HeightFromABC.lean).
2. **Sign.** For positive squarefree $\ell\equiv11\pmod{12}$, consider $E_\ell\colon y^2=x(x-\ell)(x+3\ell)$. The
   proof uses modularity of $E_{-1}$, the [twisted functional equation](ZInQBridge/RootNumber/TwistFE.lean) and
   [agreement of Euler factors away from the bad primes](ZInQBridge/RootNumber/Rigidity.lean). With the Fricke
   convention $f\mid W_N=-wf$ and $N=2^a3^b$, the sign is $-w(2/\ell)^a$ in Jacobi notation. The
   [rank-one curves at 959 and 1139](ZInQBridge/RootNumber/Calibration.lean) have opposite Jacobi symbols and
   both have sign $-1$, so [Sign](ZInQBridge/RootNumber/Sign.lean) gives sign $-1$ throughout the family.
3. **Poles.** [RootNumber](ZInQBridge/RootNumber.lean) deduces vanishing at the centre $s=1$, identifies the
   L-function on $\operatorname{Re}(s)>3/2$ and applies OpenAI's `BSD.RADCOM.independent` to obtain a rational
   point of infinite order. For the curves whose explicit 2-Selmer system has eight elements, descent and the
   simultaneous construction give `PoleCompleteness`. No Cassels–Tate hypothesis enters.
4. **Assembly.** [SizeAssembly](SizeAssembly.lean) produces the single integer polynomial from the height
   estimate, `PoleCompleteness` and the slope representation `Mult.slopeRepresentationAP` of
   [MainQualitative](ZInQKernel/MainQualitative.lean), proved using Green–Tao and the good-prime density theorem.
   It follows the [qualitative construction](ZInQKernel/Qualitative/) and tracks the number of witnesses, the
   total degree and the coefficients. [TemplateBound](TemplateBound.lean) bounds the three polynomial templates.
5. **Corollaries.** [Corollaries/Mazur](Corollaries/Mazur.lean) derives the failure of Mazur's conjecture from
   any Diophantine definition of ℤ in ℚ: the first coordinate is integer-valued and continuous on the closure of
   the rational zeros, constant on each connected component and onto ℤ. [Corollaries/Hilbert10Q](Corollaries/Hilbert10Q.lean)
   applies the computable reduction of [H10Reduction](ZInQKernel/Contrib/H10Reduction.lean) from integer to
   rational solvability.
6. **Hilbert's tenth problem.** [ZInQKernel/Contrib/Hilbert10](ZInQKernel/Contrib/Hilbert10/) is Cameron Freer's
   proof of the theorem of Davis, Putnam, Robinson and Matiyasevich, and of its consequence that no algorithm
   decides whether a polynomial has an integer zero, for polynomials given as lists of coefficients and exponent
   vectors. [Corollaries/Hilbert10Z](Corollaries/Hilbert10Z.lean) translates between those codes and the codes of
   [Hilbert10Q.lean](../comparator/Hilbert10Q.lean) by two primitive recursive maps that preserve solvability
   over ℤ, so the two decision problems are many-one equivalent, and `ZInQ.Hilbert10.integers_undecidable`
   follows. With step 5 this gives the negative answer over ℚ.

The variable count is 15 point coordinates, up to 35,282 value-test witnesses, one scalar witness, up to
292,890,196,199 closeness witnesses, and the input: at most 292,890,231,498 in all. The unbounded statement
`ZInQ.Headline` and its proof `ZInQ.Bridge.headline` are in [ZInQKernel/Target.lean](ZInQKernel/Target.lean) and
[ZInQBridge/RootNumber/Sign.lean](ZInQBridge/RootNumber/Sign.lean).

## Where the modules come from

The modules are those of the Deicyde fork's proof at
[abbf606](https://github.com/Deicyde/diophantine-z-q/tree/abbf6066d340594257f5ceca0844a57f58a83610/src)
(fork PRs [583](https://github.com/Deicyde/diophantine-z-q/pull/583), [584](https://github.com/Deicyde/diophantine-z-q/pull/584)
and [585](https://github.com/Deicyde/diophantine-z-q/pull/585)), byte for byte, plus the reduction
`ZInQKernel/Contrib/H10Reduction.lean` from this repository, the three `Corollaries` modules and the 55 modules
of `ZInQKernel/Contrib/Hilbert10`, ported from
[cameronfreer/hilbert10](https://github.com/cameronfreer/hilbert10/tree/53313aa90c6b75c43eb3b16b64ad32fce33042cf)
with imports redirected (see the [notice](licences/Hilbert10/NOTICE.md)). Of the fork's
1,373 modules, 705 were in this repository's former `ZInQKernel/`, `lean/ZInQ/` and `ThirdParty/GreenTao/`
unchanged, 40 are the fork's versions of files there, 92 are new, and 536 are the two Tau Ceti ports. Of the 40,
35 differ only in module syntax or in a few lines. The other five change the proof:
`ZInQKernel/Main.lean`, `ZInQKernel/MainGreenTao.lean` and
[Hypotheses/Pole](ZInQKernel/Hypotheses/Pole.lean) drop the Route K and certified-rank hypotheses,
[Multiplication/Certificate/Parity](ZInQKernel/Multiplication/Certificate/Parity.lean) proves its parity lemma for
the curves $y^2=x(x-\ell)(x+3\ell)$, and [Target](ZInQKernel/Target.lean) adds `ZInQ.Headline`.

A later prune removed 593 modules that `solution` does not import: all 536 Tau Ceti modules (the 530 under
`ZInQKernel/Contrib/TauCeti/` and the six under `ZInQBridge/TauCetiMW/`), 26 Green–Tao modules and 31 of the
fork's modules of the earlier Cassels–Tate route. It moved `dimThreeCount` and `simultaneousConstruction`
unchanged into the new module [PoleS12/Construction](ZInQKernel/Contrib/OneProof/PoleS12/Construction.lean),
changed the imports of [RootNumber](ZInQBridge/RootNumber.lean) and
[RootNumber/Calibration](ZInQBridge/RootNumber/Calibration.lean), and made [Submission](Submission.lean) import
the 14 Green–Tao modules the build uses instead of `Submission/Helpers.lean`.

Further optional prunes removed first-party modules that were imported but whose declarations the proof does not
use. The first removed 15 modules of the Route K certified-rank route (`ZInQKernel/Hypotheses/CertifiedRank.lean`,
`ZInQKernel/RouteK/Assembly/Realize.lean` and the `RouteK/Slots` and `RouteK/System` modules), reached only through
the unused CR₃^Sel section of [RouteK/Selmer/Covering](ZInQKernel/RouteK/Selmer/Covering.lean), which it deleted.
The second removed 35 further unused first-party modules across five groups: `ZInQ/ExplicitCutoffBounds.lean`,
the `MainGreenTao`/`Main`/`NodeCheck.{Consts,Reduced}` chain (7 modules), the unused `Assembly/Top` and
`Multiplication/Top` assembly path (12 modules), the fixed-cutoff tower bounds under `Size/Constants` and
`Size/Majorants/Towers` (6 modules), and 9 unreferenced leaf modules.
The third inlined 23 first-party pure-import barrel modules under `ZInQKernel/` into their importers and
deleted the barrels. 767 modules remain in `src/` (666 deleted and 1 added relative to the 1,432 modules
of the fork before the prune).

Comments in the modules are kept as they were checked, so some name paths and records of the fork. The header
of `ZInQKernel/Target.lean` names `lean/Frozen/BoundedIntegerPolynomial.lean`, now
[docs/frozen-target/](../docs/frozen-target/README.md), and a decision record of the fork; in this repository
[scripts/check_target.py](../scripts/check_target.py) checks only `ZInQ.FrozenTarget` against the frozen file. The
header of `ZInQKernel/Contrib/H10Reduction.lean` names `ThirdParty/H10Reduction.LICENSE`, now
[licences/H10Reduction/LICENSE](licences/H10Reduction/LICENSE).

[scripts/lean/check_source.py](../scripts/lean/check_source.py) checks that every module here is in the import
closure of `Hilbert10.Solution`, which imports `solution`, and that the challenge files and the reference
statement import only Mathlib; with `--recorded` it compares every source with
[inputs.sha256](../scripts/lean/inputs.sha256).

## Licences and credits

[NOTICE](NOTICE) and [LICENSE](LICENSE) give the licence of the fork's original material. Vendored code keeps
its own terms: see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and [licences/](licences/).
[CONTRIBUTORS.md](CONTRIBUTORS.md) records the authors and sources of the proof.
