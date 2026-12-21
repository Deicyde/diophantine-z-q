# A bounded Diophantine definition of ℤ in ℚ

The [Lean solution](comparator/solution.lean) proves that **one integer polynomial**
$P(q,w_1,\ldots,w_n)$ has a rational witness tuple exactly when $q$ is an integer.
The polynomial is fixed before $q$ is chosen. The same polynomial meets all three bounds below.

Let $T = 2^{2^{3\cdot 2^{41\,600\,000}}}$ and $D = T^{65\,536}$.

| Quantity | Inclusive upper bound | Setting in [challenge.lean](comparator/challenge.lean) |
| --- | ---: | --- |
| Variables, including $q$ | 292,890,231,498 | `maxVariables` |
| Total degree | $D$ | `maxDegree` |
| Absolute value of every coefficient | $2^D$ | `maxAbsCoefficient` |

These are upper bounds. The proof establishes existence without writing out the coefficients.
The earlier [unbounded statement](src/ZInQKernel/Target.lean) and its [proof](src/ZInQBridge/RootNumber/Sign.lean)
remain available. The more restrictive manuscript target is a separate problem.

## Change a bound

The root [comparator](comparator/) contains exactly two Lean files.

* [challenge.lean](comparator/challenge.lean) imports only Mathlib. It defines
  `ZInQ.BoundedHeadline v d c`, the three current limits and `ZInQ.Bounds.target`.
  It contains no axioms, proof declarations or placeholders.
* [solution.lean](comparator/solution.lean) combines the estimates and proves
  `ZInQ.DegreeBound.headline_bounded : ZInQ.Bounds.target` without hypotheses.

Edit the three `max…` definitions at the end of the challenge to set a new target.
Each accepts any natural number expression. The degree and coefficient settings use
separate calls to the reference functions. Changing `maxDegree` leaves `maxAbsCoefficient`
unchanged. Keep large numbers symbolic.

Run `lake build challenge` to check the statement, then `lake build` to check the solution.
A lower target needs a proof of the improved estimate. The [tests](scratch%20work/ComparatorTest.lean)
expand the general proposition and prove that each zero limit is impossible, independently of the other two.

## How the proof obtains the numbers

All 1,373 local modules imported by the comparator are in [src/](src/).
Four new files extend the existing proof.

| Source | What it proves |
| --- | --- |
| [ConstantsBound](src/ConstantsBound.lean) | At $\delta=1/11$ the effective abc cutoff is $3^T$. The product of the relevant primes is at most $2^{2^{4618}}$. |
| [HeightBound](src/HeightBound.lean) | The six-contact height estimate holds with the explicit multiplier $m=4T$. |
| [TemplateBound](src/TemplateBound.lean) | With $B=(48m)^{13}+1$, the three polynomial templates satisfy the required size estimates and $B^{2048}\le D$. |
| [SizeAssembly](src/SizeAssembly.lean) | Substitution, sums of squares, projection and the six exceptional values preserve the bounds. The coefficient estimate follows from a bound on the sum of absolute coefficients. |

The variable count includes 15 point coordinates, up to 35,282 value-test witnesses,
one scalar witness, up to 292,890,196,199 closeness witnesses, and the distinguished input.
The proof uses the [root-number argument](src/ZInQBridge/RootNumber/Sign.lean) and the
[pinned effective abc theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Effective/Main.lean).

## Verification and graph

See the [verification record](scratch%20work/verification/README.md) for the Linux build, negative test with
an incorrect theorem type, the standalone proof check and the challenge comparison.
The [dependency graph](scratch%20work/closure/) follows the types and proof terms of the bounded theorem.
Its [module table](scratch%20work/closure/modules.tsv) distinguishes imported modules from those
that contribute reachable declarations. Only `propext`, `Classical.choice` and `Quot.sound` are used as axioms.

```sh
python3 -B 'scratch work/check_source.py' --recorded --original
python3 -B 'scratch work/check_graph.py'
python3 'scratch work/why.py' ZInQ.DegreeBound.uniform_of_abc
```

The optional `--recorded` flag compares the checkout with the checked input hashes.
Omit it while trying different bounds. The `--original` flag replays the 65 compatibility
adaptations on the original sources and checks all 1,369 inherited modules byte for byte.

## Rebuild on Linux

Start at the project root with elan, Python 3 and Git installed. Use a large machine
with at least 100 GB of free space for the build and dependency caches.
The project uses Lean 4.34.1, Mathlib `d13f23b7` and openai/math `25d68c07`.
Run `lake update` only inside the pinned dependency, where its lakefile applies compatibility patches.

```sh
./setup.sh
(cd openai-math/lean && lake update && lake exe cache get)
lake build
elan toolchain install leanprover/lean4:v4.37.0
export CON_LECHE="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 elan which con-leche)"
./verify.sh
```

[verify.sh](verify.sh) runs the tests and both con-leche checks and regenerates the graph
under `.lake/recheck/`. Use `PARALLEL=1` only if the machine can run two checkers
and the extractor at once. The optional `LEAN4EXPORT` variable adds a comparison of theorem-only exports.

## Contributors and history

This proof builds on Elliot Glazer's [upstream project](https://github.com/elliotglazer/diophantine-z-q),
the [manuscript](scratch%20work/original/diophantine_zq.pdf), the open-source formalization
and the external libraries listed in [third-party notices](THIRD_PARTY_NOTICES.md).
See the [full contributor list](scratch%20work/original/CONTRIBUTORS.md),
[individual proof and review credits](scratch%20work/original/docs/one-proof/credits.tsv)
and [research board](scratch%20work/original/docs/one-proof/OPEN.md#credits).

The [original repository](scratch%20work/original/) is preserved at the state of
[PR #583](https://github.com/Deicyde/diophantine-z-q/pull/583).
The [previous verification](scratch%20work/qualitative/) covers the unbounded headline from
[PR #584](https://github.com/Deicyde/diophantine-z-q/pull/584).
The active proof imports no code from `scratch work/`.
See [NOTICE](NOTICE), [LICENSE](LICENSE) and [third-party notices](THIRD_PARTY_NOTICES.md)
for licensing and attribution.
