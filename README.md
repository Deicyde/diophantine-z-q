# ℤ is Diophantine in ℚ

This repository holds a Lean proof that one polynomial with integer coefficients defines ℤ in ℚ, with
explicit bounds, together with its corollaries: Mazur's conjecture is false, and Hilbert's tenth problem over ℚ
has a negative answer. It also carries the manuscripts and research records of
[elliotglazer/diophantine-z-q](https://github.com/elliotglazer/diophantine-z-q), in the same layout.

## The theorems

The statements are in [comparator/](comparator/) and import only Mathlib. The first three are definitions, and
[solution.lean](comparator/solution.lean) proves all three from the modules in [src/](src/README.md), with no
hypotheses. The fourth is a [reference statement](comparator/Hilbert10/Challenge.lean): it repeats the
definitions it needs and ends with the theorem, whose proof it leaves open, and
[Hilbert10/Solution.lean](comparator/Hilbert10/Solution.lean) proves it without importing that file. Each
theorem depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Challenge | Theorem |
| --- | --- | --- |
| For every rational $q$, the equation $P(q,\mathbf w)=0$ has a rational solution $\mathbf w$ exactly when $q$ is an integer, for one integer polynomial $P$ with the bounds below | [`ZInQ.Bounds.target`](comparator/challenge.lean) | `ZInQ.DegreeBound.headline_bounded` |
| Mazur's conjecture on the topology of rational points is false | [`ZInQ.Mazur.target`](comparator/Mazur.lean) | `ZInQ.Mazur.conjecture_false` |
| If Hilbert's tenth problem over ℤ has a negative answer, so does Hilbert's tenth problem over ℚ | [`ZInQ.Hilbert10.target`](comparator/Hilbert10Q.lean) | `ZInQ.Hilbert10.rationals_of_integers` |
| Hilbert's tenth problem over ℚ has a negative answer: no algorithm decides whether a polynomial with integer coefficients has a rational zero | [`ZInQ.Hilbert10.rationals_undecidable`](comparator/Hilbert10/Challenge.lean) | `ZInQ.Hilbert10.rationals_undecidable` |

Let $T = 2^{2^{3\cdot 2^{41\,600\,000}}}$ and $D = T^{65\,536}$. The polynomial is fixed before $q$ is
chosen, and it meets all three bounds:

| Quantity | Inclusive upper bound | Setting in [challenge.lean](comparator/challenge.lean) |
| --- | ---: | --- |
| Variables, including $q$ | 292,890,231,498 | `maxVariables` |
| Total degree | $D$ | `maxDegree` |
| Absolute value of every coefficient | $2^D$ | `maxAbsCoefficient` |

These are upper bounds, far larger than those of the explicit quartics in the manuscripts. The proof
establishes existence without writing out the coefficients. The upstream project's
[frozen target](docs/frozen-target/BoundedIntegerPolynomial.lean) is a separate statement and remains unproved.

The third statement takes the negative answer over ℤ, the theorem of Davis, Putnam, Robinson and
Matiyasevich, as its hypothesis. The fourth has no hypothesis: it follows from the third and from that
theorem, proved in Lean in Cameron Freer's [cameronfreer/hilbert10](https://github.com/cameronfreer/hilbert10).
[src/ZInQKernel/Contrib/Hilbert10](src/ZInQKernel/Contrib/Hilbert10/) ports that proof to the Lean and Mathlib
used here, and [Corollaries/Hilbert10Z](src/Corollaries/Hilbert10Z.lean) proves that its encoding of
polynomials and the one of this repository are many-one equivalent.

## Check the proof

These checks need only Python 3 and run in CI on every pull request. They compare the sources and scripts
with their recorded digests, check the statements and the solution's import closure, and test those checks
on altered copies:

```sh
python3 -B scripts/lean/check_source.py --recorded
python3 -B scripts/check_target.py
python3 -B scripts/lean/test_checks.py
```

A full build needs a Linux machine with about 100 GB of free disk. From the repository root, with elan,
Git and Python 3 installed:

```sh
scripts/lean/setup.sh
(cd openai-math/lean && lake update && lake exe cache get)
LEAN_NUM_THREADS=48 lake build
elan toolchain install leanprover/lean4:v4.37.0
export CON_LECHE="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 elan which con-leche)"
NEGATIVE=1 scripts/lean/verify.sh
```

The project uses Lean 4.34.1, Mathlib `d13f23b7` and [openai/math](https://github.com/openai/math)
`25d68c07`. `verify.sh` runs the tests, then checks each theorem with
[con-leche](https://github.com/leanprover/con-leche) in verified mode, on the solution alone and against
the challenges and the reference statement. It also checks that a theorem of type `True` under each of the
first three names is rejected, and that three wrong solutions of the reference statement are: one with the
proof left open, one with a weaker statement and one with altered definitions. It compares the
dependency graph of the bounded theorem with the recorded one. [results.txt](scripts/lean/results.txt)
records the last run, and [scripts/lean/README.md](scripts/lean/README.md) describes each step.

To try a different bound, edit the three `max…` definitions at the end of
[challenge.lean](comparator/challenge.lean), run `lake build challenge` to check the statement, then
`lake build` to check the solution. A lower bound needs a proof of the improved estimate.

## How the proof obtains the numbers

Four modules turn the qualitative proof into explicit bounds.

| Source | What it proves |
| --- | --- |
| [ConstantsBound](src/ConstantsBound.lean) | At $\delta=1/11$ the effective abc cutoff is $3^T$. The product of the relevant primes is at most $2^{2^{4618}}$. |
| [HeightBound](src/HeightBound.lean) | The six-contact height estimate holds with the explicit multiplier $m=4T$. |
| [TemplateBound](src/TemplateBound.lean) | With $B=(48m)^{13}+1$, the three polynomial templates satisfy the required size estimates and $B^{2048}\le D$. |
| [SizeAssembly](src/SizeAssembly.lean) | Substitution, sums of squares, projection and the six exceptional values preserve the bounds. The coefficient estimate follows from a bound on the sum of absolute coefficients. |

The variable count includes 15 point coordinates, up to 35,282 value-test witnesses, one scalar witness, up
to 292,890,196,199 closeness witnesses, and the distinguished input. The proof uses the
[root-number argument](src/ZInQBridge/RootNumber/Sign.lean) and the
[pinned effective abc theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Effective/Main.lean).
[src/README.md](src/README.md) describes the sources and where each part comes from.

## Manuscripts and research

| Folder | Contents |
| --- | --- |
| [manuscripts/](manuscripts/README.md) | The manuscripts, from the current explicit quartic back to the October 11 manuscript |
| [research/](research/) | Research records of each version, the polynomial constructions and earlier handoffs |
| [docs/](docs/research-guide.md) | Guides, policies and review records of the upstream project |
| [releases/](releases/) | Release records |
| [scripts/](scripts/) | The finite checks of the constructions, and [scripts/lean/](scripts/lean/README.md) for the Lean proof |

The [upstream README](https://github.com/elliotglazer/diophantine-z-q#readme) describes each manuscript
version and the scope of its checks. The Lean proof does not formalize the explicit quartics.
[research/RELOCATION.json](research/RELOCATION.json) gives the current path of every file that moved when the
upstream repository was reorganized.

## Contributors and licence

This proof builds on Elliot Glazer's project and the work credited in [CREDITS.md](CREDITS.md) and
[src/CONTRIBUTORS.md](src/CONTRIBUTORS.md). To cite the project, see [CITATION.bib](CITATION.bib). The fork's
earlier working files, including its `scratch work/` folder, remain in the history, at
[abbf6066](https://github.com/Deicyde/diophantine-z-q/tree/abbf6066d340594257f5ceca0844a57f58a83610).

[NOTICE](NOTICE) states which files the [Apache License 2.0](LICENSE) covers. Material from the upstream
repository, which states no licence, is not covered. See [third-party notices](THIRD_PARTY_NOTICES.md) for the
mathematical sources, the dependencies and every vendored tree.
