# The restricted converse (Theorem 5.3)

This chapter belongs to Elliot's route to the pole input. For a positive squarefree $\ell$ write
$E_\ell:y^2=x(x-\ell)(x+3\ell)$. The manuscript's Theorem 5.3, the restricted converse, states: for every
positive squarefree $\ell\equiv11\pmod{12}$,
$$\operatorname{corank}_{\mathbb Z_2}\mathrm{Sel}_{2^\infty}(E_\ell/\mathbb Q)=1\quad\Longrightarrow\quad\operatorname{ord}_{s=1}L(E_\ell,s)=1.$$
The curves have $c_4=208\ell^2$, $\Delta=2304\ell^6$ and $j=35152/9$; the $j$-invariant is not an integer, so
they have no complex multiplication.

- [Theorem 5.3: the restricted converse](restricted-converse.md)

## Current status

**2026-12-11.** The Lean headline on `main`, `ZInQ.OneProof.frozenTarget`, still assumes
Theorem 5.3 as `hRC`, one of its five pole-completeness hypotheses. Twenty other hypotheses
give the six-contact height estimate. [Open hypotheses at this revision](https://github.com/Deicyde/diophantine-z-q/blob/04fd2ed0d71b74e6925f2e33bf37c87365f0506b/docs/one-proof/OPEN.md)

### Manuscript arguments still open

This chapter documents the conditional reduction in `RC/Wiring`. The later S8PA
headline in `Ms78Final` still has a fidelity gap in determinant clearing. It chooses a
coordinate at each address and asks `clrIn` for one family element with exactly those
specializations. The manuscript constructs the corrected family coordinate first.
The milestone is a proof of Sections 7–9 and Appendices E–G at the manuscript's actual
curves and families, with only named literature results as premises.
[S8PA fidelity record](https://github.com/Deicyde/diophantine-z-q/blob/04fd2ed0d71b74e6925f2e33bf37c87365f0506b/docs/research/hrc-one-level-ratings.md#fidelity-disclosure)

- **Sections 7–9.** Establish the intrinsic construction for (3.5), the conductor-one base-zero
  identity, and regularity on moving support. For determinant clearing, construct the
  start data at each height-one localization and derive the class and paired functional
  comparisons of (4.7) from the retained stage maps at every address, including the
  empty chain. Use these comparisons to identify the shared coordinate's specializations
  and prove the uniform budget required by `clrIn`.
  [Equation (4.7)](section-8/equation-4-7-unused-prime-comparison.md) · [Section 9](section-9/README.md)
- **Appendices E–G.** Construct the even scalar from the actual Kato classes, including
  divisibility and the central comparison. Supply the level-$N$ quaternionic rows and
  compare their coefficients with the actual stage maps across the family. Carry those
  sources through the normalization and final-family construction.
  [Appendix E](appendix-e/README.md) · [Appendix F](appendix-f/README.md) · [Appendix G](appendix-g/README.md)

### Published inputs

The S8PA record counts **37 literature inputs** under the project's one-level reading
standard. It rates **23 LEAF** as direct published statements or instances and **14 GLUE**
as still needing a source check or an argument connecting the source to the Lean
statement. The manuscript obligations above are outside this count.
[One-level ratings](https://github.com/Deicyde/diophantine-z-q/blob/04fd2ed0d71b74e6925f2e33bf37c87365f0506b/docs/research/hrc-one-level-ratings.md)

The literature branch uses the existing Hoffstein–Luo premise `hlPrint` to prove the
nonvanishing supplied by `hA`, and connects `dd` to Dokchitser–Dokchitser's Theorem 4.19.
Hoffstein–Luo still has a source-reading gap, and the parity proof at $p=2$ still needs
its reference to Monsky checked. Perrin–Riou supplies norm relations for part of `ccl`. The compatible
CM family and the comparison at the selected parametrization are open.
[Source audit and next steps for all 14 inputs](https://github.com/Deicyde/diophantine-z-q/blob/b71a2199b/docs/research/rc53-published-inputs-2026-12-10.md)

### Lean verification

Main has the calibration duality theorem and the inverse for the genuine stage maps.
The fold of the duality theorem into the per-address inputs, the comparison with the
relaxed complex and the division towers are on branches.
[Calibration #552](https://github.com/Deicyde/diophantine-z-q/pull/552) · [Stage inverse #553](https://github.com/Deicyde/diophantine-z-q/pull/553) · [Comparison #549](https://github.com/Deicyde/diophantine-z-q/pull/549) · [Division towers #550](https://github.com/Deicyde/diophantine-z-q/pull/550)

The December 10 candidate branches advance base zero, central regularity, (3.5), clearing
and cusp torsion. The combined Lean check logged errors and reached its time budget before
the axiom audit. The focused cusp check stopped on two group-law goals. A completed check
of the candidate reductions is still pending.
[Combined build](https://github.com/Deicyde/diophantine-z-q/actions/runs/48642960810) · [Focused cusp build](https://github.com/Deicyde/diophantine-z-q/actions/runs/48647848431)

## How the theorem is used

[Pole completeness from the restricted converse](../pole-completeness-from-5-3/README.md) applies
Theorem 5.3 to the two curves $E_n$ and $E_{n\theta}$ of the simultaneous 2-descent, after Lemma 5.4 has
turned their 2-Selmer dimension three into corank one. These are its only applications, which is why the
theorem is stated for this family only.

## The structure of the proof

The proof occupies Sections 7–9 and Appendices E–G of the manuscript, in its own dependency order:

1. **The opening reduction.** Selmer parity gives root number $-1$, so the analytic rank is odd and at least
   one. The rest of the proof shows that it is one.
2. **The even coefficient bound.** An Iwasawa scalar built from Kato's Euler system, with a weight $3/2$
   form from Waldspurger's theorem and a finite address argument on coefficient symbols, bounds the
   $2$-adic valuation of the central values above.
3. **The genus lower bound.** The explicit Gross–Zagier formula of Cai, Shu and Tian compares a genus point
   with a ring-class point. A uniform lower bound for an arithmetic coordinate, proved in Sections 8 and 9
   by a finite Heegner descent at $2$ and two ultrafilter limits, then bounds the genus index below.
4. **The odd normalization.** Weighted ternary theta forms on a definite quaternion algebra have
   coefficients that read genus points, and a visible coefficient gives a simple zero. If the odd symbol is a
   unit at the empty configuration, this already proves Theorem 5.3.
5. **The common family.** Otherwise a companion field $K=\mathbb Q(\sqrt k)$ with $L(E^{(k)},1)\ne0$ is fixed,
   $E/K$ has Selmer corank one, and the address networks produce a binary family of twists with controlled
   valuations.
6. **The determinant argument.** Over $K$, determinant clearing and a Boolean-degree count find an address
   whose corrected coordinate agrees with the base coordinate to high $2$-adic precision. If $L'(E/K,1)$
   vanished the base coordinate would be zero, contradicting the upper bound. So $L'(E/K,1)\ne0$, and with
   $L(E^{(k)},1)\ne0$ the curve $E$ has a simple zero.

The proof cites, among others, Kato's Euler system, Waldspurger's formula, Bump–Friedberg–Hoffstein,
Hoffstein–Luo, Nekovář's Selmer complexes, Kolyvagin's Theorem 1, the explicit Gross–Zagier formula of
Cai–Shu–Tian, Cornut–Jetchev and the parity theorem of Dokchitser–Dokchitser.

## The Lean

The Lean modules on main include these developments.
- `ZInQKernel/Contrib/CloudB3RC53/`, the top layer, with its dependency graph `DAG.md`. That file lists every
  node of Sections 7–9 and Appendices E–G with its TeX lines and inputs; its status column dates from when
  each row was written, and the module headers are authoritative. The section pages below link to
  the statements represented in Lean and identify manuscript steps still missing a declaration.
- `ZInQKernel/Contrib/OneProof/RC/`, which wires the steps together and collects what remains.
- `ZInQKernel/Contrib/OneProof/Ms78Final/`, which contains the later reductions tracked by
  the S8PA input record.
- `ZInQKernel/Contrib/RC53Assist/`, supporting developments for individual steps.

The proof pages below describe the cited results and remaining hypotheses of the `RC/Wiring` reduction.
The S8PA input count above follows
`ZInQ.Contrib.OneProof.Ms78Final.restrictedConverseGenuine_of_leavesMS78N6QEREFRUGS8PA`.

- [The cited results](printed-results.md)
- [The remaining hypotheses](remaining-hypotheses.md)
- [The opening reduction: root number $-1$](opening-reduction.md)
- [Theorem 5.3 from the cited results and the remaining hypotheses](reduction.md)

## The proof, section by section

One page per numbered statement of the manuscript that a Lean declaration states. Each page says what
it assumes, how the Lean statement differs from the manuscript's, and whether the reduction of
Theorem 5.3 takes the statement from that page's theorem or from a field of the remaining hypotheses.

- [Section 7: the restricted converse and its dependency order](section-7/README.md)
- [Section 8: actual classes, local conditions and central comparison](section-8/README.md)
- [Section 9: the two limits and determinant transfer](section-9/README.md)
- [Appendix E: the even coefficient source](appendix-e/README.md)
- [Appendix F: the odd theta forms and their operators](appendix-f/README.md)
- [Appendix G: nonvanishing, normalization and the final family](appendix-g/README.md)
