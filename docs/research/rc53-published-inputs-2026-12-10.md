# Theorem 5.3 published inputs, 2026-12-10

This follows the 14 GLUE inputs of the S8PA statement at `b54d00704`. A source match
still needs the dictionaries from the source's definitions to the consumed Lean
predicate. The existing ratings record the edition and the proof-reading standard.
[One-level ratings](hrc-one-level-ratings.md)

## Reductions on the branch

- `restrictedConverseGenuine_of_leavesMS78N6QEREFRUGS8PA_of_hoffsteinLuo` derives the
  exact `Nonvanishing.BFHNonvanishing` previously supplied by `hA`. The existing
  `hlPrint` gives a fundamental discriminant $D$, splitting at every prescribed
  prime and with nonzero central value. The bad primes lie in that prescribed
  set. The proved twist equation gives root number `Int.sign D * w`. Evaluating
  it at the center gives `Int.sign D * w = 1`, hence `0 < w * D`. This removes
  one independent published input from that statement. The earlier Waldspurger
  route remains callable. [Hoffstein–Luo, MRL 4 (1997), pp. 435–436, theorem and equation (1)](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/1997/0004/0003/MRL-1997-0004-0003-a012.pdf)
- `GenusLeaves77NBFR.ofAnnals419` fills `Lv.P.dd` from the analytic parity
  congruence at $p=2$. The existing modularity of the admissible twists supplies
  the newform for $E_\ell$. Its functional equation supplies the sign from
  the order of vanishing, so this route requires no separate comparison of the
  analytic sign with the product of local epsilon factors. Analytic parity
  remains a published input. The Annals proof delegates the $p=2$ case to
  Monsky. [Dokchitser–Dokchitser, Annals of Mathematics 172 (2010), Theorem 4.19, p. 593](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf)
- `WaldspurgerNonvanishingAt.of_scalarForms` derives the order condition on
  the scalar character at every consumed instance. If $m$ is the odd part of
  the order of the group of units modulo the original level, twist by
  `ν = ψ ^ ((m - 1) / 2)`. This replaces `ψ` by `ψ ^ m` before level
  extension, preserves the prime support and `η/ψ` on units, and multiplies
  the reference coefficient by the nonzero value `ν(D₀)`. The classical
  scalar form at the specified prime support is still an input.

## Source and remaining Lean work

1. **`hA`.** The prior statement uses `AutomorphicGL2.PiOfNewform` and
   `AutomorphicGL2.WaldspurgerThm5` together to produce
   `Nonvanishing.BFHNonvanishing` in `restrictedConverseGenuine_of_leavesMS78N6ERGS8PA`.
   `hA` occurs there only in that producer. The existing Hoffstein–Luo binder
   discharges the same predicate by the calculation above. The earlier audit
   sought the proof of the cited Forum Math. theorem and checked alternative
   sources for the automorphic formula. [Waldspurger, Compositio Math. 54 (1985), Théorème 5, p. 236](https://www.numdam.org/item/CM_1985__54_2_173_0/) · [Waldspurger, Forum Math. 3 (1991), Théorème 4, as located in the one-level ratings](hrc-one-level-ratings.md#glue-14)
2. **`hrow`.** `PrintsAnalytic.BFHSimpleZeroW2Plus` is BFH clause (i) for weight
   two and sign $+1$, with $D<0$. `ThetaE.simpleZero_Ecurve` already treats
   sign $-1$ by twisting to the sign $+1$ case and twisting back. The proof of
   BFH Proposition 2.1 requires a supplied proof of the omitted step using
   Eichler–Zagier, *The Theory of Jacobi Forms*, Theorem 5.3. Propositions 3.6 and
   3.14 also require the deferred arguments recorded by the earlier audit.
   [Bump–Friedberg–Hoffstein, Invent. Math. 102 (1990), theorem (i), pp. 543–544](https://wstein.org/papers/bib/bump-friedberg-hoffstein-nonvanishing.pdf)
3. **`hWN`.** `Ms7Mx.WaldNV.WaldspurgerNonvanishingAt` consists of the companion
   selection, address, and Appendix F source cases of `WNAt`. It needs a
   classical form of weight $3/2$ with nonzero coefficient, level supported
   on $S_0$, and scalar character of two-power order. Waldspurger's nonvanishing
   is the published component. The scalar $K_0$-type and its character-order
   bound are the manuscript's construction in Appendix E, lines 7837–7944.
   The ICM paper's Proposition 1, p. 527, gives irreducibility in the
   unary-theta-orthogonal cuspidal spectrum. Theorem 1(1)–(2), p. 529, gives
   nonzero theta lift iff the central value is nonzero and identifies its
   representation with a restricted tensor of local representations. Its
   §6.2 refers the classical Fourier-coefficient calculation to the 1981
   paper. The latter proof remains unavailable in the sources checked.
   The remaining Lean comparison needs the reference Whittaker evaluation
   in the cuspidal packet, the local scalar types on genuine smooth vectors
   and the spherical factors outside $S_0$, then the classical
   `IsInWaldspurgerEigenspace` form and its reference coefficient. The
   rectangular Weil actions of Appendix F and the integral-weight
   Whittaker comparison of lines 9841–9856 involve different representations.
   [Waldspurger, J. Math. Pures Appl. 60 (1981), §I.3, pp. 377–378 and Proposition 18, pp. 466–467, as located in the manuscript](../../diophantine_zq.tex) · [Waldspurger, ICM 1983, Proposition 1, Theorem 1 and §6.2](https://www.imj-prg.fr/wp-content/uploads/2020/prix/waldspurger1983.pdf)
4. **`hW`.** `PrintsAnalytic.WaldspurgerCor2` compares two coefficients of the
   same half-integral weight form at local unit squareclasses. Purkait's
   published restatement of Corollaire 2 assumes (H1), $M_\phi\mid N/2$,
   and membership in the good-Hecke eigenspace in the unary-theta orthogonal
   complement. To apply it, prove these hypotheses for a nonzero form in the
   Lean full eigenspace using Shimura's decomposition, Flicker's condition,
   and Hasse's bound to exclude unary-theta eigenvalues. The twist
   $\phi\otimes\chi_0^{-1}\chi_D$ must then be identified with the
   `IsLContinuation` of the signed elliptic-curve twist. [Waldspurger, J. Math. Pures Appl. 60 (1981), Corollaire 2, pp. 483–484, restated by Purkait, Corollary 5.2](https://arxiv.org/abs/1208.4329)
5. **`hlPrint`.** `PrintsAnalytic.HoffsteinLuoTheorem` states the bound of four
   prime factors in addition to central nonvanishing and prescribed splitting.
   Section 3 gives $r=4$ from the estimate (13) and uses (14) to obtain the
   corresponding estimate for the modified coefficients. The scattering-matrix
   computation and upper bound leading to (14) are suppressed on pp. 441–442.
   The same input still supplies the bounded-prime step of the theta setup.
   [Hoffstein–Luo, MRL 4 (1997), pp. 435–444](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/1997/0004/0003/MRL-1997-0004-0003-a012.pdf)
6. **`rows`.** `RCLeavesMS78N6RFGS8PA.rows` asks for `OddRowLeaves74NBNC` at
   the selected theta setup. Its geometric input includes the level-$N$
   supersingular/Eichler correspondence and the Hecke, Atkin–Lehner, and
   Frobenius comparisons at that level. Voight proves the level-one
   correspondence and asserts the Eichler version in Remark 42.3.10.
   The manuscript's selected-row witnesses and torsion multiplier still need
   to be produced at their fixed data. [Voight, *Quaternion Algebras*, Theorem 42.3.2, Corollary 42.3.7, Remark 42.3.10](https://jvoight.github.io/quat-book.pdf)
7. **`ccl`.** `Kq.ccl : CCLG D₀ kSel` gives `CCLDataIQ` under the companion
   guard, including `CCLThm2_15AppliedWithUnits`. Perrin–Riou §3.1,
   Proposition 1(i), gives both norm relations on $J_0(N)$ under the split
   Heegner hypothesis, with any positive old conductor $d$ prime to $N$.
   Section 3.3, Lemma 2(ii), gives the elliptic relation for the image under
   a ℚ-rational modular parametrization. For $q\nmid dN$ split in $K$ it is
   $\delta \operatorname{Tr}_{H_{dq}/H_d}(e_{dq}) =
   (a_q-\sigma_{\mathfrak q}-\sigma_{\overline{\mathfrak q}})e_d$.
   The inert equation uses $a_q$ alone. Here $\delta$ is
   $[\mathcal O_K^\times:\mathbf Z^\times]$ at $d=1$ and one otherwise.
   The Artin symbol of $(q)$ identifies the two split Frobenius factors as
   inverses. In `NormRelationsWithUnits` the manuscript's $c=d,m=1$
   specialization uses `cclUnitFactor K 1` at every conductor. At the
   consumed companion, `E2ChainInputsS.unitFactor_eq_one` proves
   `cclUnitFactor K 1 = 1`, so Perrin–Riou's $\delta$ is one in both
   conductor cases. The author version of Cai–Chen–Liu §2.3, Theorem 2.13,
   also gives both equations.
   [Perrin–Riou, Bull. Soc. Math. France 115 (1987), pp. 429–430 and 432](https://www.numdam.org/item/BSMF_1987__115__399_0.pdf) · [Cai–Chen–Liu journal record](https://doi.org/10.1090/tran/7053) · [Cai–Chen–Liu author version, p. 7](https://arxiv.org/pdf/1601.04415)

   Howard §2.3 uses this split formula at the fixed anticyclotomic prime
   $p$, with $p$ prime to the class number and old conductor a squarefree
   product of Kolyvagin primes. Howard §1.7 and Bertolini–Darmon
   Proposition 3.2 give the inert relation for their Kolyvagin primes.
   Darmon Proposition 1.12(1) displays the two inverse terms for a new
   split prime, with squarefree old conductor.
   [Howard, Compos. Math. 140 (2004), §§1.7 and 2.3, pp. 1456 and 1464–1465](https://doi.org/10.1112/S0010437X04000569) · [Bertolini–Darmon, J. Reine Angew. Math. 412 (1990), Proposition 3.2](https://www.math.mcgill.ca/darmon/pub/Articles/Research/04.Kolyvagin-descent/paper.pdf) · [Darmon, CRM Proc. Lecture Notes 4, Proposition 1.12](https://doi.org/10.1090/crmp/004/04)

   `FullAnchor` still needs a compatible family of proper ideal lattices at
   the fixed level orientation, its CM reciprocity identification with
   `ringClassField (conductorOrder K d)`, and the comparison of the
   ℚ-rational parametrization with `phiAn` on that family. The individual
   triples in `GenuineHeegnerAnchor` do not encode the relation between
   the lattices at $d$ and $dq$ used in the norm theorem.
   [Earlier CCL reduction](ccl-retire.md) · [Full anchor](../../ZInQKernel/Contrib/CloudB3E2Norm/H20DictFields.lean#L103)
8. **`kolyvagin`.** `Lv.P.kolyvagin : KolyvaginThm1Printed` asks for the
   Mordell–Weil rank and finiteness of the full Tate–Shafarevich group for
   analytic rank $r\leq 1$. The reviewed preprint states both ranks and
   assumes a weak Weil parametrization $X_0(N)\to E$ at the conductor.
   `kolyvaginThm1Printed_of_weilParam` separates the parametrization
   hypothesis using `HasWeakWeilParametrization`. Its analytic data
   need a producer at the consumed curves and a comparison with the
   algebraic map over ℚ in the source. Kolyvagin's 1989
   Izvestiya paper is a published candidate for the Heegner-point step.
   Coverage of all the consumed cases from that proof and its cited results
   remains to be verified. [Kolyvagin, MPI/90-69, Theorem 1, p. 4 and proof scheme, pp. 4–5](https://archive.mpim-bonn.mpg.de/id/eprint/325/1/preprint_1990_69.pdf) · [Kolyvagin, Math. USSR Izv. 32 (1989), pp. 523–541](https://doi.org/10.1070/IM1989v032n03ABEH000779) · [Earlier audit](audit-pole-hypotheses.md#6-kolyvagin)
9. **`dd`.** The previous field `DokchitserThm18` combines the printed
   parity with the functional-equation comparison. The new `PrintsNB.dd`
   consumes only `RootNumberNode` for admissible $E_\ell$ of Selmer corank
   one. Annals Theorem 4.19 explicitly compares the Selmer corank with the
   analytic order mod two. `GenusLeaves77NBFR.ofAnnals419` uses it and the
   existing newform for the fixed curve. The $p=2$ proof is cited to Monsky's
   *Generalizing the Birch–Stephens theorem. I. Modular curves*, whose proof
   was unavailable in the checked public copies. [Dokchitser–Dokchitser, Annals of Mathematics 172 (2010), §4.6, Theorem 4.19](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf) · [Monsky, Math. Z. 221 (1996), pp. 415–420](https://doi.org/10.1007/PL00004518)
10. **`cst`.** `Lv.P.cst : CSTThm11Split` also supplies the conductor factor
    in (3.4). The gate requires a single positive constant at the fixed
    parametrization for the varying split fields, conductors, and primitive
    ring class characters. The normalized height uses division by
    $[H_c:K]$. The source audit leaves the “similar to” step under a
    whole-work citation unresolved. The dictionaries still need to identify
    the local series, parametrization, character-weighted point, and
    normalization of the height at the Lean data. [Cai–Shu–Tian, Algebra Number Theory 8 (2014), Theorem 1.1, p. 2525](https://arxiv.org/abs/1408.1733)
11. **`ShimuraThm1AtCurve`.** `Lv.shimuraRational` consumes the geometric
    quotient for a rational normalized eigenform with the coefficients of
    $E_\ell$. `G3a.shimuraThm1AtCurve_of_thm1` already specializes the
    full statement. The quotient, modular point, differential and cofinite
    prime-factor comparison need to be supplied at the same parametrization.
    The earlier locator checks the quotient and dimension clauses and records
    a Fricke-stability hypothesis for the total Euler-factor clause. The
    current review could retrieve the locator and metadata, with the source
    PDF serving an access page. [Shimura, *On the factors of the jacobian variety of a modular function field*, JMSJ 25 (1973), Theorem 1, pp. 526–527](https://doi.org/10.2969/jmsj/02530523) · [Earlier locator](locators.md)
12. **`carayolEulerFactors`.** `Lv.carayolEulerFactors` consumes equality of
    the newform and rational quotient Euler factors at every prime.
    `Carayol1986RationalNewformEulerFactors_of_print_of_geometricReading`
    adapts the rational Shimura quotient reading, Carayol's §0.8 corollary,
    and the Tate curve Tate-module readout. `g0_fields_of_classical` also
    derives that readout and the additive-reduction comparison from
    Silverman, AEC C.14.1, and Grothendieck's semistability result in
    SGA 7 IX. The remaining source statements and the rational quotient
    realization still need verified proofs and connection to this field.
    [Carayol, Ann. Sci. ENS 19 (1986), §0.8 Corollaire, p. 411](https://www.numdam.org/item/ASENS_1986_4_19_3_409_0/) · [Existing Euler-factor source analysis](carayol-herbrand.md)
13. **`faltingsKor2`.** `Lv.faltingsKor2 : Faltings1983Kor2SchemeQAll` asks
    for a dominant based map of the two cubics with the given cofinite
    Frobenius agreement at every place above each prime. Together with Tate
    1974 Theorem 2 and `rigidityRow`, the existing
    `faltingsRigidity_of_kor2_row` proves the Euler-factor rigidity. The
    joint Sätze 3–4 proof of the printed input defers a step to Zarhin, for
    which the earlier audit found Tate 1966 Proposition 1. The corrected
    finiteness Sätze 1–2, polarization descent and preservation of
    semistability along the isogenies remain on this route.
    [Faltings, Invent. Math. 73 (1983), Korollar 2 iii⇒i, p. 361](https://doi.org/10.1007/BF01388432) · [Faltings erratum, Invent. Math. 75 (1984), p. 381](https://doi.org/10.1007/BF01388572)
14. **`ddtThm31ae`.** `hD : HRankTwist.Local.DDTThm31ae` supplies part (a)
    and the two cases of part (e) for $p\parallel N$. The restricted
    converse consumes the ramified-nebentypus case of (e). Appendix E
    consumes the other case. The unramified character existence passage is
    already derived in Lean under its printed inputs in PR #298. The
    local–global comparison at $p$ uses Carayol's Théorème (A), and the
    reading of the second case also needs the Brylinski lemma omitted in the
    appendix. The previous audit classifies the precisely cited print as a
    strict LEAF while retaining these proof-reading gaps in the one-level
    column. [Darmon–Diamond–Taylor, *Fermat's Last Theorem*, authors' 2007 revision, Theorem 3.1(a,e), pp. 85–86](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf) · [PR #298](https://github.com/Deicyde/diophantine-z-q/pull/298)

## Lean verification

The module targets are `Ms7Mx.BCNB.ParityAnnals`,
`Ms78Final.AnnalsParity`, `Ms7Mx.BCNB.HoffsteinLuoNonvanishing`,
`Ms7Mx.S8.Cone.Ms78Final_FitN6EREFRUGPA`, and
`Ms7Mx.WNAt.CharacterOrder` under
`ZInQKernel.Contrib.OneProof`. The focused proofs and the new headline
need a build and an axiom-closure check on the existing project checkpoint.
