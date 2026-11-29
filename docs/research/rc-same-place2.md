# rc-same-place2 (SP2a): the concrete coarse fibre X, point_frob, the SamePlaceData assembly and the seam comparison

**None yet.** This run retires no frozen field, no GLUE row and no hypothesis of `GoodRowWire.oddStagedOfSamePlace`.
The hRC GLUE row (`docs/one-proof/OPEN.md`, section hRC) and its odd-side input `PreLeaves.odd_staged`
(`ZInQKernel/Contrib/OneProof/RC/Wiring/Leaves.lean:305`) are unchanged. What this run supplies for `sp` (the
hypothesis of `oddStagedOfSamePlace`, through the fields of `SamePlaceData`) is listed below.

No error verdict.

Main result, with a scoped stop. Items 1–5 and 7 are complete. The concrete family `X i := stageX s hN hB i` exists at every
stage: X.T is the moduli Hecke sum and X.W is σ_Q, both through chosen separable seams. `point_frob` is proved, and
`SamePlaceData` is assembled with `PointW` as a hypothesis. D8 and R-C's cheap part (`IsAlgClosure` at `ResidueAt v`)
are built. **D5 is a scoped stop (stop rule 1).** The translation group law, the seam/translation compatibility and
the Artin + degree step are proved in every characteristic. Together they show that two separable seams with the
same kernel differ by a `K`-automorphism σ of the target's function field, with σ's action on point places. N34 (an
automorphism fixing the origin place is a variable change) is missing from the tree, so the D5 core, its `sigmaAt`
corollary and item 8 stay open. Every module compiles with no `sorry` and no axiom declaration, and `#print axioms`
shows only `propext`, `Classical.choice` and `Quot.sound` for every printed declaration. Eight new modules are under
`ZInQKernel/Contrib/OneProof/RC/SamePlace/`: ResidueAt, HeckeT, CoarseFibre, PointFrob, Assembly, CMResidue,
AlgClosure and SeamUnique (D5). The INTERFACE block is unchanged (not pasted or edited) and composes with D4: the
`hW` binder of `samePlaceData` is `ModelGeneric7.PointW … (X := coarseFibre …) (SamePlace.point …)`, and that of `stageSamePlace` is the same Prop written at `(X := stageX s hN hB i) (stagePoint s hN hB i)` (`stageX` and `stagePoint` are defined as `coarseFibre …` and `SamePlace.point …` at the stage), which
elaborates. R-H's fallback was not needed.

Pieces supplied, by field:
* **X** (the concrete family, `X.ss = Set.univ`): `coarseFibre` and `stageX` (D2). X.T is `heckeT`, the sum over
  every cyclic subgroup of order q of the chosen representative `Quot.out`, through the chosen separable seams, with
  multiplicities kept and 0 off the good primes (D6 pieces 1–3). X.W is `atkinW`, σ_Q (`sigmaQSS`) through the chosen
  separable seam at `Quot.out` for q prime with `0 < N.factorization q`, and the identity elsewhere. X.frobenius is
  `frobTwistSS`. Still open: representative independence of X.W and of X.T, seam independence of X.T (rc-same-place3,
  piece 4) and seam independence of X.W (the D5 core, stopped at N34).
* **point**: SP1's `SamePlace.point` (`stagePoint` at the stage).
* **point_W**: still the hypothesis `PointW (X := X i)` (`hW`). The point_W assembly proves it from generic8's
  `atkinLevel_moduli_special`, generic7's `atkinLevelAlg` and `Wint` lemma, SP1's `pointForm`, φ lemma, `point` and
  `sigmaQ`, and this run's X and D5. D5's core is open (N34), so that assembly also waits on N34.
* **point_frob**: proved (`point_frob`, D3), with no GLUE or ELLIOT input.
* **frobenius_sq**: proved at X from J (GLUE: `J.classes.surjective`) and O (ELLIOT: `O.frobenius`) by SP1's route
  R4. It inherits the status of both inputs, J (GLUE) and O (ELLIOT): a discharge of O alone leaves it resting on J, and a future discharge of J or O must not assume it.
* O.hecke, O.atkin and O.frobenius are now real claims about the moduli X.T, X.W and X.frobenius. J is a real claim
  about the moduli X.ss.

## New definitions and theorems (file:line at the final commit; RC = ZInQKernel/Contrib/OneProof/RC)

D1, RC/SamePlace/ResidueAt.lean. The stage notation is as in the brief: `K := ResidueAt (StageKummer.place s i)`,
`p := (s.q.stage i).p`, `N := StageKummer.level ℓ`.
* `stageNk` (:54): `(N : K) ≠ 0`, which is `ModelGeneric8.residueAt_natCast_ne_zero (StageKummer.place s i) (stagePrime_not_dvd_tame s hN hB i)`.
* `stage2k` (:60): `(2 : K) ≠ 0`, from `ModelGeneric8.residueAt_two_ne_zero`.
* `stagePoint` (:70), `stageFrob` (:81), `stageSigma` (:88): `SamePlace.point`, `frobTwistSS p` and `sigmaQSS p … (stageNk …) (stage2k …)` at `K`.
* Instances: an instance of `PerfectRing K p` is found by instance search (an `example` in the file checks that one exists; which one is not recorded, and `PerfectRing` is a `Prop`; by Mathlib's priorities `PerfectField.toPerfectRing` is the likely one), and `DecidableEq K` comes from `open scoped Classical`.

D6 pieces 1–3, RC/SamePlace/HeckeT.lean:
* `cyclic_map_of_coprime` (:57): a map with `Nat.card g.ker = q`, `q.Coprime N`, sends a cyclic subgroup of order `N` to a cyclic subgroup of order `N` (piece 2).
* `finite_cyclicSubgroups` (:93): `Finite (CyclicSubgroups E(K) n)` for `(n : K) ≠ 0`, `(2 : K) ≠ 0`, from the vendored `WeierstrassCurve.card_torsionBy_eq_sq_of_isAlgClosed` (piece 1).
* `heckeSeam` (:129), `heckeEnhanced` (:138), `heckeEnhanced_isSupersingular` (:150, piece 3), `out_isSupersingular` (:170), `heckeTerm` (:179).
* `heckeSum` (:187): `∑ D : CyclicSubgroups (Quot.out x.1).equation.toAffine.Point q, of (heckeTerm … D)`, over `Fintype.ofFinite`.
* `heckeT K ell N h2k q x` (:216): `heckeSum …` if `q.Prime ∧ ¬ q ∣ N * ell`, else `0`. `heckeT_of_good` (:223) and `heckeT_of_not_good` (:231) are the unfolding lemmas. Helpers: `prime_dvd_cast_ne_zero` (:122), for `q` prime with `(q : K) ≠ 0`, every prime divisor of `q` is nonzero in `K` (the `hchar` input of `SepSeam.choose`); `cast_ne_zero_of_not_dvd` (:198), `(q : K) ≠ 0` for `q` prime with `¬ q ∣ N * ell` in characteristic `ell`; `not_dvd_left_of_not_dvd_mul` (:205), `¬ q ∣ N * ell → ¬ q ∣ N`.

D2, RC/SamePlace/CoarseFibre.lean:
* `atkinW` (:59): `if h : q.Prime ∧ 0 < N.factorization q then sigmaQSS ell h.1 h.2 hNk h2k x else x`.
* `coarseFibre K ell N hNk h2k` (:68): `Point := ssPoint K ell N`, `ss := Set.univ`, `T := heckeT K ell N h2k`,
  `W := atkinW …` and `frobenius := frobTwistSS ell`. Its docstrings name the consumers that read only the
  constrained indices (R-G).
* `coarseFibre_Point`, `coarseFibre_ss` and `coarseFibre_frobenius` (:75–83) hold by rfl.
* `coarseFibre_W` (:87) and `coarseFibre_T` (:93) unfold X.W and X.T on the constrained ranges.
* `stageX s hN hB i` (:111), with `stageX_Point` and `stageX_ss` (:115, :119) by rfl.

D3, RC/SamePlace/PointFrob.lean:
* `frobTwist_eq_pairClassesMap` (:46): `frobTwist p = ModelGeneric7.pairClassesMap (frobenius K p) N`, by `Quot.ind` and `rfl`.
* `point_frob` (:62): `point h₅ htame h₂ K (frobTwistSS p x) = residueFrob p K ≫ point h₅ htame h₂ K x`, in any
  algebraically closed `K` of characteristic `p`. The `LocalIntegers p` structure is `SamePlace.resAlgebra`.

D4, RC/SamePlace/Assembly.lean:
* `samePlaceData` (:53): `GoodRowWire.SamePlaceData h₅ htame h₂ K (coarseFibre K p N hNk h2k)` from
  `hW : ModelGeneric7.PointW h₅ htame h₂ (X := coarseFibre …) (point h₅ htame h₂ K)`, J and O.
* `stageSamePlace s hN hB i hW J O` (:76): `GoodRowWire.StageSamePlace s hN hB (stageX s hN hB i) i`, the type of `sp i`.
* `stageSamePlace_point` (:91): its point is `stagePoint`, by rfl.

D8, RC/SamePlace/CMResidue.lean:
* `rawSection_stagePoint` (:53): for `S` with `S.point = stagePoint s hN hB i`,
  `(stageRow … S).rawSection ((stageRow … S).point x) = Spec.map (ofHom ((Y0LevelPoints …).symm x.val))`.
* `sourceResidue_iff` (:71): for all `dat`, `w`, `r`, `xInt` and `c`, the `CMDiagram.sourceResidue` equation at `c`
  holds iff `Spec.map (ofHom ((Y0LevelPoints …).symm (r c).val)) = cmResidue dat v w ≫ xInt c`.
* `sourceResidue_iff_stageSamePlace` (:92) is the same at `S := stageSamePlace …`. The pair-class form (optional)
  was not attempted.

R-C's cheap part, RC/SamePlace/AlgClosure.lean:
* `isAlgClosure_residueAt` (:24): `IsAlgClosure (ZMod ell) (ResidueAt v)` for every Frobenius place, from
  RC53Assist's `GlobalTrace.isAlgClosure_residueField_place`. It is a theorem, not a global instance.

D5 (scoped stop), RC/SamePlace/SeamUnique.lean. `K` is algebraically closed, in any characteristic.
* `finite_ord_ne_zero` (:67).
* `infinite_point` (:84): `W(K)` is infinite, by giving one point above every `x`-coordinate.
* `algHom_ext_charFree` (:146): two `K`-algebra maps `F' → K(W)` that agree on all restrictions of the point places
  `ModelGeneric6.pointPlace W P` are equal, if all places of `F'` are rational. Its helpers are `exists_residue'`
  (:113) and `ord_sub_pos_of_pos'` (:125), and `isRational_place` (:202) supplies rationality.
* `transl W R` (:222) is the vendored `Point.translateFF R` at `ModelGeneric6.gate W`. `transl_seam` (:232):
  restricting `pointPlace W Q` along `transl W R` gives `pointPlace W (Q + R)`. `pointPlace_injective` (:246). `algEquiv_isIntegral'` (:228): a `K`-algebra equivalence is integral (the `hσ` of N34).
* `transl_add` (:250), the translation group law; `transl_zero` (:264); `transl_eq_one_imp` (:275), faithfulness.
* `translHom` (:301), `translHom_injective` (:311), `translAction` (:319), `translFaithful` (:322) and `mem_fixedPoints_transl_iff` (:328).
* `transl_comp_sepSeam` (:343): `(transl E T).toAlgHom.comp S.ι = S.ι` for `S : SepSeam E H n` and `T ∈ H`, the
  seam/translation compatibility.
* `fieldRange_le_fixedPoints_transl` (:356) and `fieldRange_eq_fixedPoints_transl` (:369): Artin + degree.
* `range_le_of_sepSeam` (:396).
* `exists_algEquiv_of_sepSeam` (:410): for `S₁ S₂ : SepSeam E H n` with `n ≠ 0` and `Nat.card H = n`, there is σ with `S₂.ι.comp σ.toAlgHom = S₁.ι`.
* `exists_algEquiv_sepSeam_points` (:438): the same σ, and for every `P`, restricting `pointPlace E' (S₂.g P)` along
  σ gives `pointPlace E' (S₁.g P)`.

Item 1 (R-I) is done in one commit, with line counts kept. Rebuilt: SamePlace.Supersingular, PointForm and AtkinLehner;
GoodRowWire.SamePlace, Row and Assembly.

## Open targets (exact)

1. **D9, the hCM-class → ssPoint bridge** (R-C). Its builder is an SP2 follow-up after the hCM lane's surjectivity.
   The proposed statement is an equivalence `HCMV21.EnhancedClasses p K N ≃ SamePlace.ssPoint K p N` at
   `K = ResidueAt v` across universes (`SupersingularEnhanced` is in `Type 1`, `CoarseFibre.Point` in `Type`).
   It compares two independently defined class sets and defines neither J nor `X.Point` from
   the other; J stays GLUE. Ingredients:
   (1) Weierstrass curves against one-dimensional `PkgI3.AbVar K` in characteristic p, with points, level subgroups,
   and isomorphisms against variable changes. The tree builds none of this in characteristic p; a candidate route is
   `ModelTarget.cubicGrp` (RC/ModelTarget/GroupObj.lean:28-29) with a `J0Cusps.projectiveAbVar`-style packaging
   (RC/J0Cusps/ProjectiveAbelian.lean:28) over `ResidueAt v`.
   (2) `E[p](K) = 0` against the rank form (RC/HCMV21/EnhancedObjects.lean:24), through the GLUE
   `SupersingularTorsionRankFour` (RC/HCMV21/DeuringRankFour.lean:48); RC/HCMV21 has no converse.
   (3) `[IsAlgClosure (ZMod p) K]` at `ResidueAt v`: **built** here, as `isAlgClosure_residueAt` (RC/SamePlace/AlgClosure.lean:24).
   (4) `levelDeuringClass` (RC/HCMV21/LevelDeuringMap.lean:241) needs `hInv`, `E₀`, `P₀`, `j` and `hmax`, and its
   surjectivity is open (docs/research/rc-hcm-v21g.md:186).
2. **N34 (stops D5)**. Proposed Prop over genuine definitions: for every field `K` with `[DecidableEq K] [IsAlgClosed K]`,
   every `W : WeierstrassCurve K` with `[W.IsElliptic]`, and every `σ : W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField`,
   if `(ModelGeneric6.pointPlace W 0).restrictAlong σ.toAlgHom hσ = ModelGeneric6.pointPlace W 0`, then there are
   `v : VariableChange K` and `h : v • W = W` with
   `(ModelGeneric6.pointPlace W R).restrictAlong σ.toAlgHom hσ = ModelGeneric6.pointPlace W (changePoints W W v h R)`
   for every `R` (`hσ := SamePlace.algEquiv_isIntegral' σ`).
   Print: Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., 2009, Prop. III.3.1(b) with II.2.4 (UNVERIFIED); a textbook route,
   not a leaf. Missing inputs:
   (i) a bridge from the gate's origin place to Tau Ceti's place at infinity, whose pole spaces the tree computes.
   `WeierstrassCurve.Affine.mem_riemannRochSpace_natCast_zsmul_ofPoint_infinity_iff` (ZInQKernel/Contrib/TauCeti/AlgebraicGeometry/EllipticCurve/Affine/FunctionField/Genus.lean:155) gives `L(n·O)` at `TauCeti.Place.infinity W` for `Affine.FunctionField` in any characteristic, so `L(2O) = ⟨1, x⟩` and `L(3O) = ⟨1, x, y⟩`; in the gate's framework the vendored translation file has the pole orders (`ord_X_eq_neg_two_of_not_isFinitePlace`, `two_mul_ord_eq_of_not_isFinitePlace`, `natDegree_norm_smul_basis_max`).
   Missing, as new short proofs from tree results: that `ModelGeneric6.pointPlace W 0` and `TauCeti.Place.infinity W` have the same valuation ring (from the vendored `WeierstrassCurve.Affine.algebraMap_mk_C_X_notMem_toValuationSubring_placeOfPoint_zero` and Tau Ceti's `WeierstrassCurve.Affine.isEquiv_infinityPlace_of_one_lt`), and that σ, which fixes that place, keeps `σ x` and `σ y` regular at every other place.
   (ii) Then `ZInQ.Contrib.CMHeight62Full.exists_variableChange_of_poleSpaces` (a Mathlib-only algebraic step) applies
   to `(σ x, σ y)`.
   (iii) Then σ is `vcFunHom W v` followed by the cast along `v • W = W`, by an ext on the generators `x` and `y` (Tau Ceti's `WeierstrassCurve.Affine.FunctionField.ringHom_ext`, with `vcFunHom_X` and `vcFunHom_Y`; `algHom_ext_charFree` would be circular here, since its hypothesis is N34's point formula), and
   `ModelGeneric6.restrictAlong_vcFunHom` gives the point formula as `Point.addEquivVariableChange W v`, which a short conversion turns into `changePoints W W v h`.
   What follows once N34 exists: the D5 core `S₁.g P = changePoints E' E' v h (S₂.g P)` comes from
   `exists_algEquiv_sepSeam_points` (σ fixes the origin, since `S₂.g 0 = S₁.g 0 = 0`) and `pointPlace_injective`.
   The corollary `sigmaAt_eq_of_sepSeam` then follows through `pairClasses_eq_iff` and the class expression of
   `atkinImage`. So do item 8 (with generic8's `exists_seam_of_pairClasses_eq`) and rc-same-place3's piece 4 (the core
   at a kernel of order q).
3. **D5 (b)**, `sigmaAt_eq_of_sepSeam`, exactly as the brief proposes. Open; it needs the D5 core.
4. **Item 8**, representative independence of σ_Q: for `A A' : EnhancedCurve K N` with `Quot.mk _ A = Quot.mk _ A'`, `sigmaEnhanced hq he hQe hQ hNk h2k A = sigmaEnhanced hq he hQe hQ hNk h2k A'` (missing input: the D5 core; with it, generic8's `exists_seam_of_pairClasses_eq` gives this). Open: not attempted. It is never a leaf,
   and nothing in this run depends on it. No document calls X.W canonical.

## What rc-same-place3 inherits

* D6 piece 4, seam independence of each `g_D` (the D5 core at a kernel of order q). `exists_algEquiv_sepSeam_points`
  (RC/SamePlace/SeamUnique.lean:438) applies to `heckeSeam` (RC/SamePlace/HeckeT.lean:129) unchanged, with
  `Nat.card D = q`. Only N34 is missing.
* D6 piece 5, the q+1 count for D7's `Fin (q+1)`. Use `card_lines` (RC/Visibility/Lines.lean:173) and the vendored
  `AddCommGroup.nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq`, joined by a subgroups-to-lines bridge.
  The index set of `heckeSum` (RC/SamePlace/HeckeT.lean:187) is `CyclicSubgroups (Quot.out x.1).equation.toAffine.Point q`, finite
  by `finite_cyclicSubgroups` (:93).
* D7, R-B's HeckePacket constructor over `stageRows`. Use `coarseFibre_T` (RC/SamePlace/CoarseFibre.lean:93) for
  `divisor_eq` and `stageSamePlace` (RC/SamePlace/Assembly.lean:76) for the row.

## Known issues

* **Inherited**: the Milne locators at tex 1784–1788 do not state the normalized-newform and Hecke claims.
* **Inherited**: Jetchev–Kane (arXiv v1; journal version unread) does not print the Hecke, Atkin–Lehner or Frobenius
  compatibilities. The class correspondence is GLUE, and the three compatibilities are ELLIOT.
* **Inherited**: Ribet 1990 Prop. 3.6 is the citable converse. Prop. 3.3 and Rem. 3.5 defer their proofs and are
  never cited as sources.
* **Inherited**: the level-N correspondence is being built in the hCM lane.
* **Inherited**: Jetchev–Kane and Cornut–Jetchev are printed as preprints (tex 11187–11193), so both are GLUE as
  printed. Cornut–Jetchev 2010 §§4.9–4.10 (UNVERIFIED) needs a checked refereed locator. D8 restates the field
  without using the step.
* **Inherited**: Silverman III.4.11–4.12 (UNVERIFIED) is a textbook route only; the tex cites no Silverman III.4.x.
  Gross 1987 Prop. 2.7 and Shimura 1971 §7.3 are not cited by the tex.
* **Inherited**: "p-neighbor" (tex 8483) is undefined, and the multiplicity convention is not printed. X.T keeps
  multiplicities (`heckeSum` sums over every cyclic subgroup).
* **Inherited**: ZInQKernel/HDecomp/Objects.lean:393-395 is stale over ℚ, and docs/research/rc-hcm-v21g.md:178
  relies on it. In characteristic p the tree builds no abelian variety (D9, ingredient 1).
* **Inherited**: the uniformizer involution is not printed (RC/SamePlace/FrobeniusSquare.lean:70). frobenius_sq's
  route (J, O and that involution) departs from tex 8469–8473 (R-L).
* **Accepted duplicate**: `SamePlace.frobTwist` (RC/SamePlace/FrobeniusTwist.lean:127), with `pairTwist` (:87),
  against `ModelGeneric7.pairClassesMap` (RC/ModelGeneric7/PairMap.lean:129). `frobTwist_eq_pairClassesMap`
  (RC/SamePlace/PointFrob.lean:46) proves them equal; a later cleanup keeps one copy.
* **Instances, for the point_W assembly**: the `DecidableEq` of `ResidueAt v` in `stageX`, `stagePoint` and
  `stageSamePlace` is the classical one of `open scoped Classical`, the one `GoodRowWire.stageRow` sees.
  generic8's `atkinLevel_moduli_special_residueAt` fixes `Classical.decEq` (RC/ModelGeneric8/ResidueAt.lean:47). The
  two terms may differ syntactically; `DecidableEq` is a subsingleton, and the point_W assembly must reconcile them.
  The `LocalIntegers p` structure is `SamePlace.resAlgebra`.
* **Link theorems**: `algHom_ext_charFree` and `transl_seam` are at the fixed gate `ModelGeneric6.gate`, over `K : Type`. Their vendored originals, `WeierstrassCurve.Affine.algHom_ext_of_forall_restrictAlong_placeOfPoint_eq` and `WeierstrassCurve.Affine.exists_algEquiv_restrictAlong_placeOfPoint_eq_add`, take `CharZero`, `AbelTheorem` and any centred gate instance, over `K : Type u`.
  Each variant would imply its original at `K : Type`: every gate's `placeOfPoint` is its `pointEquivPlace` onto all places, and centred gates are unique (`WeierstrassCurve.Affine.GenusOnePlaceGate.ext_of_isCentred`, given `IsDedekindDomain`). Neither link is one line, so none is stated.
* **Copies (adapted proof text, provenance lines in the file)**:
  - `finite_ord_ne_zero` comes from P2M/Sol/S_WeierstrassCurve_Affine_algHom_ext_of_forall_restrictAlong_placeOfPoint_eq.lean:822-886.
  - `exists_residue'`, `ord_sub_pos_of_pos'` and `algHom_ext_charFree` come from the same file, :894-976.
  - `transl_add`, `transl_zero` and `transl_eq_one_imp` come from
    P2M/Sol/S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.lean:194-230.
  - `translHom` through `range_le_of_sepSeam` come from the same file, :232-341.
  - All under ZInQKernel/Contrib/CloudB2X0Transitive/Vendor/AnthropicFLT/, base d87894014; source project
    anthropics/fermats-last-theorem, Apache-2.0, with its notice.
  - In-repo copies (base d87894014): `heckeEnhanced_isSupersingular` (RC/SamePlace/HeckeT.lean:150) from `sigmaEnhanced_isSupersingular` (RC/SamePlace/AtkinLehner.lean:224-238), and the body of `out_isSupersingular` (HeckeT.lean:170) from `sigmaAt_isSupersingular` (AtkinLehner.lean:246-248).
* **Vendored internal names used** (re-vendoring may rename them; all in
  ZInQKernel/Contrib/CloudB2X0Transitive/Vendor/AnthropicFLT/P2M/Sol/):
  - `P2MW.S_WeierstrassCurve_Affine_exists_algEquiv_restrictAlong_placeOfPoint_eq_add.WeierstrassCurve.Affine.Point.translateFF`
    and `P2MW.S_WeierstrassCurve_Affine_exists_algEquiv_restrictAlong_placeOfPoint_eq_add.WeierstrassCurve.Affine.kw_restrictAlong_translateFF_some_placeOfPoint_charFree`.
  - `P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.restrictAlong_algHomId`,
    `.isRational_of_deg_eq_one`, `.exists_factor_of_range_le`, `.finrankAlong_eq_finrank_fieldRange`,
    `.finrank_toSubfield_eq` and `.restrictAlong_congr`.
  - `P2MW.S_WeierstrassCurve_Affine_algHom_ext_of_forall_restrictAlong_placeOfPoint_eq.AlgebraicCurve.Place.ord_sub_evalAt_pos`
    and `….WeierstrassCurve.KwNo3aHbadRiqsucrA1a.no3ahbad_riqsucr_a1a_ord_pos_of_restrictAlong_ord_pos`.
  - Public vendored theorems: `WeierstrassCurve.card_torsionBy_eq_sq_of_isAlgClosed` (HeckeT), `WeierstrassCurve.hasPrincipalDivisors_functionField_of_isElliptic` and `AlgebraicCurve.Place.restrictAlong_restrictAlong` (SeamUnique).
* **Print locators**: none is in the docs desk's checked table, so all are UNVERIFIED.

## Manuscript check

| Step | tex | Verdict |
| --- | --- | --- |
| D1: stage inputs at `ResidueAt v` (ℓ₀ ∤ N, the printed reason for good reduction; ℓ₀ ≡ −1 mod 4) | 8476–8478, 8437 | OK (follows printed tex; wiring) |
| D2: supersingular pairs, coarse moduli points; W and Frobenius on the supersingular set | 8464–8473, 8487–8490 | gap filled (asserted; the coarse-fibre structure and W's moduli formula are absent, built on the spot (c)) |
| D3: Frobenius compatibility of the point map (λ_M's Frobenius sign; parametrization over ℚ) | 8476–8479, 8489–8490, 9347–9353 | gap filled (the naturality of the moduli identification is absent; generic7's `Y0LevelPoints_comp`) |
| D4: the compatibilities, assembled | 8476–8492 | gap filled (assembly, on the spot (c)); `point_W` stays a hypothesis |
| D4: F_{ℓ₀²}-rationality route to frobenius_sq | 8469–8473 | unverified (not taken; R-L's departure: J, O and the uniformizer involution, which is not printed, RC/SamePlace/FrobeniusSquare.lean:70) |
| D5: W identity; adelic normaliser as geometric W; characteristic-0 formula | 8487–8489, 9331–9339, 2943–2946 | unverified (uniqueness of separable quotients is absent from the tex; Artin + degree proved on the spot (c); N34 open) |
| D6: Hecke correspondences extend; neighbour sum | 8479–8487, 9042, 9067–9071, 2515–2520 | gap filled (asserted; a moduli T_q, supersingularity of q-isogenous curves, a definition of p-neighbor and the multiplicity convention are absent, built on the spot (c)) |
| D8: projection of the adelic map is geometric reduction | 9265–9272, 9288–9290 | unverified (cited to a 2010 preprint, GLUE as printed; restated at this lane's point, not used) |
| D9: class correspondence and CM reduction | 8464–8468, 8473–8474, 9265–9272 | unverified (cited to two preprints; open target) |

## What remains

| Row | Tier | Reduces to |
| --- | --- | --- |
| N34 (the D5 core's last input) | medium (a bridge from the gate's places to Tau Ceti's `TauCeti.Place.infinity W`, whose pole spaces the tree computes, and σ's action on the other places; then a tree algebraic step, an ext on `x` and `y`, and the `changePoints` conversion) | Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., 2009, III.3.1(b) and II.2.4 (UNVERIFIED; textbook route); the algebraic step is `CMHeight62Full.exists_variableChange_of_poleSpaces` |
| D5 core and `sigmaAt_eq_of_sepSeam` (X.W comparison) | cheap extraction once N34 exists | route Artin + degree Q, ON THE SPOT (c), proved here up to N34 (RC/SamePlace/SeamUnique.lean:438); Silverman III.4.11–4.12 (UNVERIFIED) only as a textbook route, never a leaf |
| PointW and the final sp (the point_W assembly) | cheap extraction (once the D5 core lands) | generic8's `atkinLevel_moduli_special`, generic7's `atkinLevelAlg` and `Wint` lemma, SP1's `pointForm`, φ lemma, `point`, `sigmaQ`; this run's `stageSamePlace` and D5 |
| D6 pieces 4–5 and D7 (rc-same-place3) | piece 4 cheap extraction once N34 exists; piece 5 medium; D7 medium | piece 4 is `exists_algEquiv_sepSeam_points` + N34; piece 5 is `card_lines` + vendored torsion structure; D7 is the model lane's B, source, target |
| hCM-class -> ssPoint bridge (an SP2 follow-up after the hCM lane's surjectivity) | large missing theory | ingredient (1) needs abelian varieties in characteristic p (none in the tree); Deuring correspondence, Voight, *Quaternion Algebras*, 2021, Thm. 42.3.2 (UNVERIFIED) |
| representative independence of X.W (unassigned unless item 8 is rerun after N34) and X.T (unassigned) | cheap extraction once N34 exists | D5 core + generic8's `exists_seam_of_pairClasses_eq` (RC/ModelGeneric8/ChangeSeam.lean:325) |
| O (hCM lane, ELLIOT) | large missing theory | ELLIOT; Jetchev–Kane does not print the compatibilities |
| J (GLUE) | large missing theory | Jetchev–Kane, printed in the tex as an arXiv preprint (tex 11187–11193; journal version unread), and K. A. Ribet, *On modular representations of Gal(Q̄/Q) arising from modular forms*, Invent. Math. 100 (1990), Prop. 3.3, whose proof is deferred; Prop. 3.6 there is only the citable converse (UNVERIFIED); the hCM lane's Lean proof is in progress |
| a direct proof of frobenius_sq (tex 8469–8473; unassigned) | large missing theory | Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ENS 1969, Thm. 4.1 (UNVERIFIED) |
