# rc-same-place2 results log

Base: d8789401432c88d8f1329fc68441a0476f547e0a (Setup checks pass: branch, 3 ancestors, 10 paths, md5 d6d4a38f47e4cb4d7e23437ad6502df3)

## Build tree
Prebuilt .lake/build and lean/.lake/build copied (reflink) from the integration check tree at the same base SHA.

## Item 1 (doc fixes, R-I)
(H) report :9 "printed declaration"; build-Supersingular.txt regenerated (4 axiom lines + Build completed).
(I) Supersingular.lean:11, PointForm.lean:27 ssPoint K ell N. (J) AtkinLehner.lean:35 Cyclicity.lean:140-159.
(K) report :202-203 both sides named. (M) report :3-4 hRC GLUE row and PreLeaves.odd_staged named.
Seam half: AtkinLehner.lean:24-25 and report :206-207. GoodRowWire owners: SamePlace.lean:12, :28-29;
Assembly.lean:73; Row.lean:21-22, :57. Report :193-194. Line counts kept (git diff --numstat equal +/-).
Rebuilt OK: SamePlace.Supersingular, SamePlace.PointForm, SamePlace.AtkinLehner, GoodRowWire.SamePlace,
GoodRowWire.Row, GoodRowWire.Assembly.

## Item 2 (D1) — RC/SamePlace/ResidueAt.lean
stageNk (generic8 residueAt_natCast_ne_zero at place s i, htame), stage2k (residueAt_two_ne_zero, h₅),
stagePoint (SamePlace.point), stageFrob (frobTwistSS p), stageSigma (sigmaQSS p with stageNk, stage2k).
PerfectRing (ResidueAt v) p: an instance is found by instance search (inferInstance); which one was not recorded (PerfectRing is a Prop).
DecidableEq: open scoped Classical (as GoodRowWire.Row). Build OK; axioms propext, Classical.choice, Quot.sound.

## Item 3 (a) (D6 pieces 1-3) — RC/SamePlace/HeckeT.lean
cyclic_map_of_coprime (piece 2: g with #ker = q coprime to N maps cyclic C of order N to cyclic of order N),
finite_cyclicSubgroups (piece 1: via vendored card_torsionBy_eq_sq_of_isAlgClosed; injection D ↦ D ∩ E[n] into Set E[n]),
heckeSeam (SepSeam.choose q at D), heckeEnhanced, heckeEnhanced_isSupersingular (piece 3),
heckeTerm, heckeSum (Finset.univ of Fintype.ofFinite; multiplicities kept), heckeT (dite on q.Prime ∧ ¬ q ∣ N*ell, else 0),
heckeT_of_good, heckeT_of_not_good. Build OK; axioms propext, Classical.choice, Quot.sound. No fallback (R-H) needed.

## Item 3 (b) (D2) — RC/SamePlace/CoarseFibre.lean
atkinW (sigmaQSS on q prime ∧ 0 < N.factorization q, else id), coarseFibre K ell N hNk h2k
(Point ssPoint, ss univ, T heckeT, W atkinW, frobenius frobTwistSS), coarseFibre_Point/_ss/_frobenius (rfl),
coarseFibre_W, coarseFibre_T (unfolding on constrained ranges), stageX s hN hB i (at ResidueAt (place s i),
with stageNk, stage2k), stageX_Point, stageX_ss (rfl). DecidableEq: classical (open scoped Classical).
Build OK; axioms propext, Classical.choice, Quot.sound.

## Item 4 (D3) — RC/SamePlace/PointFrob.lean
frobTwist_eq_pairClassesMap (Quot.ind; rfl — works), point_frob (pointForm injective, pointForm_residueFrob,
pointForm_point, Y0LevelPoints injective, ModelGeneric7.Y0LevelPoints_comp at frobAlg p K, frobAlg_toRingHom).
resAlgebra local instance. No GLUE/ELLIOT. Build OK; axioms propext, Classical.choice, Quot.sound.

## Item 5 (D4) — RC/SamePlace/Assembly.lean
samePlaceData (general K; point := SamePlace.point, point_W := hW : ModelGeneric7.PointW (X := coarseFibre ..) point,
point_frob := point_frob (D3), frobenius_sq := frobenius_involutive rfl J O), stageSamePlace s hN hB i hW J O :
GoodRowWire.StageSamePlace s hN hB (stageX s hN hB i) i, stageSamePlace_point (rfl).
point_W stays the hypothesis hW. Build OK; axioms propext, Classical.choice, Quot.sound.

## Item 7 (D8) — RC/SamePlace/CMResidue.lean
rawSection_stagePoint (rawSection (stageRow..S).point x = Spec (Y0LevelPoints.symm x.val), for S.point = stagePoint;
proof: change to (S.point x).left ≫ pullback.fst, spec_pointForm, pointForm_point), sourceResidue_iff (for all dat, w, r,
xInt, c), sourceResidue_iff_stageSamePlace (S := stageSamePlace, hS := rfl). resAlgebra local instance.
Pair-class form (needs over-R side condition): not attempted (optional). Build OK; axioms propext, Classical.choice, Quot.sound.

## Item 7, R-C cheap part — RC/SamePlace/AlgClosure.lean
isAlgClosure_residueAt v : IsAlgClosure (ZMod ell) (ResidueAt v), from RC53Assist
GlobalTrace.isAlgClosure_residueField_place at v.valuationRing.valuation.valuationSubring (Qbar = AlgebraicClosure ℚ).
Theorem, not a global instance. Build OK.

## Item 6 (D5) — RC/SamePlace/SeamUnique.lean (scoped stop at N34)
Proved in every characteristic (K alg closed): finite_ord_ne_zero, infinite_point (x-coordinates), algHom_ext_charFree
(char-free restatement of vendored algHom_ext_of_forall_restrictAlong_placeOfPoint_eq at the fixed gate),
isRational_place, transl (vendored Point.translateFF at ModelGeneric6.gate), transl_seam (kw_..._charFree; R=0 via
S13CIII.restrictAlong_algHomId), transl_add (group law), transl_zero, transl_eq_one_imp (faithful), translHom,
translHom_injective, translAction, translFaithful, transl_comp_sepSeam (seam/translation compatibility),
fieldRange_eq_fixedPoints_transl (Artin + degree), range_le_of_sepSeam, exists_algEquiv_of_sepSeam (S₂.ι ∘ σ = S₁.ι),
exists_algEquiv_sepSeam_points (restrict_σ (place (S₂.g P)) = place (S₁.g P)).
Build OK; axioms propext, Classical.choice, Quot.sound.
STOP (stop rule 1): N34 missing. Proposed Prop (N34, place form):
  ∀ {K} [Field K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (σ : W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField),
    (ModelGeneric6.pointPlace W 0).restrictAlong σ.toAlgHom _ = ModelGeneric6.pointPlace W 0 →
    ∃ (v : VariableChange K) (h : v • W = W), ∀ R, (ModelGeneric6.pointPlace W R).restrictAlong σ.toAlgHom _ =
      ModelGeneric6.pointPlace W (changePoints W W v h R)
  Print: Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009, III.3.1(b) with II.2.4 (UNVERIFIED); textbook route only.
  Missing inputs (corrected after review): a bridge from the gate's origin place to TauCeti.Place.infinity W, whose L(n·O) Tau Ceti computes for Affine.FunctionField in any characteristic (ZInQKernel/Contrib/TauCeti/AlgebraicGeometry/EllipticCurve/Affine/FunctionField/Genus.lean:155),
  and σ's action on the other places (the pole orders are in the vendored translation file); then
  CMHeight62Full.exists_variableChange_of_poleSpaces; then the function-field map of v vs σ (ext) and
  restrictAlong_vcFunHom for the point formula.
  With N34: D5 core S₁.g P = changePoints E' E' v h (S₂.g P) from exists_algEquiv_sepSeam_points + pointPlace_injective.
D5 (b) sigmaAt_eq_of_sepSeam: open (needs the core). Item 8 (representative independence): not attempted (needs D5 core).

## Item 10 — report docs/research/rc-same-place2.md written.

## Fixup rebuild (after the hand-off review)

The fixup changed only docstrings, comments and #print axioms lines in Lean; no statement or proof changed. HeckeT, CoarseFibre, SeamUnique and Assembly were rebuilt one at a time, and their build-log tails regenerated.
Lake's warning text for the rebuilt modules, whole:

SeamUnique:

```
warning: ZInQKernel/Contrib/OneProof/RC/SamePlace/SeamUnique.lean:84:0: automatically included section variable(s) unused in theorem `ZInQ.Manuscript.RC.SamePlace.infinite_point`:
  [DecidableEq K]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq K] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
warning: ZInQKernel/Contrib/OneProof/RC/SamePlace/SeamUnique.lean:113:0: automatically included section variable(s) unused in theorem `ZInQ.Manuscript.RC.SamePlace.exists_residue'`:
  [DecidableEq K]
  [IsAlgClosed K]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq K] [IsAlgClosed K] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
warning: ZInQKernel/Contrib/OneProof/RC/SamePlace/SeamUnique.lean:125:0: automatically included section variable(s) unused in theorem `ZInQ.Manuscript.RC.SamePlace.ord_sub_pos_of_pos'`:
  [DecidableEq K]
  [IsAlgClosed K]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq K] [IsAlgClosed K] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
warning: ZInQKernel/Contrib/OneProof/RC/SamePlace/SeamUnique.lean:167:17: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead

Hint: Replace the deprecated name:
  S̵e̵t̵.̵m̵e̵m̵_̵s̵e̵t̵O̵f̵_̵e̵q̵S̲e̲t̲.̲m̲e̲m̲_̲o̲f̲P̲r̲e̲d̲_̲e̲q̲
warning: ZInQKernel/Contrib/OneProof/RC/SamePlace/SeamUnique.lean:178:34: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead

Hint: Replace the deprecated name:
  S̵e̵t̵.̵m̵e̵m̵_̵s̵e̵t̵O̵f̵_̵e̵q̵S̲e̲t̲.̲m̲e̲m̲_̲o̲f̲P̲r̲e̲d̲_̲e̲q̲
warning: ZInQKernel/Contrib/OneProof/RC/SamePlace/SeamUnique.lean:228:0: automatically included section variable(s) unused in theorem `ZInQ.Manuscript.RC.SamePlace.algEquiv_isIntegral'`:
  [DecidableEq K]
  [IsAlgClosed K]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq K] [IsAlgClosed K] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
warning: ZInQKernel/Contrib/OneProof/RC/SamePlace/SeamUnique.lean:401:29: This simp argument is unused:
  IntermediateField.mem_toSubfield

Hint: Omit it from the simp argument list.
  [apply] simp [AlgHom.fieldRange]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
```
