import ZInQKernel.Contrib.OneProof.RC.SamePlace.Assembly

/-! # The `sourceResidue` field at the same-place point (rc-same-place2, item 7, D8)

`PMWire.CMDiagram.sourceResidue` is the only field of the CM diagram that sees this lane's point
map (`G.point` is `S.point` for `G := GoodRowWire.stageRow s hN hB π hQ i S`,
`GoodRowWire.stageRow_point`). For every `S` whose point is SP1's `SamePlace.point` at the stage
(`stagePoint`; in particular `S := stageSamePlace …`, D4), this file restates that field at
the point form:

* `rawSection_stagePoint`: `G.rawSection (G.point x)` is `Spec` of the `LocalIntegers p`-algebra
  map `(Pinned.Y0LevelPoints h₅ htame h₂).symm x.val : Y0LevelAlgebra → K` (the structure
  `SamePlace.resAlgebra p K`), from `GoodRow.rawSection`, `spec_pointForm` and
  `pointForm_point`;
* `sourceResidue_iff`: for every datum `dat`, place `w`, CM reductions `r`, integral lifts
  `xInt` and index `c`, the `sourceResidue` equation at `c` holds iff
  `Spec (Y0LevelPoints.symm (r c).val) = cmResidue dat v w ≫ xInt c`.

The other `CMDiagram` fields, and `r`, `embedding`, `ref` and `hCM` of `PMWire.Reference`, stay
with the hCM lane. The content of the field is the Cornut–Jetchev reduction step (tex 9265–9272,
9288–9290, cited to a 2010 preprint; GLUE as printed); this file restates it at this lane's point
without using it. Provenance: the Spec-level iff is internal, on the spot (c). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages

namespace ZInQ.Manuscript.RC.SamePlace

open PMGeometry (ResidueAt ReducedEquation DatumPlace)
open PreparedParam (projectiveOverQ)
open PMQuotient (cmRing cmResidue)

attribute [local instance] resAlgebra

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  (hN : 0 < StageKummer.level ℓ)
  (hB : (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.B)
  [NeZero (StageKummer.level ℓ)] [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)

/-- **The raw section of the same-place point** is `Spec` of its point form, the preimage of the
pair class under `Pinned.Y0LevelPoints`. -/
theorem rawSection_stagePoint (i : ℕ)
    (S : GoodRowWire.StageSamePlace s hN hB (stageX s hN hB i) i)
    (hS : S.point = stagePoint s hN hB i) (x : (stageX s hN hB i).Point) :
    (GoodRowWire.stageRow s hN hB π hQ i S).rawSection
        ((GoodRowWire.stageRow s hN hB π hQ i S).point x) =
      Spec.map (CommRingCat.ofHom (((Pinned.Y0LevelPoints (ModelGeneric5.stagePrime_five_le s i)
        (ModelGeneric5.stagePrime_not_dvd_tame s hN hB i) (ModelGeneric5.two_le_level hN)).symm
          x.val : _ →ₐ[LocalIntegers (s.q.stage i).p] ResidueAt (StageKummer.place s i)) :
            _ →+* ResidueAt (StageKummer.place s i))) := by
  change (S.point x).left ≫ pullback.fst _ _ = _
  rw [hS]
  unfold stagePoint
  rw [← spec_pointForm, pointForm_point]

/-- **`sourceResidue` at the same-place point.** For every `S` whose point is SP1's point map,
the `sourceResidue` equation of `PMWire.CMDiagram` at `c` (for `G := stageRow … S`, any datum,
place, CM reductions `r` and integral lifts `xInt`) is the equation
`Spec (Y0LevelPoints.symm (r c).val) = cmResidue dat v w ≫ xInt c`. -/
theorem sourceResidue_iff (i : ℕ)
    (S : GoodRowWire.StageSamePlace s hN hB (stageX s hN hB i) i)
    (hS : S.point = stagePoint s hN hB i)
    {f : CuspForm (CongruenceSubgroup.Gamma0 (CST.newformLevel ((EcurveZ ℓ)⁄ℚ)) :
      Subgroup (GL (Fin 2) ℝ)) 2} {Lat : PeriodPair} {κ : ℂ} {D d₁ : ℤ}
    (dat : HeegnerDatum ((EcurveZ ℓ)⁄ℚ) f Lat κ (D * d₁) 1 d₁)
    (w : DatumPlace dat (StageKummer.place s i)) {Cl : Type}
    (r : Cl → (stageX s hN hB i).Point)
    (xInt : Cl → (Spec (.of (cmRing dat (StageKummer.place s i) w)) ⟶
      (GoodRowWire.stageRow s hN hB π hQ i S).M.left)) (c : Cl) :
    (GoodRowWire.stageRow s hN hB π hQ i S).rawSection
        ((GoodRowWire.stageRow s hN hB π hQ i S).point (r c)) =
          cmResidue dat (StageKummer.place s i) w ≫ xInt c ↔
      Spec.map (CommRingCat.ofHom (((Pinned.Y0LevelPoints (ModelGeneric5.stagePrime_five_le s i)
        (ModelGeneric5.stagePrime_not_dvd_tame s hN hB i) (ModelGeneric5.two_le_level hN)).symm
          (r c).val : _ →ₐ[LocalIntegers (s.q.stage i).p] ResidueAt (StageKummer.place s i)) :
            _ →+* ResidueAt (StageKummer.place s i))) =
          cmResidue dat (StageKummer.place s i) w ≫ xInt c := by
  rw [rawSection_stagePoint s hN hB π hQ i S hS]

/-- `sourceResidue_iff` at the assembled same-place data of D4. -/
theorem sourceResidue_iff_stageSamePlace (i : ℕ) hW J O
    {f : CuspForm (CongruenceSubgroup.Gamma0 (CST.newformLevel ((EcurveZ ℓ)⁄ℚ)) :
      Subgroup (GL (Fin 2) ℝ)) 2} {Lat : PeriodPair} {κ : ℂ} {D d₁ : ℤ}
    (dat : HeegnerDatum ((EcurveZ ℓ)⁄ℚ) f Lat κ (D * d₁) 1 d₁)
    (w : DatumPlace dat (StageKummer.place s i)) {Cl : Type}
    (r : Cl → (stageX s hN hB i).Point)
    (xInt : Cl → (Spec (.of (cmRing dat (StageKummer.place s i) w)) ⟶
      (GoodRowWire.stageRow s hN hB π hQ i (stageSamePlace s hN hB i hW J O)).M.left))
    (c : Cl) :
    (GoodRowWire.stageRow s hN hB π hQ i (stageSamePlace s hN hB i hW J O)).rawSection
        ((GoodRowWire.stageRow s hN hB π hQ i (stageSamePlace s hN hB i hW J O)).point (r c)) =
          cmResidue dat (StageKummer.place s i) w ≫ xInt c ↔
      Spec.map (CommRingCat.ofHom (((Pinned.Y0LevelPoints (ModelGeneric5.stagePrime_five_le s i)
        (ModelGeneric5.stagePrime_not_dvd_tame s hN hB i) (ModelGeneric5.two_le_level hN)).symm
          (r c).val : _ →ₐ[LocalIntegers (s.q.stage i).p] ResidueAt (StageKummer.place s i)) :
            _ →+* ResidueAt (StageKummer.place s i))) =
          cmResidue dat (StageKummer.place s i) w ≫ xInt c :=
  sourceResidue_iff s hN hB π hQ i _ rfl dat w r xInt c

end ZInQ.Manuscript.RC.SamePlace

#print axioms ZInQ.Manuscript.RC.SamePlace.rawSection_stagePoint
#print axioms ZInQ.Manuscript.RC.SamePlace.sourceResidue_iff
#print axioms ZInQ.Manuscript.RC.SamePlace.sourceResidue_iff_stageSamePlace
