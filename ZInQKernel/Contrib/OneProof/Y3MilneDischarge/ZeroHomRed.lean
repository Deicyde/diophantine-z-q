import ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.ActionMulCompat

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj

/-!
# Unit-preserving maps of false elliptic curves over reduced bases

`Y3Buzzard.MilneDischarge.ZeroPreservingIsHomLNRed` is the row `ZeroPreservingIsHomLN` (Milne,
Cor. 20.2(a), for false elliptic curves over locally noetherian bases) restricted to reduced
locally noetherian bases. It is proved here (`zeroPreservingIsHomLNRed_proof`): over a reduced
base the source `A ×_S A` of the two maps to compare is reduced, so the comparison may be made at
field points (`R1UnivRigid.hom_ext_pts`), where it is rigidity over a field
(`MulRigidity.isMonHom_of_geometricallyIntegral`) on the base change of `A` to the field.

This proves Milne's Cor. 20.2(a) only for false elliptic curves (abelian schemes of relative
dimension 2 with a ring homomorphism from `O`) over reduced locally noetherian bases; the row
itself, over non-reduced bases, is not proved. Both consumers of the row on the live route apply
it over reduced bases, and are rerouted through the reduced form: `thetaOf_isMonHom_red` and
`actionMulCompatLNR` here, `y3Packet_of_parts_z30_fsa_red` and
`serreRigidityFibreZ30_of_leaves_red` in the sibling modules.
-/

namespace Y3Buzzard.MilneDischarge

attribute [local instance] FEC.grp

/-- `ZeroPreservingIsHomLN` (the row) with `[AlgebraicGeometry.IsReduced S]` added: over a reduced
locally noetherian base, a morphism of false elliptic curves carrying the unit section to the
unit section is a homomorphism. A special case of the row (`zeroPreservingIsHomLNRed_of`). -/
def ZeroPreservingIsHomLNRed : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] [AlgebraicGeometry.IsReduced S] (A A' : FEC S)
    (f : A.F ⟶ A'.F),
    letI := A.grp
    letI := A'.grp
    (MonObj.one : 𝟙_ (Over S) ⟶ A.F) ≫ f = MonObj.one → IsMonHom f

/-- The reduced form is a special case of the row. -/
theorem zeroPreservingIsHomLNRed_of (h : ZeroPreservingIsHomLN) : ZeroPreservingIsHomLNRed :=
  fun S _ _ A A' f hf => h S A A' f hf

/-- A smooth morphism is geometrically reduced (fibres over fields are smooth over the field,
hence reduced by `R1UnivRigid.isReduced_of_smooth`). -/
theorem geometricallyReduced_of_smooth' {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f :=
  ⟨fun K _ y Z fst snd h => by
    haveI : Smooth snd := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
    exact LeafQM.AV.R1UnivRigid.isReduced_of_smooth snd⟩

/-- Over a reduced locally noetherian base, the total space of `A ×_S A` is reduced: it is
smooth over the base. -/
theorem isReduced_tensor_left {S : Scheme.{0}} [IsLocallyNoetherian S]
    [AlgebraicGeometry.IsReduced S] (A : FEC S) :
    AlgebraicGeometry.IsReduced (A.F ⊗ A.F).left := by
  haveI := A.smooth
  haveI : Smooth A.F.hom := SmoothOfRelativeDimension.smooth 2 _
  haveI : Smooth (A.F ⊗ A.F).hom := by
    change Smooth (pullback.fst A.F.hom A.F.hom ≫ A.F.hom)
    infer_instance
  haveI := geometricallyReduced_of_smooth' (A.F ⊗ A.F).hom
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (A.F ⊗ A.F).hom

/-- **Milne, Cor. 20.2(a), for false elliptic curves over reduced locally noetherian bases.** -/
theorem zeroPreservingIsHomLNRed_proof : ZeroPreservingIsHomLNRed := by
  intro S _ _ A A' f hf
  haveI := isReduced_tensor_left A
  haveI := A'.proper
  refine ⟨hf, ?_⟩
  apply Over.OverMorphism.ext
  refine LeafQM.AV.R1UnivRigid.hom_ext_pts A'.F.hom _ _
    ((Over.w ((MonObj.mul : A.F ⊗ A.F ⟶ A.F) ≫ f)).trans
      (Over.w ((f ⊗ₘ f) ≫ (MonObj.mul : A'.F ⊗ A'.F ⟶ A'.F))).symm) ?_
  intro K _ t
  let y : Spec (CommRingCat.of K) ⟶ S := t ≫ (A.F ⊗ A.F).hom
  let P := Over.pullback y
  let G : Over (Spec (CommRingCat.of K)) := P.obj A.F
  let B : Over (Spec (CommRingCat.of K)) := P.obj A'.F
  letI : GrpObj G := Functor.grpObjObj
  letI : GrpObj B := Functor.grpObjObj
  haveI : IsProper G.hom := pullback_proper A y
  haveI : SmoothOfRelativeDimension 2 G.hom := pullback_smooth A y
  haveI : Smooth G.hom := SmoothOfRelativeDimension.smooth 2 _
  haveI : GeometricallyIntegral G.hom :=
    SGRSplit.smoothGeomConnIntegral K _ G.hom inferInstance (pullback_geomConn A y)
  haveI : IsProper B.hom := pullback_proper A' y
  haveI : SmoothOfRelativeDimension 2 B.hom := pullback_smooth A' y
  haveI : Smooth B.hom := SmoothOfRelativeDimension.smooth 2 _
  have hη : η[G] ≫ P.map f = η[B] := by
    rw [Functor.obj.η_def, Functor.obj.η_def, Category.assoc, ← P.map_comp, hf]
  haveI := MulRigidity.isMonHom_of_geometricallyIntegral G B (P.map f) hη
  have hm := IsMonHom.mul_hom (P.map f)
  rw [Functor.obj.μ_def, Functor.obj.μ_def, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc]
    at hm
  simp only [← P.map_comp] at hm
  have hPm : P.map ((MonObj.mul : A.F ⊗ A.F ⟶ A.F) ≫ f) =
      P.map ((f ⊗ₘ f) ≫ (MonObj.mul : A'.F ⊗ A'.F ⟶ A'.F)) := (cancel_epi _).mp hm
  let σ : Spec (CommRingCat.of K) ⟶ pullback (A.F ⊗ A.F).hom y :=
    pullback.lift t (𝟙 _) (by simp [y])
  have hσ : σ ≫ pullback.fst (A.F ⊗ A.F).hom y = t := pullback.lift_fst _ _ _
  calc t ≫ ((MonObj.mul : A.F ⊗ A.F ⟶ A.F) ≫ f).left
      = σ ≫ (pullback.fst (A.F ⊗ A.F).hom y ≫ ((MonObj.mul : A.F ⊗ A.F ⟶ A.F) ≫ f).left) := by
        rw [← Category.assoc, hσ]
    _ = σ ≫ ((P.map ((MonObj.mul : A.F ⊗ A.F ⟶ A.F) ≫ f)).left ≫ pullback.fst A'.F.hom y) := by
        rw [map_left_fst]
    _ = σ ≫ ((P.map ((f ⊗ₘ f) ≫ (MonObj.mul : A'.F ⊗ A'.F ⟶ A'.F))).left ≫
          pullback.fst A'.F.hom y) := by
        rw [hPm]
    _ = t ≫ ((f ⊗ₘ f) ≫ (MonObj.mul : A'.F ⊗ A'.F ⟶ A'.F)).left := by
        rw [map_left_fst, ← Category.assoc, hσ]

section Theta

variable {S : Scheme.{0}} (A : FEC S) (g : S ⟶ S) (t : A.F.left ⟶ A.F.left)
  (ht : t ≫ A.F.hom = A.F.hom ≫ g)

-- Adapted from ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/ActionMulCompat.lean:269-272 at
-- fbe27312ab9a4788800e9ddc36a3277b05570e61, with [AlgebraicGeometry.IsReduced S] in place of hB4.
/-- `Y3Buzzard.thetaOf_isMonHom` over a reduced base, with `[AlgebraicGeometry.IsReduced S]` in
place of the row `hB4 : ZeroPreservingIsHomLN`, proved by `zeroPreservingIsHomLNRed_proof`. -/
theorem thetaOf_isMonHom_red [IsLocallyNoetherian S] [AlgebraicGeometry.IsReduced S]
    (h1 : g ≫ oneL A = oneL A ≫ t) :
    IsMonHom (thetaOf A g t ht) :=
  zeroPreservingIsHomLNRed_proof S A (A.pullback g) (thetaOf A g t ht) (thetaOf_one A g t ht h1)

end Theta

/-- `Y3Buzzard.ActionMulCompatLN` with `AlgebraicGeometry.IsReduced M.X.left →` added: the
diagonal action commutes with the group law over a reduced locally noetherian frame scheme. A
special case of `ActionMulCompatLN` (`actionMulCompatLNR_of`). -/
def ActionMulCompatLNR : Prop :=
  ∀ (M : Moduli35) (Q : QuotientData M), IsLocallyNoetherian M.X.left →
    AlgebraicGeometry.IsReduced M.X.left →
    ∀ d : Y3OrderMod.G 5, actAA M Q d ≫ mulL M.A = mulL M.A ≫ actionTot M d

/-- The reduced form is a special case of `ActionMulCompatLN`. -/
theorem actionMulCompatLNR_of (h : ActionMulCompatLN) : ActionMulCompatLNR :=
  fun M Q hLN _ d => h M Q hLN d

-- Adapted from ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/ActionMulCompat.lean:486-493 at
-- fbe27312ab9a4788800e9ddc36a3277b05570e61, with the hB4 argument dropped, ActionMulCompatLNR in
-- place of ActionMulCompatLN, and thetaOf_isMonHom_red in place of thetaOf_isMonHom.
/-- `ActionMulCompatLNR` holds (the body of `actionMulCompatLN_of_B4`, with
`thetaOf_isMonHom_red`). -/
theorem actionMulCompatLNR : ActionMulCompatLNR := by
  unfold ActionMulCompatLNR
  intro M Q hLN hR d
  haveI := hLN
  haveI := hR
  have h := mulL_comp_of_isMonHom M.A (actionMap M d).left (actionTot M d) (actionTot_w M d)
    (thetaOf_isMonHom_red M.A (actionMap M d).left (actionTot M d) (actionTot_w M d)
      (actionTot_oneL M d))
  exact (congrArg (fun k => k ≫ mulL M.A) (psiOf_eq_actAA M Q d)).symm.trans h.symm

/-- The level-(5,3) frame scheme is reduced: it is smooth (`smooth_X35`) over the reduced
locally noetherian `Spec Z[1/30]`. -/
theorem isReduced_X35 (hB1 : BuzzardThm21Cor23V15') (hB25 : BuzzardFrameRepTorsor 5)
    (hB23 : BuzzardFrameRepNS 3) (hT5 : TorsionRep 5) :
    AlgebraicGeometry.IsReduced (moduli35 (moduli5 hB1 hB25) hB23).X.left := by
  haveI := smooth_X35 hB1 hB25 hB23 hT5
  haveI : Smooth (moduli35 (moduli5 hB1 hB25) hB23).X.hom := SmoothOfRelativeDimension.smooth 1 _
  haveI := geometricallyReduced_of_smooth' (moduli35 (moduli5 hB1 hB25) hB23).X.hom
  haveI hZ30 : IsNoetherianRing Y3RouteA.Z30 := by
    first
      | exact inferInstance
      | exact IsLocalization.isNoetherianRing (Submonoid.powers (30 : ℤ)) Y3RouteA.Z30
          inferInstance
  haveI hZ : IsLocallyNoetherian Z30Base := by
    first
      | exact inferInstance
      | (unfold Z30Base; infer_instance)
  haveI hRZ : _root_.IsReduced Y3RouteA.Z30 := by
    first
      | exact inferInstance
      | exact isReduced_localizationPreserves (Submonoid.powers (30 : ℤ)) Y3RouteA.Z30
          inferInstance
  haveI hR : AlgebraicGeometry.IsReduced Z30Base := by
    first
      | exact inferInstance
      | (unfold Z30Base; infer_instance)
  first
    | exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
        (moduli35 (moduli5 hB1 hB25) hB23).X.hom
    | (haveI : IsLocallyNoetherian ((Functor.fromPUnit Z30Base).obj
          (moduli35 (moduli5 hB1 hB25) hB23).X.right) := hZ
       haveI : AlgebraicGeometry.IsReduced ((Functor.fromPUnit Z30Base).obj
          (moduli35 (moduli5 hB1 hB25) hB23).X.right) := hR
       exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
        (moduli35 (moduli5 hB1 hB25) hB23).X.hom)

end Y3Buzzard.MilneDischarge
