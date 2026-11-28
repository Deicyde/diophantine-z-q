import ZInQKernel.Contrib.OneProof.BuzzardFrameRepTorsor5.Defs

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj

/-!
# Multiplication by `n` on a false elliptic curve is finite and étale when `n` is a unit

`Y3Buzzard.milneProp207At3_proof : Y3Buzzard.MilneProp207 3` and
`Y3Buzzard.milneProp207At5_proof : Y3Buzzard.MilneProp207 5`, from the general
`Y3Buzzard.MilneDischarge.milneProp207_of_isUnit`. The route mirrors
`H101DirectFieldRoute.multiplication_etale`: over a ring in which `n` is a unit, `ι(n)` is the
`n`-th power of the identity, which is étale by `multiplication_etale`; over an arbitrary base,
the fibre detector `etale_of_smooth_structural_and_etale_fibers` reduces étaleness to the
residue fibres, which are the base changes `FEC.pullback` along `fromSpecResidueField`.
Finiteness follows from properness and étaleness (the argument of
`ZInQ.Contrib.CloudB3W16Torsion.multiplication_finite`).
-/

namespace Y3Buzzard.MilneDischarge

attribute [local instance] FEC.grp

open H101DirectGlobalDetection.CanonicalFibres

/-- Over `Spec R` with `n` a unit of `R`, `ι(n)` is étale: it is `(𝟙 A.F) ^ n`
(`iotaHom_natCast`), and `H101DirectFieldRoute.multiplication_etale` applies to the abelian
scheme `Grp.mk A.F` (proper, smooth, geometrically connected, from the fields of `A`). -/
theorem etale_iota_natCast_ring (R : Type) [CommRing R] (A : FEC (Spec (CommRingCat.of R)))
    (n : ℕ) (hn : IsUnit (n : R)) : AlgebraicGeometry.Etale (A.iota (n : O)) := by
  haveI := A.smooth
  haveI : Smooth A.F.hom := SmoothOfRelativeDimension.smooth 2 _
  haveI : PkgI2.IsAbelianScheme (Grp.mk A.F) :=
    ⟨A.proper, SmoothOfRelativeDimension.smooth 2 _, A.geomConn⟩
  have h := H101DirectFieldRoute.multiplication_etale R (Grp.mk A.F) n hn
  have e : A.iota (n : O) = ((𝟙 A.F) ^ n : A.F ⟶ A.F).left :=
    congrArg (fun f : A.F ⟶ A.F => f.left) (iotaHom_natCast A n)
  rw [e]
  exact h

-- Adapted from ZInQKernel/Contrib/MulEtale/FibreMaps.lean:142-148 at
-- fbe27312ab9a4788800e9ddc36a3277b05570e61, over a general base.
private theorem fibre_eqToHom_fiberι' {X Y : Scheme.{0}} {p q : X ⟶ Y}
    (h : p = q) (s : Y) :
    eqToHom (congrArg (fun f : X ⟶ Y => f.fiber s) h) ≫ q.fiberι s = p.fiberι s := by
  cases h
  simp

-- Adapted from ZInQKernel/Contrib/MulEtale/FibreMaps.lean:151-157 at
-- fbe27312ab9a4788800e9ddc36a3277b05570e61, over a general base.
private theorem fibre_eqToHom_toSpec' {X Y : Scheme.{0}} {p q : X ⟶ Y}
    (h : p = q) (s : Y) :
    eqToHom (congrArg (fun f : X ⟶ Y => f.fiber s) h) ≫
      q.fiberToSpecResidueField s = p.fiberToSpecResidueField s := by
  cases h
  simp

/-- The residue fibre of `ι(a)`, as the detector sees it, is `ι(a)` on the base change of `A`
to the residue field (`FEC.pullback` along `fromSpecResidueField`), after the equality
transport of `A.iota_over a`. -/
theorem fiberHom_iota_eq {S : Scheme.{0}} (A : FEC S) (a : O) (s : S) :
    fiberHom (A.iota a) A.F.hom s =
      (eqToIso (congrArg (fun p : A.F.left ⟶ S => p.fiber s) (A.iota_over a))).hom ≫
        (A.pullback (S.fromSpecResidueField s)).iota a := by
  -- Adapted from the calc of ZInQKernel/Contrib/MulEtale/Direct/FibreMultiplication.lean:28-54 at
  -- fbe27312ab9a4788800e9ddc36a3277b05570e61, with FEC.pullback_iota_fst and pullbackIota_over.
  let f₀ := A.iota a
  let e := eqToIso (congrArg (fun p : A.F.left ⟶ S => p.fiber s) (A.iota_over a))
  let f₁ := (A.pullback (S.fromSpecResidueField s)).iota a
  let i := A.F.hom.fiberι s
  let b := A.F.hom.fiberToSpecResidueField s
  have hfst : f₁ ≫ i = i ≫ f₀ := A.pullback_iota_fst (S.fromSpecResidueField s) a
  have hsnd : f₁ ≫ b = b := pullbackIota_over A (S.fromSpecResidueField s) a
  apply pullback.hom_ext
  · change fiberHom f₀ A.F.hom s ≫ i = (e.hom ≫ f₁) ≫ i
    calc
      fiberHom f₀ A.F.hom s ≫ i =
          (f₀ ≫ A.F.hom).fiberι s ≫ f₀ := fiberHom_fiberι f₀ A.F.hom s
      _ = (e.hom ≫ i) ≫ f₀ :=
        (congrArg (fun h => h ≫ f₀) (fibre_eqToHom_fiberι' (A.iota_over a) s)).symm
      _ = e.hom ≫ (i ≫ f₀) := Category.assoc e.hom i f₀
      _ = e.hom ≫ (f₁ ≫ i) := congrArg (fun h => e.hom ≫ h) hfst.symm
      _ = (e.hom ≫ f₁) ≫ i := (Category.assoc e.hom f₁ i).symm
  · change fiberHom f₀ A.F.hom s ≫ b = (e.hom ≫ f₁) ≫ b
    calc
      fiberHom f₀ A.F.hom s ≫ b = (f₀ ≫ A.F.hom).fiberToSpecResidueField s :=
        fiberHom_fiberToSpecResidueField f₀ A.F.hom s
      _ = e.hom ≫ b := (fibre_eqToHom_toSpec' (A.iota_over a) s).symm
      _ = e.hom ≫ (f₁ ≫ b) := congrArg (fun h => e.hom ≫ h) hsnd.symm
      _ = (e.hom ≫ f₁) ≫ b := (Category.assoc e.hom f₁ b).symm

/-- Over any base on whose residue fields `n` is a unit, `ι(n)` is étale (fibre detector). -/
theorem etale_iota_natCast {S : Scheme.{0}} (A : FEC S) (n : ℕ)
    (hn : ∀ x : S, IsUnit ((n : ℕ) : S.residueField x)) : AlgebraicGeometry.Etale (A.iota (n : O)) := by
  haveI := A.smooth
  haveI : Smooth A.F.hom := SmoothOfRelativeDimension.smooth 2 _
  haveI : Smooth (A.iota (n : O) ≫ A.F.hom) := by
    rw [A.iota_over]
    infer_instance
  refine H101DirectGlobalDetection.etale_of_smooth_structural_and_etale_fibers
    (A.iota (n : O)) A.F.hom (fun s => ?_)
  rw [fiberHom_iota_eq A (n : O) s]
  haveI : AlgebraicGeometry.Etale ((A.pullback (S.fromSpecResidueField s)).iota (n : O)) :=
    etale_iota_natCast_ring (S.residueField s) (A.pullback (S.fromSpecResidueField s)) n (hn s)
  have hiso : AlgebraicGeometry.Etale (eqToIso (congrArg (fun p : A.F.left ⟶ S => p.fiber s)
      (A.iota_over (n : O)))).hom := inferInstance
  exact @AlgebraicGeometry.Etale.etale_comp _ _ _ _ _ hiso this

/-- An étale `ι(a)` is finite: it is proper (`IsProper.of_comp` with `A.proper` and
`A.iota_over`) and locally quasi-finite. -/
theorem isFinite_iota_of_etale {S : Scheme.{0}} (A : FEC S) (a : O) [AlgebraicGeometry.Etale (A.iota a)] :
    IsFinite (A.iota a) := by
  -- Adapted from ZInQKernel/Contrib/CloudB3W16Torsion/NativeBridges.lean:70-84 at
  -- fbe27312ab9a4788800e9ddc36a3277b05570e61, with `A.iota a` for the multiplication map.
  haveI := A.proper
  haveI : IsProper (A.iota a ≫ A.F.hom) := by
    rw [A.iota_over]
    infer_instance
  haveI : IsProper (A.iota a) := IsProper.of_comp _ A.F.hom
  haveI : LocallyQuasiFinite (A.iota a) := by
    constructor
    intro U hU V hV e
    have h := (A.iota a).etale_appLE hU hV e
    algebraize [((A.iota a).appLE U V e).hom]
    haveI : Algebra.Etale Γ(A.F.left, U) Γ(A.F.left, V) := h
    change Algebra.QuasiFinite Γ(A.F.left, U) Γ(A.F.left, V)
    infer_instance
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- `MilneProp207 n` for every `n` that is a unit of `Z[1/30]`. -/
theorem milneProp207_of_isUnit (n : ℕ) (hn : IsUnit ((n : ℕ) : Y3RouteA.Z30)) :
    MilneProp207 n := by
  intro S A
  have hu : ∀ x : S.left, IsUnit ((n : ℕ) : S.left.residueField x) := fun x => by
    have h := hn.map (ringHomOfPoint S (S.left.fromSpecResidueField x))
    rwa [map_natCast] at h
  haveI : AlgebraicGeometry.Etale (A.iota (n : O)) := etale_iota_natCast A n hu
  exact ⟨isFinite_iota_of_etale A (n : O), inferInstance⟩

end Y3Buzzard.MilneDischarge

namespace Y3Buzzard

open Y3Buzzard.MilneDischarge

/-- Milne, Prop. 20.7 at `n = 3`, for false elliptic curves over `Z[1/30]`-schemes. -/
theorem milneProp207At3_proof : MilneProp207 3 :=
  milneProp207_of_isUnit 3 (by
    rw [Nat.cast_ofNat]
    exact isUnit_of_dvd_unit ⟨10, by norm_num⟩ isUnit_thirty)

/-- Milne, Prop. 20.7 at `n = 5`, for false elliptic curves over `Z[1/30]`-schemes. -/
theorem milneProp207At5_proof : MilneProp207 5 :=
  milneProp207_of_isUnit 5 (by
    rw [Nat.cast_ofNat]
    exact isUnit_of_dvd_unit ⟨6, by norm_num⟩ isUnit_thirty)

end Y3Buzzard
