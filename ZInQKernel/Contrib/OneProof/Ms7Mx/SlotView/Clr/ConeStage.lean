import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.SplitSES
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeFromHE

/-!
# (R5-A) The stage cone package `ConeHEquiv` from a switch factorisation

At one stage, over a self-injective ring `R` (`Rz s ≅ ZMod (2^s)`): for a chain map
`f : GHom Bx.toGCx By.toGCx` of block complexes (X side `C_K`'s model, Y side the stage central
model) that factors as `a ≫ E.i ≫ b` on `toCC` through a switch `E` with quasi-isomorphisms `a`,
`b`, and a retract of the switch quotient onto a disk `D` (D2's `twoSingCx`), the matrix package
`ConeHEquiv R Q Bx.d0 Bx.d1 Bx.d2 By.d0 By.d1 By.d2` of the central-fibre lane exists
(**`coneHEquiv_of_switch`**, PROVED), via CP4's `homotopyEquiv_cone_of_switch` and the
central-fibre lane's `ConeHEquiv.ofHomotopyEquiv`. Also: `mappingCone_isKInjective` (bounded
complexes of injectives have K-injective cones) and `blockComplex_isKInjective`.

No project input; provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open CategoryTheory CategoryTheory.Limits CochainComplex Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
  ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv ConeHEquiv.ofHomotopyEquiv)

section KInj

variable {C : Type*} [Category C] [Abelian C]

/-- The mapping cone of a map of bounded-below complexes of injectives is K-injective. PROVED. -/
theorem mappingCone_isKInjective {K L : CochainComplex C ℤ} (φ : K ⟶ L) (a : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE a] [∀ n, Injective (K.X n)] [∀ n, Injective (L.X n)] :
    (mappingCone φ).IsKInjective := by
  have hinj : ∀ n, Injective ((mappingCone φ).X n) := fun n =>
    Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) (by simp)).symm
      inferInstance
  have hge : (mappingCone φ).IsStrictlyGE (a - 1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    have h1 := K.isZero_of_isStrictlyGE a (i + 1) (by omega)
    have h2 := L.isZero_of_isStrictlyGE a i (by omega)
    refine IsZero.of_iso ?_ (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) (by simp))
    exact (IsZero.iff_id_eq_zero _).2 (biprod.hom_ext _ _ (h1.eq_of_tgt _ _) (h2.eq_of_tgt _ _))
  exact CochainComplex.isKInjective_of_injective (mappingCone φ) (a - 1)

end KInj

section Stage

variable {R : Type} [CommRing R] [Module.Injective R R]

/-- The terms of a block complex are injective over a self-injective ring. PROVED. -/
theorem blockComplex_injective (B : BlockComplex R) (n : ℤ) : Injective (B.toGCx.toCC.X n) := by
  have : Module.Injective R (B.idx n → R) := Module.Injective.pi R (fun _ => R)
  exact Module.injective_object_of_injective_module R (B.idx n → R)

omit [Module.Injective R R] in
/-- A block complex is strictly concentrated in degrees `≥ 0`. PROVED. -/
theorem blockComplex_isStrictlyGE (B : BlockComplex R) : B.toGCx.toCC.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = Int.negSucc k := ⟨(-i - 1).toNat, by omega⟩
  have hs : Subsingleton (B.idx (Int.negSucc k) → R) :=
    ⟨fun f g => funext fun x => (show Empty from x).elim⟩
  exact @ModuleCat.isZero_of_subsingleton R _ (B.toGCx.toCC.X (Int.negSucc k)) hs

/-- **The stage cone package from a switch factorisation.** At one stage, over a self-injective
`R`: if `f : Bx → By` (block complexes) factors as `a ≫ E.i ≫ b` on `toCC` through the switch `E`
with quasi-isomorphisms `a`, `b`, the switch quotient retracts onto `D`, `D` is K-injective, and
`D` is the disk `0 → Q --qd--> Q → 0` in degrees `1, 2` (coordinates `eD1`, `eD2`), then the
central-fibre lane's `ConeHEquiv R Q Bx.d0 Bx.d1 Bx.d2 By.d0 By.d1 By.d2` exists, with disk
differential `qd`. PROVED. -/
theorem coneHEquiv_of_switch {Bx By : BlockComplex R} (f : GHom Bx.toGCx By.toGCx)
    {CP CR : GCx R} (E : SplitInclusion CP CR) (a : Bx.toGCx.toCC ⟶ CP.toCC)
    (b : CR.toCC ⟶ By.toGCx.toCC) (hf : GHom.toCC f = a ≫ GHom.toCC E.i ≫ b)
    [QuasiIso a] [QuasiIso b] {D : GCx R} (Rt : GRetract E.quotientCx D) [D.toCC.IsKInjective]
    {Q : Type} [Fintype Q] [DecidableEq Q] (qd : Matrix Q Q R)
    (eD1 : D.toCC.X 1 ≃ₗ[R] (Q → R)) (eD2 : D.toCC.X 2 ≃ₗ[R] (Q → R))
    (hD0 : Subsingleton (D.toCC.X 0)) (hD3 : Subsingleton (D.toCC.X 3))
    (hqd : ∀ x, eD2 ((D.toCC.d 1 2).hom x) = qd *ᵥ eD1 x) :
    ∃ P : ConeHEquiv R Q Bx.d0 Bx.d1 Bx.d2 By.d0 By.d1 By.d2, P.qd = qd := by
  have : ∀ n, Injective (Bx.toGCx.toCC.X n) := blockComplex_injective Bx
  have : ∀ n, Injective (By.toGCx.toCC.X n) := blockComplex_injective By
  have := blockComplex_isStrictlyGE Bx
  have := blockComplex_isStrictlyGE By
  have : (mappingCone (GHom.toCC f)).IsKInjective := mappingCone_isKInjective (GHom.toCC f) 0
  obtain ⟨e⟩ := homotopyEquiv_cone_of_switch E f a b hf Rt
  exact ⟨ConeHEquiv.ofHomotopyEquiv f e hD0 hD3 hqd,
    ConeHEquiv.ofHomotopyEquiv_qd f e hD0 hD3 hqd⟩

end Stage

section Disk

open ZInQ.Manuscript.RC.Local

variable {A : Type} [CommRing A] (F : Matrix (Fin 2) (Fin 2) A) (q : ℕ) (z zi : A)

/-- The terms of the two-place singular blocks are finite free (in every degree). PROVED. -/
theorem twoSingCx_free (n : ℤ) :
    Module.Free A ((twoSingCx F q z zi).X n) ∧ Module.Finite A ((twoSingCx F q z zi).X n) := by
  rcases n with (_ | _ | _ | n) | n
  · exact ⟨inferInstanceAs (Module.Free A (PUnit × PUnit)),
      inferInstanceAs (Module.Finite A (PUnit × PUnit))⟩
  · exact ⟨inferInstanceAs (Module.Free A ((Fin 2 → A) × (Fin 2 → A))),
      inferInstanceAs (Module.Finite A ((Fin 2 → A) × (Fin 2 → A)))⟩
  · exact ⟨inferInstanceAs (Module.Free A ((Fin 2 → A) × (Fin 2 → A))),
      inferInstanceAs (Module.Finite A ((Fin 2 → A) × (Fin 2 → A)))⟩
  · exact ⟨inferInstanceAs (Module.Free A (PUnit × PUnit)),
      inferInstanceAs (Module.Finite A (PUnit × PUnit))⟩
  · exact ⟨inferInstanceAs (Module.Free A (PUnit × PUnit)),
      inferInstanceAs (Module.Finite A (PUnit × PUnit))⟩

/-- The two-place singular blocks are strictly concentrated in degrees `≥ 0`. PROVED. -/
theorem twoSingCx_isStrictlyGE : (twoSingCx F q z zi).toCC.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = Int.negSucc k := ⟨(-i - 1).toNat, by omega⟩
  have hs : Subsingleton ((twoSingCx F q z zi).X (Int.negSucc k)) :=
    inferInstanceAs (Subsingleton (PUnit × PUnit))
  exact @ModuleCat.isZero_of_subsingleton A _ ((twoSingCx F q z zi).toCC.X (Int.negSucc k)) hs

/-- The differential of `twoSingCx` in the coordinates of the two places is `twoPlaceBlock`.
PROVED. -/
theorem twoSingCx_d12 (v : Fin 2 ⊕ Fin 2 → A) :
    (twoPlaceCoord (A := A)).symm
        (((twoSingCx F q z zi).toCC.d 1 2).hom (twoPlaceCoord (A := A) v)) =
      ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock F (q : A) z zi *ᵥ v := by
  have hd : ((twoSingCx F q z zi).toCC.d 1 2).hom (twoPlaceCoord (A := A) v) =
      (twoSingCx F q z zi).d 1 2 rfl (twoPlaceCoord v) := by
    simp [GCx.toCC]
    rfl
  rw [hd, ← twoSingD12_eq, LinearEquiv.symm_apply_apply, ← twoSing_matrix,
    LinearMap.toMatrix'_mulVec]

end Disk

section StageTwoSing

open ZInQ.Manuscript.RC.Local

variable {R : Type} [CommRing R] [Module.Injective R R]

/-- **The stage cone package with the two-place disk** (D2's retract onto `twoSingCx F q z zi`):
`ConeHEquiv R (Fin 2 ⊕ Fin 2) Bx.d0 … By.d2` with `qd = twoPlaceBlock F q z zi`. PROVED. -/
theorem coneHEquiv_of_switch_twoSing {Bx By : BlockComplex R} (f : GHom Bx.toGCx By.toGCx)
    {CP CR : GCx R} (E : SplitInclusion CP CR) (a : Bx.toGCx.toCC ⟶ CP.toCC)
    (b : CR.toCC ⟶ By.toGCx.toCC) (hf : GHom.toCC f = a ≫ GHom.toCC E.i ≫ b)
    [QuasiIso a] [QuasiIso b] (F : Matrix (Fin 2) (Fin 2) R) (q : ℕ) (z zi : R)
    (Rt : GRetract E.quotientCx (twoSingCx F q z zi)) :
    ∃ P : ConeHEquiv R (Fin 2 ⊕ Fin 2) Bx.d0 Bx.d1 Bx.d2 By.d0 By.d1 By.d2,
      P.qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock F (q : R) z zi := by
  have hfree := twoSingCx_free F q z zi
  have : ∀ n, Module.Free R ((twoSingCx F q z zi).X n) := fun n => (hfree n).1
  have : ∀ n, Module.Finite R ((twoSingCx F q z zi).X n) := fun n => (hfree n).2
  have := twoSingCx_isStrictlyGE F q z zi
  have : (twoSingCx F q z zi).toCC.IsKInjective := toCC_isKInjective_of_free _ 0
  exact coneHEquiv_of_switch f E a b hf Rt _ (twoPlaceCoord (A := R)).symm
    (twoPlaceCoord (A := R)).symm (inferInstanceAs (Subsingleton (PUnit × PUnit)))
    (inferInstanceAs (Subsingleton (PUnit × PUnit))) (fun x => by
      have h := twoSingCx_d12 F q z zi ((twoPlaceCoord (A := R)).symm x)
      exact (congrArg (fun y => (twoPlaceCoord (A := R)).symm
        (((twoSingCx F q z zi).toCC.d 1 2).hom y))
        (LinearEquiv.apply_symm_apply (twoPlaceCoord (A := R)) x).symm).trans h)

end StageTwoSing

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
