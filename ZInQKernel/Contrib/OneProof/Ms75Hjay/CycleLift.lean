import ZInQKernel.Contrib.OneProof.Ms75Hjay.Realization

/-!
# The field `hjay` of base zero, step H4a: lifting a cocycle along a quasi-isomorphism

Manuscript `diophantine_zq.tex`, tex 3951–3968, 5315–5353.

For a quasi-isomorphism `φ : A ⟶ B` of cochain complexes of modules, every degree-one cocycle `c`
of `B` is cohomologous to `φ(v)` for a cocycle `v` of `A`: `d b = φ(v) - c`.

* `degOneClass_surjective` (PROVED): every degree-one class is the class of a cocycle;
* `exists_sub_eq_d_of_degOneClass_eq` (PROVED): cocycles with equal classes differ by a coboundary;
* **`exists_cycle_of_quasiIsoAt`** (PROVED).

Kinds: PROVED. No new hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Hjay

open CategoryTheory
open ZInQ.Manuscript.RC.CalPoint
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (homologyEquivOfClass)

variable {R : Type} [CommRing R]

/-- The presentation `H¹(C) ≃ ker d¹ / im d⁰` used below. Definition. -/
def degOnePresentation (C : CochainComplex (ModuleCat.{0} R) ℤ) :
    C.homology 1 ≃ₗ[R] (LinearMap.ker (C.sc' 0 1 2).g.hom ⧸
      LinearMap.range (C.sc' 0 1 2).moduleCatToCycles) :=
  homologyEquivOfClass C 0 1 2 (by simp) (by simp)
    (Submodule.mkQ (LinearMap.range (C.sc' 0 1 2).moduleCatToCycles))
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm

theorem degOnePresentation_degOneClass (C : CochainComplex (ModuleCat.{0} R) ℤ) (c : C.X 1)
    (hc : (C.d 1 2).hom c = 0) (hc2 : c ∈ LinearMap.ker (C.sc' 0 1 2).g.hom) :
    degOnePresentation C (degOneClass C c hc) = Submodule.Quotient.mk ⟨c, hc2⟩ :=
  homologyEquivOfClass_degOneClass C (by simp) (by simp) _ (Submodule.mkQ_surjective _)
    (Submodule.ker_mkQ _).symm c hc hc2

/-- **Every degree-one class is the class of a cocycle.** PROVED. -/
theorem degOneClass_surjective (C : CochainComplex (ModuleCat.{0} R) ℤ) (x : C.homology 1) :
    ∃ (c : C.X 1) (hc : (C.d 1 2).hom c = 0), degOneClass C c hc = x := by
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ (degOnePresentation C x)
  refine ⟨w.1, w.2, (degOnePresentation C).injective ?_⟩
  rw [degOnePresentation_degOneClass C w.1 w.2 w.2]
  exact hw

/-- **Cocycles with equal classes differ by a coboundary.** PROVED. -/
theorem exists_sub_eq_d_of_degOneClass_eq (C : CochainComplex (ModuleCat.{0} R) ℤ) (c c' : C.X 1)
    (hc : (C.d 1 2).hom c = 0) (hc' : (C.d 1 2).hom c' = 0)
    (h : degOneClass C c hc = degOneClass C c' hc') :
    ∃ b : C.X 0, (C.d 0 1).hom b = c - c' := by
  have e := congrArg (degOnePresentation C) h
  rw [degOnePresentation_degOneClass C c hc hc, degOnePresentation_degOneClass C c' hc' hc',
    Submodule.Quotient.eq] at e
  obtain ⟨b, hb⟩ := e
  exact ⟨b, congrArg Subtype.val hb⟩

/-- **A cocycle of the target of a quasi-isomorphism is cohomologous to the image of a cocycle.**
PROVED. -/
theorem exists_cycle_of_quasiIsoAt {A B : CochainComplex (ModuleCat.{0} R) ℤ} (φ : A ⟶ B)
    [QuasiIsoAt φ 1] (c : B.X 1) (hc : (B.d 1 2).hom c = 0) :
    ∃ (v : A.X 1) (_ : (A.d 1 2).hom v = 0) (b : B.X 0), (B.d 0 1).hom b = (φ.f 1).hom v - c := by
  obtain ⟨v, hv, hx⟩ := degOneClass_surjective A
    ((inv (HomologicalComplex.homologyMap φ 1)).hom (degOneClass B c hc))
  have hv' : (B.d 1 2).hom ((φ.f 1).hom v) = 0 := by
    have h := congrArg (fun g => g.hom v) (φ.comm 1 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [h, hv, map_zero]
  have hcls : degOneClass B ((φ.f 1).hom v) hv' = degOneClass B c hc := by
    rw [← homologyMap_degOneClass φ v hv hv', hx]
    change (inv (HomologicalComplex.homologyMap φ 1) ≫ HomologicalComplex.homologyMap φ 1).hom _ = _
    rw [IsIso.inv_hom_id]
    rfl
  obtain ⟨b, hb⟩ := exists_sub_eq_d_of_degOneClass_eq B _ _ hv' hc hcls
  exact ⟨v, hv, b, hb⟩

end ZInQ.Contrib.OneProof.Ms75Hjay
