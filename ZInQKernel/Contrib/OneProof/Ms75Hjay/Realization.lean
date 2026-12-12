import ZInQKernel.Contrib.OneProof.Ms75Hjay.RationalBridge
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Repair

/-!
# The field `hjay` of base zero, step H2: `e₁` of the repaired realization on a class

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3951–3968), (5.7c) (tex 5315–5353).

The repaired realization `KummerRepair.toRealization` has
`f₁ : H¹(K₀) ≃ H¹(M ⊗ ℚ₂) ≃ matH¹(M ⊗ ℚ₂) ≃ matH¹(C)`. Here it is computed on the class of a
rationalized integral cocycle `c` of `C_K` which is cohomologous to `j(x)` for an integral cycle `x`
of the finite free model `M`: the value is the class of `(lim f₁) · x`, where `f₁` are the
comparison matrices. It reads only `M`, `j` and the `f₁` entries of the comparisons, so it does
not depend on the inverse data `g, h, k, λ`.

* `homologyEquivOfClass_degOneClass` (PROVED): a cohomology presentation from a cycle-class map
  sends the class of a cocycle to the image of the cocycle;
* `FourModel.h1_degOneClass` (PROVED): the matrix cohomology of a four-term model on the class
  of a cocycle;
* **`KummerRepair.toRealization_f1_degOneClass`** (PROVED): the computation above.

Kinds: PROVED. No new hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Hjay

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC53Assist.CentralKummer (compactKummerComplex rationalKummerComplex
  tateKummerSelData)
open ZInQ.Manuscript.RC53Assist.CentralSelmer (scalarChangedComplex)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Contrib.OneProof.Ms2CentralFibre
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock blockEquiv piScalarRight_one_tmul)
open ZInQ.Contrib.OneProof.GenuineSelmerB (matH1)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (homologyEquivOfClass)
open ZInQ.Manuscript.RC.Limits (ulimMat)

/-! ### Presentations of the cohomology on classes of cocycles -/

/-- **A cohomology presentation from a cycle-class map, on the class of a cocycle**: it sends
`[c]` to the image of `c`. PROVED. -/
theorem homologyEquivOfClass_degOneClass {R : Type} [CommRing R]
    (C : CochainComplex (ModuleCat.{0} R) ℤ) (hi : (ComplexShape.up ℤ).prev 1 = 0)
    (hj : (ComplexShape.up ℤ).next 1 = 2) {H : Type} [AddCommGroup H] [Module R H]
    (f : LinearMap.ker (C.sc' 0 1 2).g.hom →ₗ[R] H) (hf : Function.Surjective f)
    (hker : LinearMap.range (C.sc' 0 1 2).moduleCatToCycles = LinearMap.ker f)
    (c : C.X 1) (hc : (C.d 1 2).hom c = 0) (hc2 : c ∈ LinearMap.ker (C.sc' 0 1 2).g.hom) :
    homologyEquivOfClass C 0 1 2 hi hj f hf hker (degOneClass C c hc) = f ⟨c, hc2⟩ := by
  set z := degOneCycle C c hc
  have e1 : (C.homologyIsoSc' 0 1 2 hi hj).hom.hom ((C.homologyπ 1).hom z) =
      (C.sc' 0 1 2).homologyπ.hom ((C.cyclesIsoSc' 0 1 2 hi hj).hom.hom z) := by
    have h := congrArg (fun g => g.hom z) (C.π_homologyIsoSc'_hom 0 1 2 hi hj)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h
  have e2 : ∀ w : (C.sc' 0 1 2).cycles,
      (C.sc' 0 1 2).moduleCatHomologyIso.hom.hom ((C.sc' 0 1 2).homologyπ.hom w) =
        Submodule.Quotient.mk ((C.sc' 0 1 2).moduleCatCyclesIso.hom.hom w) := by
    intro w
    have h := congrArg (fun g => g.hom ((C.sc' 0 1 2).moduleCatCyclesIso.hom.hom w))
      (C.sc' 0 1 2).moduleCatCyclesIso_inv_π
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [show (C.sc' 0 1 2).moduleCatCyclesIso.inv.hom
        ((C.sc' 0 1 2).moduleCatCyclesIso.hom.hom w) = w from
      congrArg (fun g => g.hom w) (C.sc' 0 1 2).moduleCatCyclesIso.hom_inv_id] at h
    rw [h]
    change ((C.sc' 0 1 2).moduleCatHomologyIso.inv ≫
      (C.sc' 0 1 2).moduleCatHomologyIso.hom).hom _ = _
    rw [Iso.inv_hom_id]
    rfl
  have e3 : (C.sc' 0 1 2).moduleCatCyclesIso.hom.hom ((C.cyclesIsoSc' 0 1 2 hi hj).hom.hom z) =
      ⟨c, hc2⟩ := by
    apply Subtype.ext
    refine ((C.sc' 0 1 2).moduleCatCyclesIso_hom_i_apply _).trans ?_
    have h := congrArg (fun g => g.hom z) (C.cyclesIsoSc'_hom_iCycles 0 1 2 hi hj)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.trans (iCycles_degOneCycle C c hc)
  change f.quotKerEquivOfSurjective hf (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) _
    ((C.sc' 0 1 2).moduleCatHomologyIso.hom.hom
      ((C.homologyIsoSc' 0 1 2 hi hj).hom.hom ((C.homologyπ 1).hom z)))) = _
  rw [e1, e2, e3]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk f hf _

/-- **The matrix cohomology of a four-term model on the class of a cocycle**: `h₁ [y] = [e₁ y]`.
PROVED. -/
theorem FourModel.h1_degOneClass {K : Type} [Field K] {ι0 ι1 ι2 ι3 : Type} [Fintype ι0]
    [Fintype ι1] [Fintype ι2] [Fintype ι3] {C : FourCx K ι0 ι1 ι2 ι3} (M : FourModel C)
    (y : M.Y.toCC.X 1) (hy : (M.Y.toCC.d 1 2).hom y = 0) :
    ∃ h : M.b.e1 y ∈ LinearMap.ker C.d1.mulVecLin,
      M.h1 (degOneClass M.Y.toCC y hy) = Submodule.Quotient.mk ⟨M.b.e1 y, h⟩ := by
  refine ⟨?_, ?_⟩
  · have e := M.hd1 y
    rw [← GCx.toCC_d_hom M.Y 1 2 rfl y, hy] at e
    exact (LinearMap.mem_ker).2 (e.symm.trans (M.b.e2.map_zero))
  · unfold FourModel.h1 homologyMidEquiv
    exact homologyEquivOfClass_degOneClass _ _ _ _ _ _ y hy hy

/-! ### The repaired realization on a class -/

section Repair

variable {β0 β1 β2 β3 : Type} [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]
  {F : Type} [Field F] [NumberField F]
  {C : FourCx ℚ_[2] β0 β1 β2 β3} {U : Ultrafilter ℕ} {T0 : ℕ → Matrix β1 β0 ℤ_[2]}
  {T1 : ℕ → Matrix β2 β1 ℤ_[2]} {T2 : ℕ → Matrix β3 β2 ℤ_[2]}
  {S : Set (HeightOneSpectrum (𝓞 F))} {W : WeierstrassCurve F} [W.IsElliptic]
  {hFull : ∀ n : ℕ, FullTorsion F S W (2 ^ n)}

/-- **`e₁` of the repaired realization on the class of a rationalized integral cocycle**
(tex 3951–3968, 5315–5353): if the integral cocycle `c` of `C_K` is cohomologous to `j(v)` for an
integral cycle `v` of the finite free model `M`, then `f₁ [1 ⊗ c]` is the class of
`(lim f₁) · v` in `matH¹(C)`. PROVED. -/
theorem KummerRepair.toRealization_f1_degOneClass (Z : KummerRepair C U T0 T1 T2 S W hFull)
    (hU : (U : Filter ℕ) ≤ cofinite) (hC0 : C.d0 = (ulimMat U T0).map ρQ)
    (hC1 : C.d1 = (ulimMat U T1).map ρQ) (hC2 : C.d2 = (ulimMat U T2).map ρQ)
    (v : Fin Z.M.m0 ⊕ Unit ⊕ Fin Z.M.m1 → ℤ_[2]) (hv : Z.M.d1 *ᵥ v = 0)
    (c : (compactKummerComplex S W hFull).X 1) (b : (compactKummerComplex S W hFull).X 0)
    (hb : ((compactKummerComplex S W hFull).d 0 1).hom b =
      (show (compactKummerComplex S W hFull).X 1 from
        ((GHom.toCC Z.j).f 1).hom (show Z.M.toGCx.toCC.X 1 from v)) - c)
    (hc' : ((rationalKummerComplex S W hFull).d 1 2).hom
      (rationalize ((compactKummerComplex S W hFull).X 1) c) = 0) :
    ∃ h : ((CmpMats.lim U Z.cmp).f1.map ρQ) *ᵥ (ρQ ∘ v) ∈ LinearMap.ker C.d1.mulVecLin,
      (Z.toRealization hU hC0 hC1 hC2).f1
          (degOneClass (rationalKummerComplex S W hFull)
            (rationalize ((compactKummerComplex S W hFull).X 1) c) hc') =
        Submodule.Quotient.mk ⟨_, h⟩ := by
  set K₀ := rationalKummerComplex S W hFull
  set x : Z.M.toGCx.toCC.X 1 := v
  have hv1 : (Z.M.toGCx.toCC.d 1 2).hom x = 0 :=
    (GCx.toCC_d_hom Z.M.toGCx 1 2 rfl x).trans hv
  have hv1' : ((scalarChangedComplex ρQ Z.M.toGCx.toCC).d 1 2).hom
      (rationalize (Z.M.toGCx.toCC.X 1) x) = 0 := by
    refine (ModuleCat.ExtendScalars.map_tmul ρQ (Z.M.toGCx.toCC.d 1 2) (1 : ℚ_[2]) x).trans ?_
    rw [hv1, TensorProduct.tmul_zero]
    exact rfl
  -- step 1: `H¹(j ⊗ ℚ₂)` sends `[1 ⊗ v]` to `[1 ⊗ c]`
  have hjx : (K₀.d 1 2).hom ((Z.jQ.f 1).hom (rationalize (Z.M.toGCx.toCC.X 1) x)) = 0 := by
    have h := congrArg (fun g => g.hom (rationalize (Z.M.toGCx.toCC.X 1) x)) (Z.jQ.comm 1 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.trans ((congrArg (Z.jQ.f 2).hom hv1').trans (map_zero _))
  have step1 : (HomologicalComplex.homologyMap Z.jQ 1).hom
      (degOneClass _ (rationalize (Z.M.toGCx.toCC.X 1) x) hv1') = degOneClass K₀ _ hc' := by
    rw [homologyMap_degOneClass Z.jQ _ hv1' hjx]
    refine degOneClass_eq_of_sub_eq K₀ _ _ hjx hc'
      (rationalize ((compactKummerComplex S W hFull).X 0) b) ?_
    refine (ModuleCat.ExtendScalars.map_tmul ρQ ((compactKummerComplex S W hFull).d 0 1)
      (1 : ℚ_[2]) b).trans ?_
    rw [hb, TensorProduct.tmul_sub]
    congr 1
  -- step 2: the model isomorphism sends `[1 ⊗ v]` to `[ρ v]`
  have hv2 : ((bcBlock ρQ Z.M).toGCx.toCC.d 1 2).hom
      ((Z.modelIso.hom.f 1).hom (rationalize (Z.M.toGCx.toCC.X 1) x)) = 0 := by
    have h := congrArg (fun g => g.hom (rationalize (Z.M.toGCx.toCC.X 1) x)) (Z.modelIso.hom.comm 1 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.trans ((congrArg (Z.modelIso.hom.f 2).hom hv1').trans (map_zero _))
  have hmodel : (Z.modelIso.hom.f 1).hom (rationalize (Z.M.toGCx.toCC.X 1) x) = ρQ ∘ v :=
    piScalarRight_one_tmul (A := ℤ_[2]) ℚ_[2] v
  have step2 : (HomologicalComplex.homologyMap Z.modelIso.hom 1).hom
      (degOneClass _ (rationalize (Z.M.toGCx.toCC.X 1) x) hv1') =
        degOneClass _ ((Z.modelIso.hom.f 1).hom (rationalize (Z.M.toGCx.toCC.X 1) x)) hv2 :=
    homologyMap_degOneClass _ _ hv1' hv2
  -- step 3: the matrix cohomology of the block model and the limit comparison
  obtain ⟨hk, hh1⟩ := FourModel.h1_degOneClass (FourModel.ofBlock (bcBlock ρQ Z.M))
    ((Z.modelIso.hom.f 1).hom (rationalize (Z.M.toGCx.toCC.X 1) x)) hv2
  obtain ⟨hf, hf1⟩ := FourHomotopyInverseEquiv.e1Equiv_mk (Z.limInverse hU hC0 hC1 hC2)
    ⟨_, hk⟩
  have hK1 : Z.hK 1 (degOneClass K₀ _ hc') =
      degOneClass _ ((Z.modelIso.hom.f 1).hom (rationalize (Z.M.toGCx.toCC.X 1) x)) hv2 := by
    have hsymm : (MsLemma88.homologyEquiv Z.jQ 1).symm (degOneClass K₀ _ hc') =
        degOneClass _ (rationalize (Z.M.toGCx.toCC.X 1) x) hv1' := by
      rw [LinearEquiv.symm_apply_eq]
      exact step1.symm
    change (HomologicalComplex.homologyMap Z.modelIso.hom 1).hom
      ((MsLemma88.homologyEquiv Z.jQ 1).symm (degOneClass K₀ _ hc')) = _
    rw [hsymm, step2]
  refine ⟨?_, ?_⟩
  · rw [← hmodel]
    exact hf
  · change FourHomotopyInverseEquiv.e1Equiv (Z.limInverse hU hC0 hC1 hC2)
      ((FourModel.ofBlock (bcBlock ρQ Z.M)).h1 (Z.hK 1 (degOneClass K₀ _ hc'))) = _
    rw [hK1]
    refine (congrArg (FourHomotopyInverseEquiv.e1Equiv (Z.limInverse hU hC0 hC1 hC2)) hh1).trans
      (hf1.trans ?_)
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (congrArg (fun w => (CmpMats.lim U Z.cmp).f1.map ρQ *ᵥ w) hmodel))

end Repair

end ZInQ.Contrib.OneProof.Ms75Hjay
