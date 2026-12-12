import ZInQKernel.Contrib.OneProof.RC.Wiring.CalPointKummerClass

/-!
# The field `hjay` of base zero, step H1: the rational Kummer class is the class of the
rationalized integral Kummer cycle

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986, `z₀ = i(LmP)`), tex 3952–3962
(`K₀ = C_K ⊗ ℚ₂`).

`rationalKummerClass` is defined through the flat base-change isomorphism
`Hⁿ(C ⊗ ℚ₂) ≅ Hⁿ(C) ⊗ ℚ₂` (`rationalizationHomologyIso`, a `ShortComplex.mapHomologyIso`).
Here it is computed on cycles:

* `extendScalarsQ_map_injective` (PROVED): extension of scalars along `ℤ₂ → ℚ₂` keeps injective
  maps injective (flatness);
* `rationalizationHomologyIso_inv_degOneClass` (PROVED): for any complex `C` of `ℤ₂`-modules and
  any degree-one cocycle `c`, the inverse of the base-change isomorphism sends `1 ⊗ [c]` to the
  class `[1 ⊗ c]` in `C ⊗ ℚ₂`;
* **`rationalKummerClass_eq_degOneClass`** (PROVED): the rational Kummer class of a rational point
  with a global tower `R` is the class in `K₀` of the rationalized Selmer cocycle
  `1 ⊗ (a_R, u_R, 0)`, whose integral class is `kummerClassOf`.

Kinds: PROVED. No new hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Hjay

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Manuscript.RC53Assist.CentralKummer (compactKummerComplex rationalKummerComplex
  rationalKummerHomologyIso rationalizationHomologyIso flat_padicIntCoe)
open ZInQ.Manuscript.RC53Assist.CentralSelmer (scalarChangedComplex)

/-- **Extension of scalars along `ℤ₂ → ℚ₂` keeps injective maps injective** (`ℚ₂` is flat over
`ℤ₂`). PROVED. -/
theorem extendScalarsQ_map_injective {M N : ModuleCat.{0} ℤ_[2]} (f : M ⟶ N)
    (hf : Function.Injective f.hom) :
    Function.Injective
      ((ModuleCat.extendScalars (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])).map f).hom := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat flat_padicIntCoe
  have : Mono f := (ModuleCat.mono_iff_injective f).2 hf
  have hm : Mono ((ModuleCat.extendScalars (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])).map f) :=
    Functor.map_mono _ f
  exact (ModuleCat.mono_iff_injective _).1 hm

/-- **The base-change isomorphism on degree-one classes** (tex 3952–3962): the inverse of
`H¹(C ⊗ ℚ₂) ≅ H¹(C) ⊗ ℚ₂` sends `1 ⊗ [c]` to `[1 ⊗ c]`. PROVED. -/
theorem rationalizationHomologyIso_inv_degOneClass (C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ)
    (c : C.X 1) (hc : (C.d 1 2).hom c = 0)
    (hc' : ((scalarChangedComplex PadicInt.Coe.ringHom C).d 1 2).hom (rationalize (C.X 1) c) = 0) :
    (rationalizationHomologyIso C 1).inv.hom (TensorProduct.tmul ℤ_[2] oneQ2 (degOneClass C c hc)) =
      degOneClass (scalarChangedComplex PadicInt.Coe.ringHom C) (rationalize (C.X 1) c) hc' := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat flat_padicIntCoe
  have : Limits.PreservesFiniteColimits
      (ModuleCat.extendScalars.{0, 0, 0} (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])) := by
    have := (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0}
      (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])).leftAdjoint_preservesColimits
    infer_instance
  set F := ModuleCat.extendScalars.{0, 0, 0} (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])
  set K₀ := scalarChangedComplex PadicInt.Coe.ringHom C
  set y := degOneCycle K₀ (rationalize (C.X 1) c) hc'
  set z := degOneCycle C c hc
  -- the cycles isomorphism sends `y` to `1 ⊗ z`
  have hcyc : ((C.sc 1).mapCyclesIso F).hom.hom y = TensorProduct.tmul ℤ_[2] oneQ2 z := by
    apply extendScalarsQ_map_injective (C.sc 1).iCycles (degOne_iCycles_injective C)
    have h1 := congrArg (fun f => f.hom y) ((C.sc 1).mapCyclesIso_hom_iCycles F)
    simp only [ModuleCat.hom_comp] at h1
    refine h1.trans ?_
    refine Eq.trans ?_
      (ModuleCat.ExtendScalars.map_tmul PadicInt.Coe.ringHom (C.sc 1).iCycles (1 : ℚ_[2]) z).symm
    exact (iCycles_degOneCycle K₀ _ hc').trans
      (congrArg (TensorProduct.tmul ℤ_[2] oneQ2) (iCycles_degOneCycle C c hc).symm)
  have key : (rationalizationHomologyIso C 1).hom.hom (degOneClass K₀ (rationalize (C.X 1) c) hc') =
      TensorProduct.tmul ℤ_[2] oneQ2 (degOneClass C c hc) := by
    have h2 := congrArg (fun f => f.hom y) (ShortComplex.homologyπ_comp_mapHomologyIso_hom (C.sc 1) F)
    simp only [ModuleCat.hom_comp] at h2
    refine h2.trans ?_
    refine (congrArg (F.map (C.sc 1).homologyπ).hom hcyc).trans ?_
    exact ModuleCat.ExtendScalars.map_tmul PadicInt.Coe.ringHom (C.sc 1).homologyπ (1 : ℚ_[2]) z
  rw [← key]
  change ((rationalizationHomologyIso C 1).hom ≫ (rationalizationHomologyIso C 1).inv).hom _ = _
  rw [Iso.hom_inv_id]
  rfl

/-- **The rational Kummer class is the class of the rationalized integral Kummer cycle**
(tex 3895–3986, 3952–3962): for a global tower `R` of `P`, `rationalKummerClass P = [1 ⊗ (a_R, u_R, 0)]`
in `H¹(K₀)`. PROVED. -/
theorem rationalKummerClass_eq_degOneClass {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (hdiv : GlobalDivisionTowers S W)
    {P : W.toAffine.Point} {R : ℕ → (W.baseChange (KS K S)).toAffine.Point}
    (hR : IsGlobalDivTower W P R)
    (hc' : ((rationalKummerComplex S W hFull).d 1 2).hom
      (rationalize ((compactKummerComplex S W hFull).X 1) (kummerSelmerCochain S W hFull hR)) = 0) :
    rationalKummerClass S W hFull hdiv P =
      degOneClass (rationalKummerComplex S W hFull)
        (rationalize ((compactKummerComplex S W hFull).X 1) (kummerSelmerCochain S W hFull hR)) hc' := by
  rw [rationalKummerClass_apply S W hFull hdiv hR]
  exact rationalizationHomologyIso_inv_degOneClass (compactKummerComplex S W hFull) _
    (kummerSelmerCochain_closed S W hFull hR) hc'

end ZInQ.Contrib.OneProof.Ms75Hjay
