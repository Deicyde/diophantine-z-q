import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.KappaClass

/-!
# Rank 10: the model Kummer cycle of a point of rational Kummer class zero

The converse of `kappa_not_boundary`: if the rational Kummer class of `P` vanishes, its model
Kummer cycle `κ` (`kummerModelHom κ − x = d b`) is a rational boundary of the Kummer model
(`kappa_boundary_of_zero`). Route: `1 ⊗ [x] = 0` in `ℚ₂ ⊗ H¹(C_K)` (`rationalKummerHomologyIso`),
so `2^N [x] = 0` (`ℚ₂ ⊗ –` is the localization at the nonzero elements, `ℤ₂ ∖ 0 = 2^ℕ · ℤ₂ˣ`);
the quasi-isomorphism `kummerModelHom` is injective on `H¹`, so `2^N κ = d⁰ u` integrally.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open CategoryTheory Matrix TensorProduct
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Contrib.OneProof.Ms3StageMaps (kummerModel kummerModelHom KummerPerfect)
open ZInQ.Contrib.OneProof.Ms75Hjay (exists_sub_eq_d_of_degOneClass_eq)

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)}
  (hP : KummerPerfect S W hFull)

/-- **The model Kummer cycle of a point of rational Kummer class zero is a rational boundary.**
Kind: PROVED. -/
theorem kappa_boundary_of_zero (hdiv : GlobalDivisionTowers S W) {P : W.toAffine.Point}
    {Rt : ℕ → (W.baseChange (KS K S)).toAffine.Point} (hR : IsGlobalDivTower W P Rt)
    (hP0 : rationalKummerClass S W hFull hdiv P = 0)
    (κ : Fin (kummerModel hP).m0 ⊕ Unit ⊕ Fin (kummerModel hP).m1 → ℤ_[2])
    (hκ : (kummerModel hP).d1 *ᵥ κ = 0)
    (b : (CK S W hFull).X 0)
    (hb : ((CK S W hFull).d 0 1).hom b =
        ((GHom.toCC (kummerModelHom hP)).f 1).hom κ - kx hR) :
    ∃ u, vq κ = mq (kummerModel hP).d0 *ᵥ u := by
  have hx : ((CK S W hFull).d 1 2).hom (kx hR) = 0 := kummerSelmerCochain_closed S W hFull hR
  -- the integral class is killed by a power of `2`
  have e := rationalKummerClass_apply S W hFull hdiv hR
  rw [hP0] at e
  have e2 : (oneQ2 ⊗ₜ[ℤ_[2]] kummerClassOf S W hFull P Rt hR) = 0 := by
    have e' : (ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerHomologyIso S W hFull
        1).toLinearEquiv.symm (oneQ2 ⊗ₜ[ℤ_[2]] kummerClassOf S W hFull P Rt hR) = 0 := e.symm
    exact (LinearEquiv.map_eq_zero_iff _).1 e'
  obtain ⟨⟨s, hs⟩, hsx⟩ : ∃ s : nonZeroDivisors ℤ_[2],
      s • kummerClassOf S W hFull P Rt hR = 0 := by
    have h' : TensorProduct.mk ℤ_[2] ℚ_[2] _ 1 (kummerClassOf S W hFull P Rt hR) = 0 := e2
    have hl : IsLocalizedModule (nonZeroDivisors ℤ_[2]) (TensorProduct.mk ℤ_[2] ℚ_[2]
        ((ZInQ.Manuscript.RC53Assist.CentralKummer.compactKummerComplex S W hFull).homology 1)
        1) :=
      (isLocalizedModule_iff_isBaseChange _ ℚ_[2] _).2 (TensorProduct.isBaseChange _ _ _)
    exact (IsLocalizedModule.eq_zero_iff _ _).1 h'
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsp := PadicInt.unitCoeff_spec hs0
  have key : (((PadicInt.unitCoeff hs0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * s =
      ((2 : ℕ) : ℤ_[2]) ^ s.valuation := by
    conv_lhs => arg 2; rw [hsp]
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hN : ((2 : ℕ) : ℤ_[2]) ^ s.valuation • kummerClassOf S W hFull P Rt hR = 0 := by
    have hsx' : s • kummerClassOf S W hFull P Rt hR = 0 := hsx
    rw [← key, mul_smul, hsx', smul_zero]
  -- transfer to the model through the quasi-isomorphism
  have hqi := ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom_quasiIso hP
  let κ' : ((kummerModel hP).toGCx.toCC.X 1) := κ
  have hκ' : (((kummerModel hP).toGCx.toCC).d 1 2).hom κ' = 0 := hκ
  have h2κ : (((kummerModel hP).toGCx.toCC).d 1 2).hom
      (((2 : ℕ) : ℤ_[2]) ^ s.valuation • κ') = 0 := by
    rw [map_smul, hκ', smul_zero]
  have hφκ : ((CK S W hFull).d 1 2).hom (((GHom.toCC (kummerModelHom hP)).f 1).hom κ') = 0 := by
    have h := congrArg (fun g => g.hom κ') ((GHom.toCC (kummerModelHom hP)).comm 1 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [h, hκ', map_zero]
  have hcls : degOneClass (CK S W hFull) (((GHom.toCC (kummerModelHom hP)).f 1).hom κ') hφκ =
      kummerClassOf S W hFull P Rt hR :=
    degOneClass_eq_of_sub_eq (CK S W hFull) _ _ hφκ hx b hb
  have hmap : (HomologicalComplex.homologyMap (GHom.toCC (kummerModelHom hP)) 1).hom
      (((2 : ℕ) : ℤ_[2]) ^ s.valuation • degOneClass _ κ' hκ') = 0 := by
    rw [map_smul, homologyMap_degOneClass _ κ' hκ' hφκ, hcls]
    exact hN
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (GHom.toCC (kummerModelHom hP)) 1).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hz := hinj (hmap.trans (map_zero _).symm)
  rw [smul_degOneClass _ _ _ hκ' h2κ] at hz
  obtain ⟨u', hu'⟩ := exists_sub_eq_d_of_degOneClass_eq _ _ 0 h2κ (map_zero _)
    (hz.trans (degOneClass_eq_zero _ rfl _).symm)
  rw [sub_zero] at hu'
  let u'' : Fin (kummerModel hP).m0 → ℤ_[2] := u'
  have hd : (kummerModel hP).d0 *ᵥ u'' = ((2 : ℕ) : ℤ_[2]) ^ s.valuation • κ := hu'
  refine ⟨(((2 : ℚ_[2]) ^ s.valuation)⁻¹) • vq u'', ?_⟩
  rw [Matrix.mulVec_smul, mq_mulVec, hd]
  funext i
  simp only [vq, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  congr 1

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
