import ZInQKernel.Contrib.OneProof.Ms75Hjay.CycleLift
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.KummerModel
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.PhiModel

/-!
# Rank 10: the model Kummer cycle `κ` of a point

For a point `P` with a global division tower `R`, the integral Kummer Selmer cocycle
`x = kummerSelmerCochain hR` of `C_K` is cohomologous to the image of a cycle `κ` of the finite free
block model `M_K` (`kummerModelHom` is a quasi-isomorphism; `exists_cycle_of_quasiIsoAt`):
`exists_kappa`. If the rational Kummer class of `P` is nonzero, `κ` is not a rational boundary of
the block model (`kappa_not_boundary`): a rational boundary would make a `2`-power multiple of `x`
an integral coboundary, so the class of `x` would be torsion and its rationalization zero.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open CategoryTheory Matrix
open ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Manuscript.RC53Assist.CentralKummer (compactKummerComplex rationalKummerHomologyIso)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Contrib.OneProof.Ms75Hjay (degOnePresentation degOnePresentation_degOneClass
  exists_cycle_of_quasiIsoAt)

section Classes

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat.{0} R) ℤ)

/-- The class of a coboundary is zero. -/
theorem degOneClass_eq_zero_of_eq_d (c : C.X 1) (hc : (C.d 1 2).hom c = 0) (z : C.X 0)
    (hz : (C.d 0 1).hom z = c) : degOneClass C c hc = 0 := by
  apply (degOnePresentation C).injective
  rw [degOnePresentation_degOneClass C c hc hc, map_zero, Submodule.Quotient.mk_eq_zero]
  exact ⟨z, Subtype.ext hz⟩

/-- Scalar multiples of degree-one classes. -/
theorem smul_degOneClass (r : R) (c : C.X 1) (hc : (C.d 1 2).hom c = 0)
    (hrc : (C.d 1 2).hom (r • c) = 0) : r • degOneClass C c hc = degOneClass C (r • c) hrc := by
  apply (degOnePresentation C).injective
  rw [map_smul, degOnePresentation_degOneClass C c hc hc,
    degOnePresentation_degOneClass C (r • c) hrc hrc]
  rfl

end Classes

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull)

/-- The integral Kummer Selmer cocycle, as a cochain of `C_K`. -/
abbrev kx {P : W.toAffine.Point} {Rt : ℕ → (W.baseChange (KS K S)).toAffine.Point}
    (hR : IsGlobalDivTower W P Rt) :
    (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData S W hFull)).toCC.X 1 :=
  kummerSelmerCochain S W hFull hR

/-- `C_K` as the complex of the Selmer data. -/
abbrev CK (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (W : WeierstrassCurve K) [W.IsElliptic] (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) :
    CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ :=
  (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
    (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData S W hFull)).toCC

/-- **The model Kummer cycle** of a point with a global division tower. -/
theorem exists_kappa {P : W.toAffine.Point} {Rt : ℕ → (W.baseChange (KS K S)).toAffine.Point}
    (hR : IsGlobalDivTower W P Rt) :
    ∃ (κ : (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).toGCx.toCC.X 1)
      (_ : ((ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).toGCx.toCC.d 1 2).hom κ = 0)
      (b : (CK S W hFull).X 0),
      ((CK S W hFull).d 0 1).hom b =
        ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom κ -
          kx hR := by
  have := ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom_quasiIso hP
  exact exists_cycle_of_quasiIsoAt _ _ (kummerSelmerCochain_closed S W hFull hR)

/-- **The model Kummer cycle of a point of nonzero rational Kummer class is not a rational
boundary.** -/
theorem kappa_not_boundary (hdiv : GlobalDivisionTowers S W) {P : W.toAffine.Point}
    {Rt : ℕ → (W.baseChange (KS K S)).toAffine.Point} (hR : IsGlobalDivTower W P Rt)
    (hP0 : rationalKummerClass S W hFull hdiv P ≠ 0)
    (κ : Fin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).m0 ⊕ Unit ⊕
      Fin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).m1 → ℤ_[2])
    (b : (CK S W hFull).X 0)
    (hb : ((CK S W hFull).d 0 1).hom b =
        ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom κ - kx hR) :
    ¬ ∃ u, vq κ = mq (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d0 *ᵥ u := by
  rintro ⟨u, hu⟩
  apply hP0
  obtain ⟨N, hN⟩ := exists_scale_vec u
  have hx : ((CK S W hFull).d 1 2).hom (kx hR) = 0 := kummerSelmerCochain_closed S W hFull hR
  -- `2^N κ = d₀ u'` integrally
  have hint : (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d0 *ᵥ intVec u N hN =
      (2 : ℤ_[2]) ^ N • κ := by
    apply vq_injective
    rw [← mq_mulVec, vq_intVec, Matrix.mulVec_smul, ← hu]
    funext i
    simp only [vq, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring_nf
    norm_cast
  -- `2^N x` is a coboundary
  have hcomm := congrArg (fun g => g.hom (intVec u N hN))
    ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).comm 0 1)
  simp only [ModuleCat.hom_comp] at hcomm
  have h1 : ((CK S W hFull).d 0 1).hom
      (((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 0).hom
        (intVec u N hN)) =
      (2 : ℤ_[2]) ^ N •
        ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom κ := by
    refine hcomm.trans ?_
    change ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom
      ((ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d0 *ᵥ intVec u N hN) = _
    exact (congrArg _ hint).trans (map_smul _ _ _)
  have hdx : ((CK S W hFull).d 0 1).hom
      (((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 0).hom
        (intVec u N hN) - (2 : ℤ_[2]) ^ N • b) = (2 : ℤ_[2]) ^ N • kx hR := by
    rw [map_sub, map_smul, hb, h1, smul_sub, sub_sub_cancel]
  -- its class is killed by `2^N`
  have h2x : ((CK S W hFull).d 1 2).hom ((2 : ℤ_[2]) ^ N • kx hR) = 0 := by
    rw [map_smul, hx, smul_zero]
  have hcl : (2 : ℤ_[2]) ^ N • degOneClass (compactKummerComplex S W hFull) (kx hR) hx = 0 :=
    (smul_degOneClass (compactKummerComplex S W hFull) _ _ hx h2x).trans
      (degOneClass_eq_zero_of_eq_d _ _ h2x _ hdx)
  rw [rationalKummerClass_apply S W hFull hdiv hR]
  change (rationalKummerHomologyIso S W hFull 1).inv.hom
    (TensorProduct.tmul ℤ_[2] oneQ2
      (degOneClass (compactKummerComplex S W hFull) (kx hR) hx)) = 0
  let q : (ModuleCat.restrictScalars PadicInt.Coe.ringHom).obj (ModuleCat.of ℚ_[2] ℚ_[2]) :=
    (((2 : ℚ_[2]) ^ N)⁻¹ : ℚ_[2])
  have hone : oneQ2 = (2 : ℤ_[2]) ^ N • q := by
    rw [ModuleCat.restrictScalars.smul_def]
    change (1 : ℚ_[2]) = PadicInt.Coe.ringHom ((2 : ℤ_[2]) ^ N) * ((2 : ℚ_[2]) ^ N)⁻¹
    rw [map_pow, map_ofNat, mul_inv_cancel₀ (pow_ne_zero N two_ne_zero)]
  have e := TensorProduct.smul_tmul (R := ℤ_[2]) ((2 : ℤ_[2]) ^ N) q
    (degOneClass (compactKummerComplex S W hFull) (kx hR) hx)
  have e2 : TensorProduct.tmul ℤ_[2] oneQ2
      (degOneClass (compactKummerComplex S W hFull) (kx hR) hx) = 0 :=
    (congrArg (fun z => TensorProduct.tmul ℤ_[2] z
      (degOneClass (compactKummerComplex S W hFull) (kx hR) hx)) hone).trans
      (e.trans ((congrArg _ hcl).trans (TensorProduct.tmul_zero _ _)))
  exact (congrArg _ e2).trans (map_zero _)

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
