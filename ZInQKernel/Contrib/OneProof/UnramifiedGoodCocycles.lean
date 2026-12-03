import ZInQKernel.Contrib.OneProof.UnramifiedKummerGood
import ZInQKernel.Contrib.CloudB3RC53.Mattuck.FiniteIndex
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Division
import ZInQKernel.Contrib.OneProof.Ms7E24.GoodReduction.Adapters
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.CompSep

/-!
# The good odd local condition in rank-one calibration

The application of Milne, *Arithmetic Duality Theorems*, I.3.8 in the rank-one
calibration takes a localized two-power torsion cocycle at a place outside the support.
At these places the multiplier is prime to the residue characteristic. Unique division
on the formal group gives the local point count required by the existing unramified
Kummer comparison. A Kummer representative is a coboundary in the group of all points,
and changing the representative changes its primitive by a torsion point.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.CalibrationLeaf

open NumberField IsDedekindDomain WeierstrassCurve ValuativeRel
open TauCeti TauCeti.ContCohomology
open ZInQ.Contrib.GaloisPT.ShaBridge
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.DivisionPoints
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.SelmerComplex
open scoped WithZero

open scoped Classical in
/-- Every representative of a local Kummer class is a coboundary in the point module. -/
private theorem exists_pointCoeff_coboundary {F : Type} [Field F]
    (B : WeierstrassCurve F) [B.IsElliptic] (m : ℕ) (hm : IsUnit (m : F))
    (c : Z1 (AbsoluteGaloisGroup F) (B.TorsionCoeff m))
    (hc : H1pi _ _ c ∈ (B.kummerMap m hm).range) :
    ∃ R : B.PointCoeff, ∀ σ, (c.1 σ : B.PointCoeff) = σ • R - R := by
  obtain ⟨P, hP⟩ := hc
  obtain ⟨Q, hQ⟩ := (B.kummerShortExact m hm).proj_surjective (B.basePointCoeff P)
  rw [kummerShortExact_proj, nsmulAddMonoidHom_apply] at hQ
  let k : Z1 (AbsoluteGaloisGroup F) (B.TorsionCoeff m) :=
    ⟨kummerCocycle hQ, kummerCocycle_mem_Z1 hQ⟩
  have hk : H1pi _ _ k = H1pi _ _ c := (kummerMap_eq_H1pi hm hQ).symm.trans hP
  obtain ⟨T, hT⟩ := mem_B1_iff.1 (H1pi_eq_iff.1 hk.symm)
  refine ⟨Q + (T : B.PointCoeff), fun σ => ?_⟩
  have h := congrArg (fun S : B.TorsionCoeff m => (S : B.PointCoeff)) (hT σ)
  change ((σ • T - T : B.TorsionCoeff m) : B.PointCoeff) =
    ((c.1 σ - kummerCocycle hQ σ : B.TorsionCoeff m) : B.PointCoeff) at h
  simp only [AddSubgroup.coe_sub, coe_smul_torsionCoeff, coe_kummerCocycle] at h
  rw [smul_add]
  rw [eq_add_of_sub_eq h.symm]
  abel

section IntegralModel

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- At an integral equation of good reduction the prescribed unramified cocycles of
prime-to-residue torsion are point coboundaries. -/
private theorem exists_coboundary_adicCompletion
    (C : WeierstrassCurve (v.adicCompletionIntegers K)) [C.IsElliptic]
    (m : ℕ) (hm : (m : 𝓞 K) ∉ v.asIdeal)
    (c : Gloc K v → PtAlg (v.adicCompletion K) (C.baseChange (v.adicCompletion K)))
    (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ + σ • c τ)
    (htors : ∀ σ, m • c σ = 0) (hin : ∀ σ, urRes K v σ = 1 → c σ = 0) :
    ∃ R, ∀ σ, c σ = σ • R - R := by
  classical
  let F := v.adicCompletion K
  let B := C.baseChange F
  let C' := C.map (v.integerEquivAdicCompletionIntegers (K := K)).symm.toRingHom
  have hmodel : C'.baseChange F = B := by
    ext <;> rfl
  letI : IsIntegral 𝒪[F] B := ⟨C', hmodel⟩
  letI : (integralModel 𝒪[F] B).IsElliptic := by
    rw [integralModel_eq_of_baseChange_eq hmodel]
    dsimp only [C']
    infer_instance
  have hunit := (v.isUnit_natCast_integer_adicCompletion_iff (K := K) m).2 hm
  have hres : (m : 𝓀[F]) ≠ 0 := by
    simpa only [map_natCast] using (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hunit
  have hmF : IsUnit (m : F) := by
    simpa only [map_natCast] using hunit.map (algebraMap 𝒪[F] F)
  haveI := ZInQ.Contrib.CloudB3RC53.Mattuck.finiteIndex_kerReduction v C
  have hcard := natCard_quotient_nsmul_eq_natCard_torsionBy (C.kerReduction v) m
    (WeierstrassCurve.nsmul_kerReduction_bijective v C hm)
  let e := compSepPt F B
  let g := compGal F
  let d : AbsoluteGaloisGroup F → B.TorsionCoeff m := fun σ =>
    ⟨e.symm (c (g.symm σ)), AddSubgroup.torsionBy.nsmul_iff.2 (by
      rw [← map_nsmul, htors, map_zero])⟩
  have hdcont : Continuous d :=
    ((continuous_of_discreteTopology (f := e.symm)).comp
      (hc.comp g.symm.continuous_toFun)).subtype_mk _
  have hd : d ∈ Z1 (AbsoluteGaloisGroup F) (B.TorsionCoeff m) :=
    mem_Z1_iff.2 ⟨hdcont, fun σ τ => by
      apply Subtype.ext
      change e.symm (c (g.symm (σ * τ))) = e.symm (c (g.symm σ)) + σ • e.symm (c (g.symm τ))
      have hsmul : e (σ • e.symm (c (g.symm τ))) = g.symm σ • c (g.symm τ) := by
        simpa only [e, g, ContinuousMulEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] using
          compSepPt_smul F B (g.symm σ) (e.symm (c (g.symm τ)))
      apply e.injective
      rw [map_mul, hcoc, map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
        hsmul]⟩
  let z : Z1 (AbsoluteGaloisGroup F) (B.TorsionCoeff m) := ⟨d, hd⟩
  have hz : H1pi _ _ z ∈ B.unramifiedTorsionCohomology m := by
    rw [mem_unramifiedTorsionCohomology_iff, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨0, fun σ => ?_⟩
    obtain ⟨τ, hτ, hτσ⟩ := σ.2
    have hτ' : urRes K v τ = 1 := (ZInQ.Contrib.OneProof.Ms7E17.urRes_eq_one_iff K v τ).2
      (TauCeti.mem_inertiaSubgroup_iff.1 hτ)
    have hσ : g.symm σ.1 = τ := by
      change g τ = σ.1 at hτσ
      rw [← hτσ, ContinuousMulEquiv.symm_apply_apply]
    have hd0 : d σ.1 = 0 := by
      apply Subtype.ext
      change e.symm (c (g.symm σ.1)) = 0
      rw [hσ, hin _ hτ', map_zero]
    simp only [cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      AddMonoidHom.id_apply, smul_zero, sub_zero]
    exact hd0.symm
  rw [← range_kummerMap_eq_unramifiedTorsionCohomology_of_card B m hres hcard] at hz
  obtain ⟨R, hR⟩ := exists_pointCoeff_coboundary B m hmF z hz
  refine ⟨e R, fun σ => ?_⟩
  have h := congrArg e (hR (g σ))
  change e (e.symm (c (g.symm (g σ)))) = e (g σ • R - R) at h
  rwa [ContinuousMulEquiv.symm_apply_apply, AddEquiv.apply_symm_apply, map_sub, compSepPt_smul] at h

/-- The prime-to-residue torsion case of the local coboundary statement used in
rank-one calibration, allowing good reduction after a change of Weierstrass model. -/
theorem exists_coboundary_of_goodReductionAt (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : HasGoodReductionAt W v) (m : ℕ) (hm : (m : 𝓞 K) ∉ v.asIdeal)
    (c : Gloc K v → PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)))
    (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ + σ • c τ)
    (htors : ∀ σ, m • c σ = 0) (hin : ∀ σ, urRes K v σ = 1 → c σ = 0) :
    ∃ R, ∀ σ, c σ = σ • R - R := by
  classical
  let F := v.adicCompletion K
  let O := v.adicCompletionIntegers K
  let B := W.baseChange F
  obtain ⟨D, h₁, h₂, h₃, h₄, h₆, hΔ⟩ :=
    ZInQ.Contrib.OneProof.Ms7E24.hasGoodReductionOverCompletion_of_hasGoodReductionAt v W hW
  let w : Valuation F ℤᵐ⁰ := Valued.v
  have lift (x : F) (hx : w x ≤ 1) : ∃ a : O, algebraMap O F a = x :=
    (Valuation.integer.integers w).exists_of_le_one hx
  letI : IsIntegral O (D • B) :=
    isIntegral_of_exists_lift _ (lift _ h₁) (lift _ h₂) (lift _ h₃) (lift _ h₄) (lift _ h₆)
  let C := integralModel O (D • B)
  letI : C.IsElliptic := by
    rw [isElliptic_iff, (Valuation.integer.integers w).isUnit_iff_valuation_eq_one,
      integralModel_Δ_eq]
    exact hΔ
  have hbase : C.baseChange F = D • B := baseChange_integralModel_eq _ _
  have solve := exists_coboundary_adicCompletion v C m hm
  -- The solution statement depends on the base-changed curve, so transport it along the model.
  have hsolve : ∀ d : Gloc K v → PtAlg F (D • B), Continuous d →
      (∀ σ τ, d (σ * τ) = d σ + σ • d τ) → (∀ σ, m • d σ = 0) →
      (∀ σ, urRes K v σ = 1 → d σ = 0) → ∃ R, ∀ σ, d σ = σ • R - R := by
    rw [← hbase]
    exact solve
  let e : PtAlg F (D • B) ≃+ PtAlg F B :=
    ((ptEquiv F (D • B)).symm.trans (B.pointEquivVariableChange _ D)).trans (ptEquiv F B)
  have he (σ : Gloc K v) (P : PtAlg F (D • B)) : e (σ • P) = σ • e P := by
    obtain ⟨P, rfl⟩ := (ptEquiv F (D • B)).surjective P
    simp only [e, smul_ptEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
      map_pointEquivVariableChange]
  obtain ⟨R, hR⟩ := hsolve (fun σ => e.symm (c σ))
    ((continuous_of_discreteTopology (f := e.symm)).comp hc)
    (fun σ τ => e.injective (by rw [AddEquiv.apply_symm_apply, map_add, he,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hcoc]))
    (fun σ => by rw [← map_nsmul, htors, map_zero])
    (fun σ hσ => by rw [hin σ hσ, map_zero])
  exact ⟨e R, fun σ => by
    simpa only [AddEquiv.apply_symm_apply, map_sub, he] using congrArg e (hR σ)⟩

end IntegralModel

open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.CloudB3E2.KcSplit (KcSelOfLocFinite)
open ZInQ.Manuscript.RC.LambdaCoef (two_pow_nsmul_lev)

/-- The Selmer input to rank-one calibration from the place dictionary and good reduction
outside the support. The support includes the places above `2`, so every cocycle outside it
has multiplier prime to the residue characteristic. -/
theorem kcSelOfLocFinite_of_goodReduction (k : ℤ)
    (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (E : WeierstrassCurve ℚ)
    (hD : KcPlaceDictionary k S E)
    (hGood : ∀ w ∉ S, HasGoodReductionAt (E.baseChange (QuadraticField k)) w) :
    KcSelOfLocFinite k S E := by
  intro hE hk hS h2 hF m f hf hloc p τ
  obtain ⟨w, -, himp⟩ := hD hE hk hS h2 hF m f hf p τ
  apply himp
  by_cases hw : w ∈ S
  · exact hloc ⟨w, hw⟩
  · let B := E.baseChange (QuadraticField k)
    letI : E.IsElliptic := hE
    have hm : ((2 ^ m : ℕ) : 𝓞 (QuadraticField k)) ∉ w.asIdeal := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact fun h => hw (h2 w (w.isPrime.mem_of_pow_mem m h))
    exact exists_coboundary_of_goodReductionAt w B (hGood w hw) (2 ^ m) hm
      (localizedCocycle B w f) (continuous_localizedCocycle B w f) (localizedCocycle_mul B w hf)
      (fun σ => by
        rw [localizedCocycle, ← map_nsmul, two_pow_nsmul_lev, map_zero])
      (localizedCocycle_inertia B hw hf)

open ZInQ.Manuscript (curve)
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex)
open ZInQ.Contrib.CloudB3RC53 (Ecurve Prints AnalyticRank)

/-- The rank-one calibration at an address, with the good odd local condition supplied
by reduction and the Kummer count. -/
theorem centralRankOne_of_goodReduction (Pr : Prints) (B : CalibrationBookProps) {k : ℤ} (hk : k < 0)
    {ℓ : ℕ} {h : ℤ} (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) h)
    (hS : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)),
      ((3 * h * ℓ : ℤ) : 𝓞 (QuadraticField k)) ∈ v.asIdeal → v ∈ G.S)
    (hD : KcPlaceDictionary k G.S (curve ((ℓ : ℚ) * h)))
    (hR : MilneADT_I_6_5_FixedLevelReading k G.S (curve ((ℓ : ℚ) * h)))
    (hDS : KcPlaceDictionaryS k G.S (curve ((ℓ : ℚ) * h)))
    (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1 :=
  centralRankOne_of_kc Pr B hk G
    (kcSelOfLocFinite_of_goodReduction k G.S _ hD (goodReduction_outside_support G hS))
    (kcLocOfSel_of_reading k G.S _ hR hDS) h1 h0

#print axioms centralRankOne_of_goodReduction

end ZInQ.Manuscript.RC.CalibrationLeaf
