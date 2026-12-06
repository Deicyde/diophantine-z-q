import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaNCView
import ZInQKernel.Contrib.RC53Assist.CentralBridge.KummerPerfectQuad
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.R10Quad

/-!
# Rank 10: the shared counted stage inputs at the places over `2N`
From the level fact `h3l` (main's `producer_hNNB` form; tex 4005–4018, 3895–3905, 2729–2731,
4142–4146): torsion, division towers, Kummer perfectness and dimensions (rep A's CP1.1 pattern) at
`placesTwoN`, a conjugation there, and a stage's moving split pair (a2's template). Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.R10Inputs

open NumberField IsDedekindDomain CategoryTheory ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ActualConj)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect)
open scoped Classical

section Level
variable {ℓ : ℕ} {K : Type} [Field K]
  (h3l : ∀ q, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) (hℓ : 0 < ℓ)

/-- Places over `2` lie over `2N`. PROVED. -/
theorem two_mem_placesTwoN (v : HeightOneSpectrum (𝓞 K)) (hv : (2 : 𝓞 K) ∈ v.asIdeal) :
    v ∈ placesTwoN K ℓ := by
  show ((2 * newformLevel (Ecurve ℓ) : ℕ) : 𝓞 K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact Ideal.mul_mem_right _ _ hv

include h3l hℓ in
/-- Off `placesTwoN`, neither `2` nor `3ℓ` lies in the place. PROVED. -/
theorem not_mem_of_not_placesTwoN (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ placesTwoN K ℓ) :
    (2 : 𝓞 K) ∉ v.asIdeal ∧ ((3 * ℓ : ℕ) : 𝓞 K) ∉ v.asIdeal := by
  refine ⟨fun h => hv (two_mem_placesTwoN v h), fun h => hv
    (ZInQ.Contrib.OneProof.Ms4Address.mem_placesTwoN_of_sixEll hℓ h3l v ?_)⟩
  rw [show 6 * ℓ = 2 * (3 * ℓ) by ring, Nat.cast_mul]
  exact Ideal.mul_mem_left _ _ h

variable [NumberField K] [(Ecurve ℓ).IsElliptic]
include h3l hℓ in
/-- Full `2`-power torsion over `K_{placesTwoN}`. PROVED. -/
theorem hasFull : LambdaCoef.HasFullTwoTorsion K (placesTwoN K ℓ) ((Ecurve ℓ).baseChange K) :=
  ZInQ.Contrib.OneProof.Ms2Final.pkg2_full _
    (ZInQ.Contrib.OneProof.Ms4Address.mem_placesTwoN_of_sixEll hℓ h3l)

include h3l hℓ in
/-- Global division towers in `E(K_{placesTwoN})`. PROVED. -/
theorem hdiv : CalPoint.GlobalDivisionTowers (placesTwoN K ℓ) ((Ecurve ℓ).baseChange K) :=
  CalPoint.globalDivisionTowers_of_goodReduction _ _ two_mem_placesTwoN fun v hv =>
    ZInQ.Contrib.CloudB3E2.ChainActual.hasGoodReductionAt_of_not_mem ℓ v
      (not_mem_of_not_placesTwoN h3l hℓ v hv).1 (not_mem_of_not_placesTwoN h3l hℓ v hv).2

omit [(Ecurve ℓ).IsElliptic] in
/-- An actual conjugation over `placesTwoN` (it is conjugation-stable). PROVED. -/
theorem exists_conj (h2 : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    ∃ Cc : ActualConj K (placesTwoN K ℓ), Cc.κ ≠ RingEquiv.refl K :=
  ActualConj.exists h2 fun κ v w h => ZInQ.Contrib.OneProof.Ms4Address.placesTwoN_conj_iff ℓ κ v w h
end Level

/-- **Finite `2`-primary points over a number field** (Mathlib's `finite_torsion`). PROVED. -/
theorem finite_primaryComponent_two {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    [W.IsElliptic] : Finite (AddCommGroup.primaryComponent W.toAffine.Point 2) := by
  have : Finite (AddCommGroup.torsion W.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
  have h : AddCommGroup.primaryComponent W.toAffine.Point 2 ≤ AddCommGroup.torsion W.toAffine.Point :=
    fun x ⟨n, hn⟩ => by
      rw [AddCommGroup.mem_torsion]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2 ^ n, by positivity, hn⟩
  exact Finite.of_injective _ (AddSubgroup.inclusion_injective h)

/-- Finrank under the base change `ℤ₂ → ℚ₂` (rep A's CP1.1). PROVED. -/
theorem finrank_extendScalars_padicInt (M : ModuleCat.{0} ℤ_[2]) :
    Module.finrank ℚ_[2] ((ModuleCat.extendScalars PadicInt.Coe.ringHom).obj M) =
      Module.finrank ℤ_[2] M := by
  change Module.finrank ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] M) = Module.finrank ℤ_[2] M
  have h1 : Module.finrank ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] M) =
      Module.finrank ℤ_[2] (TensorProduct ℤ_[2] ℚ_[2] M) := by
    unfold Module.finrank; rw [IsFractionRing.rank_right_eq ℤ_[2] ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] M)]
  rw [h1]
  have : IsLocalizedModule (nonZeroDivisors ℤ_[2]) (TensorProduct.mk ℤ_[2] ℚ_[2] M 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ_[2]) ℚ_[2] _).mpr
      (TensorProduct.isBaseChange ℤ_[2] M ℚ_[2])
  exact IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ_[2]) (TensorProduct.mk ℤ_[2] ℚ_[2] M 1) le_rfl

section Kummer
variable {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) {K : Type} [Field K] [NumberField K]
  {S : Set (HeightOneSpectrum (𝓞 K))} {hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)}
  (kp : haveI := BaseZeroLeaf.isElliptic_curveOver hE K; KummerPerfect S (curveOver ℓ K) hFull)

include kp in
/-- **The four dimensions of `H^n(K₀)` from `kp`**: `(0, 1, 1, 0)` (rep A's CP1.1). PROVED. -/
theorem dims : Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology 0) = 0 ∧
    Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology 1) = 1 ∧
    Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology 2) = 1 ∧
    Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology 3) = 0 := by
  have := BaseZeroLeaf.isElliptic_curveOver hE K
  have e : ∀ n : ℤ, Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology n) =
      Module.finrank ℤ_[2] ((ZInQ.Manuscript.RC53Assist.CentralKummer.compactKummerComplex S
        (curveOver ℓ K) hFull).homology n) := fun n =>
    (ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerHomologyIso S (curveOver ℓ K) hFull
      n).toLinearEquiv.finrank_eq.trans (finrank_extendScalars_padicInt _)
  have := kp.shape.outside 0 (Or.inl zero_lt_one)
  exact ⟨(e 0).trans Module.finrank_zero_of_subsingleton, (e 1).trans kp.shape.rank_one,
    (e 2).trans kp.shape.rank_two, (e 3).trans kp.shape.rank_three⟩

include hE in
/-- **Kummer perfectness at `placesTwoN`** (G-C's `kummerPerfect_of_quadEquiv`; `h6` from `h3l`,
finite torsion from Mathlib). PROVED. -/
theorem kummerPerfect (h3l : ∀ q, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hℓ : 0 < ℓ) {k : ℤ} (hk : k < 0)
    (e : K ≃ₐ[ℚ] ZInQ.Manuscript.RC53Assist.CentralUniversal.QuadraticField k)
    (hS : (placesTwoN K ℓ).Finite) (hF : ∀ n : ℕ, FullTorsion K (placesTwoN K ℓ) (curveOver ℓ K) (2 ^ n))
    (B : CalibrationBookProps) (hSel : SelmerCorankOneOverK ℓ k) :
    haveI := BaseZeroLeaf.isElliptic_curveOver hE K; KummerPerfect (placesTwoN K ℓ) (curveOver ℓ K) hF :=
  haveI := BaseZeroLeaf.isElliptic_curveOver hE K
  haveI := finite_primaryComponent_two (curveOver ℓ K)
  ZInQ.Manuscript.RC53Assist.CentralBridge.kummerPerfect_of_quadEquiv hk e _ hS
    (ZInQ.Contrib.OneProof.Ms4Address.mem_placesTwoN_of_sixEll hℓ h3l) hF B hSel
end Kummer

section Pair
variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {Q : Finset ℕ} (G : GenuineFamilyMovingCharacter C.K ℓ Q)
  (h2 : Module.finrank ℚ C.K = 2) (Cc : ActualConj C.K (placesTwoN C.K ℓ))
  (hκ : Cc.κ ≠ RingEquiv.refl C.K) (hsplit : ∀ s, 2 ≤ (placesOf C.K (G.r s)).ncard)
  (hrd : ∀ s, ¬ ((G.r s : ℕ) : ℤ) ∣ NumberField.discr C.K) {S₀ : ℕ → Set (HeightOneSpectrum (𝓞 C.K))}
  (hSr : ∀ s, placesOf C.K (G.r s) ⊆ S₀ s)
  (hsub : ∀ s, S₀ s ⊆ placesTwoN C.K ℓ ∪ placesOf C.K 1 ∪ placesOf C.K (G.r s))

include h2 hκ hsplit hrd hSr hsub in
/-- **The moving split pair of the stage `s`** (a2's template, `R10Quad`). PROVED. -/
theorem movingPair (s : ℕ) : ∃ w wb : Places C.K (S₀ s), w.1 ∉ placesTwoN C.K ℓ ∧
    wb.1 ∉ placesTwoN C.K ℓ ∧ (∀ q : NewPlaces C.K (placesTwoN C.K ℓ) (S₀ s), q.1 = w.1 ∨ q.1 = wb.1) ∧
    w.1 ≠ wb.1 ∧ FrobQFixes C (G.r s) ∧ SplitPair Cc.κ (G.r s) w.1 wb.1 := by
  have hr := G.r_prime s
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.finite_of_ncard_pos
    (s := placesOf C.K (G.r s)) (by have := hsplit s; omega))).1 (by have := hsplit s; omega)
  have hprod := Ms3StageInverse.R10Quad.mul_eq_span_of_two_places h2 hr a b ha hb hab
  obtain ⟨hconj, habove, hcard, hcard'⟩ :=
    ZInQ.Manuscript.Ms4Address.SplitPairAux.splitPair_of_mul h2 Cc.κ hκ hr a b hprod hab
  have hnot : ∀ v ∈ placesOf C.K (G.r s), v ∉ placesTwoN C.K ℓ := fun v hv hv2 =>
    ZInQ.Contrib.OneProof.Ms4Address.not_mem_of_not_dvd hr hv
      (n := ((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ)) (by exact_mod_cast G.r_not_twoN s)
      (by exact_mod_cast hv2)
  refine ⟨⟨a, hSr s ha⟩, ⟨b, hSr s hb⟩, hnot a ha, hnot b hb, fun q => ?_, hab,
    Ms3StageInverse.R10Quad.frobQFixes_of_two_places C h2 hr (hrd s) a b ha hb hab,
    ⟨by ext1; exact hconj, habove, hcard, hcard'⟩⟩
  rcases hsub s q.2.1 with (h | h) | h
  · exact absurd h q.2.2
  · exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa [placesOf] using h)) q.1.isPrime.ne_top
  · exact ZInQ.Contrib.CloudB3E1RingClass.eq_or_eq_of_mul_eq_span hprod h
end Pair

end ZInQ.Contrib.OneProof.Ms7Mx.E3.R10Inputs
