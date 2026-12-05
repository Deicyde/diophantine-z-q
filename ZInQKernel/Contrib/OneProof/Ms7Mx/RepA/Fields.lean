import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepP

/-!
# The `rep` fields `hdiv` and `dim0`–`dim3`, and the uniqueness of the stage pin

Manuscript `diophantine_zq.tex`, base zero (tex 4330–4376), the rational Kummer class of the
ring-class point (tex 3904–3905), the dimensions of the central fibre (tex 4007–4018, 4350–4352),
the fixed orientations of the stage inputs (tex 2914–2921).

Fields of `Ms75Final.BaseZeroInputs4LAt` at the support `P_K ∪ (places of the chain)` of
`Ms7Mx.MQ.BaseZeroInputs4LMxP`, proved from counted inputs only:

* **`hdiv_union`** (PROVED): the global division towers at that support, from
  `CalPoint.globalDivisionTowers_of_goodReduction` (good reduction off `placesTwoN`, the
  places above `2` inside `placesTwoN`);
* **`finrank_extendScalars_padicInt`** (PROVED): finrank over `ℚ₂` of the base change of a
  `ℤ₂`-module equals its finrank over `ℤ₂` (Mathlib: flat base change to the fraction field);
* **`dim0_of_kp`**, **`dim1_of_kp`**, **`dim2_of_kp`**, **`dim3_of_kp`** (PROVED): the four
  dimension fields from `kp` (`KummerPerfect`) through `rationalKummerHomologyIso`;
* **`finiteDimensional_kummerK0_of_kp`** (PROVED): every `Hⁿ(K₀)` is finite dimensional over `ℚ₂`,
  from `kp.finite` (for the no-chain model's `central`);
* **`E2AnchorPinL.triple_unique`** (PROVED): two stage pins of one address package pin the same
  triple `(cp, emb, κ)` (the retained stages are `U`-large, so some stage `t + 1` is retained).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.RepA

open Filter NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam)
open Classical

/-! ### The finrank of a base change `ℤ₂ → ℚ₂` -/

/-- **Finrank under the base change `ℤ₂ → ℚ₂`** (PROVED): `ℚ₂ ⊗ M` is the localization of `M` at
the nonzero divisors, so its `ℤ₂`-finrank is that of `M`, and over the fraction field `ℚ₂` the
`ℚ₂`- and `ℤ₂`-finranks agree. -/
theorem finrank_extendScalars_padicInt (M : ModuleCat.{0} ℤ_[2]) :
    Module.finrank ℚ_[2] ((ModuleCat.extendScalars PadicInt.Coe.ringHom).obj M) =
      Module.finrank ℤ_[2] M := by
  change Module.finrank ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] M) = Module.finrank ℤ_[2] M
  have h1 : Module.finrank ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] M) =
      Module.finrank ℤ_[2] (TensorProduct ℤ_[2] ℚ_[2] M) := by
    unfold Module.finrank
    rw [IsFractionRing.rank_right_eq ℤ_[2] ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] M)]
  rw [h1]
  have : IsLocalizedModule (nonZeroDivisors ℤ_[2]) (TensorProduct.mk ℤ_[2] ℚ_[2] M 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ_[2]) ℚ_[2] _).mpr
      (TensorProduct.isBaseChange ℤ_[2] M ℚ_[2])
  exact IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ_[2]) (TensorProduct.mk ℤ_[2] ℚ_[2] M 1)
    le_rfl

section Dims

variable {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) {K : Type} [Field K] [NumberField K]
  {S : Set (HeightOneSpectrum (𝓞 K))} {hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)}

/-- the `ℚ₂`-finrank of `H^n(K₀)` is the `ℤ₂`-finrank of `H^n(C_K)` -/
theorem finrank_kummerK0 (n : ℤ) :
    Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology n) =
      (haveI := BaseZeroLeaf.isElliptic_curveOver hE K
      Module.finrank ℤ_[2]
        ((RC53Assist.CentralKummer.compactKummerComplex S (curveOver ℓ K) hFull).homology n)) := by
  have := BaseZeroLeaf.isElliptic_curveOver hE K
  exact (RC53Assist.CentralKummer.rationalKummerHomologyIso S (curveOver ℓ K) hFull
    n).toLinearEquiv.finrank_eq.trans (finrank_extendScalars_padicInt _)

/-- **`dim H⁰(K₀) = 0` from `kp`** (PROVED). -/
theorem dim0_of_kp
    (kp : haveI := BaseZeroLeaf.isElliptic_curveOver hE K; KummerPerfect S (curveOver ℓ K) hFull) :
    Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology 0) = 0 := by
  have := BaseZeroLeaf.isElliptic_curveOver hE K
  have := kp.shape.outside 0 (Or.inl zero_lt_one)
  exact (finrank_kummerK0 hE 0).trans Module.finrank_zero_of_subsingleton

/-- **`dim H¹(K₀) = 1` from `kp`** (PROVED). -/
theorem dim1_of_kp
    (kp : haveI := BaseZeroLeaf.isElliptic_curveOver hE K; KummerPerfect S (curveOver ℓ K) hFull) :
    Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology 1) = 1 :=
  (finrank_kummerK0 hE 1).trans kp.shape.rank_one

/-- **`dim H²(K₀) = 1` from `kp`** (PROVED). -/
theorem dim2_of_kp
    (kp : haveI := BaseZeroLeaf.isElliptic_curveOver hE K; KummerPerfect S (curveOver ℓ K) hFull) :
    Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology 2) = 1 :=
  (finrank_kummerK0 hE 2).trans kp.shape.rank_two

/-- **`dim H³(K₀) = 0` from `kp`** (PROVED). -/
theorem dim3_of_kp
    (kp : haveI := BaseZeroLeaf.isElliptic_curveOver hE K; KummerPerfect S (curveOver ℓ K) hFull) :
    Module.finrank ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology 3) = 0 :=
  (finrank_kummerK0 hE 3).trans kp.shape.rank_three

/-- **`Hⁿ(K₀)` is finite dimensional over `ℚ₂`, from `kp`** (PROVED): `kp.finite` gives finite
generation of `Hⁿ(C_K)` over `ℤ₂`; finiteness passes to the base change `ℚ₂ ⊗ Hⁿ(C_K)`, which is
`Hⁿ(K₀)` by `rationalKummerHomologyIso`. -/
theorem finiteDimensional_kummerK0_of_kp
    (kp : haveI := BaseZeroLeaf.isElliptic_curveOver hE K; KummerPerfect S (curveOver ℓ K) hFull)
    (n : ℤ) :
    FiniteDimensional ℚ_[2] ((GenuineSelmerB.kummerK0 hE K S hFull).homology n) := by
  have := BaseZeroLeaf.isElliptic_curveOver hE K
  have hfin : Module.Finite ℤ_[2]
      ((RC53Assist.CentralKummer.compactKummerComplex S (curveOver ℓ K) hFull).homology n) :=
    kp.finite n
  have hbc : Module.Finite ℚ_[2]
      (TensorProduct ℤ_[2] ℚ_[2]
        ((RC53Assist.CentralKummer.compactKummerComplex S (curveOver ℓ K) hFull).homology n)) :=
    Module.Finite.base_change ℤ_[2] ℚ_[2] _
  exact @Module.Finite.equiv ℚ_[2] _ _ _ _ _ _ _ hbc
    (RC53Assist.CentralKummer.rationalKummerHomologyIso S (curveOver ℓ K) hFull
      n).toLinearEquiv.symm

end Dims

section Div

variable {ℓ : ℕ} [inst : (Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)}
  {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **Global division towers at the support of `rep`** (PROVED): the places above `2` lie in
`P_K = placesTwoN`, and `E_ℓ` has good reduction off `placesTwoN`
(`Ms4Address.goodReduction_off_pinned` at `h = 1`, `Sr = ∅`). -/
theorem hdiv_union (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) :
    CalPoint.GlobalDivisionTowers (A.P.Pk ∪ Set.range A.P.pl) (curveOver ℓ C.K) := by
  have := BaseZeroLeaf.isElliptic_curveOver inst C.K
  have h3 := Ms7Mx.E4.h3_of_levelSupport3 hls hadm
  refine CalPoint.globalDivisionTowers_of_goodReduction _ _ (fun v hv => ?_) (fun v hv => ?_)
  · left
    rw [A.P.hPk]
    refine Ms4Address.mem_placesTwoN_of_sixEll hadm.1 h3 v ?_
    have h6 : ((6 * ℓ : ℕ) : 𝓞 C.K) = 2 * ((3 * ℓ : ℕ) : 𝓞 C.K) := by push_cast; ring
    rw [h6]
    exact v.asIdeal.mul_mem_right _ hv
  · refine Ms4Address.goodReduction_off_pinned (K := C.K) hadm.1 h3 (h := 1) (Sr := ∅) v ?_
    rintro ((h1 | h1) | h1)
    · exact hv (Or.inl (A.P.hPk ▸ h1))
    · have h1' : (1 : 𝓞 C.K) ∈ v.asIdeal := by
        have := h1
        simp only [placesOf, Set.mem_ofPred_eq, Int.cast_one] at this
        exact this
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1')
    · exact h1

/-- **Some stage `t + 1` is retained** (PROVED): the retained stages are `U`-large and `U` is
finer than the cofinite filter. -/
theorem exists_succ_mem_Gs (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI) :
    ∃ t, t + 1 ∈ A.Gs := by
  have h0 : ∀ᶠ s in (U : Filter ℕ), s ≠ 0 := hU (Set.finite_singleton 0).compl_mem_cofinite
  obtain ⟨s, hs, hs0⟩ := (A.Q.hG.and h0).exists
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
  exact ⟨t, hs⟩

/-- **The stage pin determines its triple** (PROVED). -/
theorem E2AnchorPinL.triple_unique {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {cp cp' : CSTParam (Ecurve ℓ)} {emb emb' : PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ κ' : PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    (P : Ms7E9.E2AnchorPinL A cp emb κ) (P' : Ms7E9.E2AnchorPinL A cp' emb' κ') :
    cp = cp' ∧ emb = emb' ∧ κ = κ' := by
  obtain ⟨t, ht⟩ := exists_succ_mem_Gs A
  exact ⟨(P.cp_eq t ht).symm.trans (P'.cp_eq t ht), (P.emb_eq t ht).symm.trans (P'.emb_eq t ht),
    (P.κ_eq t ht).symm.trans (P'.κ_eq t ht)⟩

end Div

end ZInQ.Contrib.OneProof.Ms7Mx.RepA
