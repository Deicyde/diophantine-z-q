import ZInQKernel.Contrib.OneProof.RC.TwistDictionary.Hecke
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_AtkinPin_Assembly
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric5.StagePrimes

/-!
# The primes of `3ℓ` divide twice the level of the newform of `E_ℓ`

For a prime `q ∣ 3ℓ` the discriminant `Δ(E_ℓ) = 2304 ℓ⁶ = 2⁸ 3² ℓ⁶` has `q`-adic valuation `2`
(`q = 3`) or `6` (`q ∣ ℓ`, `ℓ` squarefree and prime to `6`). A change of variables multiplies `Δ` by
a twelfth power, so no model of `E_ℓ` over `ℚ_q` has unit discriminant: the minimal model has bad
reduction at `q`. Good reduction away from the level of the newform
(`TwistDictionary.hasGoodReduction_of_isNewformOf`), applied to the newform of the counted tie
`AtkinPin.consumerNewformNBNC`, then gives `q ∣ N`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.H3l

open WeierstrassCurve IsDedekindDomain HeightOneSpectrum Rat.HeightOneSpectrum
  ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

section Generic

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- If `Δ(W) = ϖ ^ m * w` with `ϖ` irreducible, `w` a unit and `12 ∤ m`, the minimal model of `W`
does not have good reduction. -/
theorem not_hasGoodReduction_minimal {W : WeierstrassCurve K} {ϖ w : R} (hϖ : Irreducible ϖ)
    (hw : IsUnit w) {m : ℕ} (hm : ¬ 12 ∣ m) (hΔ : W.Δ = algebraMap R K (ϖ ^ m * w)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  have h1 := h.goodReduction
  obtain ⟨C, hC⟩ : ∃ C : VariableChange K, W.minimal R = C • W := ⟨_, rfl⟩
  have hϖv : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K ϖ) =
      WithZero.exp (-1) := by
    rw [valuation_of_algebraMap]
    exact intValuation_singleton _ hϖ.ne_zero
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)
  have hwv : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K w) = 1 := by
    rw [valuation_of_algebraMap, intValuation_eq_one_iff]
    exact IsLocalRing.notMem_maximalIdeal.mpr hw
  rw [hC, variableChange_Δ, hΔ, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hϖv, hwv,
    mul_one] at h1
  have hu0 : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) ≠ 0 := by
    simp
  rw [← WithZero.exp_log hu0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add,
    ← WithZero.exp_zero] at h1
  have h2 := WithZero.exp_injective h1
  simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_neg, mul_one] at h2
  exact hm (by omega)

end Generic

section Local

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

/-- `p = natGenerator v` is irreducible in `𝓞_v ≅ ℤ_p`. -/
theorem irreducible_natGenerator :
    Irreducible ((natGenerator v : ℤ) : v.adicCompletionIntegers ℚ) := by
  have : Fact ((primesEquiv v : ℕ)).Prime := ⟨(primesEquiv v).2⟩
  let e := (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  convert PadicInt.irreducible_p (p := (primesEquiv v : ℕ)) using 1
  simp
  rfl

/-- `Δ(E_ℓ)` over `ℚ_v` is the image of the integer `2304 ℓ⁶`. -/
theorem ecurve_baseChange_Δ (ℓ : ℕ) :
    ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).Δ =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
        ((2304 * (ℓ : ℤ) ^ 6 : ℤ) : v.adicCompletionIntegers ℚ) := by
  rw [← Wiring.EcurveZ_baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
    map_Δ, map_Δ, ModelGeneric5.EcurveZ_disc, map_intCast, eq_intCast, map_intCast]

/-- **Bad reduction at the primes of `3ℓ`.** -/
theorem not_hasGoodReduction_of_dvd {ℓ : ℕ} (hadm : Adm ℓ) (hdvd : natGenerator v ∣ 3 * ℓ) :
    ¬ (((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
  obtain ⟨hℓ0, hsq, h12⟩ := hadm
  have hq := prime_natGenerator v
  have hqZ : Prime (natGenerator v : ℤ) := Nat.prime_iff_prime_int.mp hq
  have h3ℓ : ¬ 3 ∣ ℓ := by omega
  rcases (Nat.Prime.dvd_mul hq).mp hdvd with h3 | hqℓ
  · have hq3 : natGenerator v = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
    refine not_hasGoodReduction_minimal (irreducible_natGenerator v)
      (w := ((256 * (ℓ : ℤ) ^ 6 : ℤ) : v.adicCompletionIntegers ℚ)) ?_ (m := 2) (by norm_num) ?_
    · refine (ZInQ.Literature.isUnit_intCast_iff v _).mpr ?_
      rw [hq3]
      intro h
      rcases (Int.prime_three.dvd_or_dvd h) with h | h
      · norm_num at h
      · exact h3ℓ (Int.natCast_dvd_natCast.mp (by exact_mod_cast Int.prime_three.dvd_of_dvd_pow h))
    · rw [ecurve_baseChange_Δ, hq3, ← Int.cast_pow, ← Int.cast_mul]
      congr 2
      push_cast
      ring
  · obtain ⟨t, rfl⟩ := hqℓ
    have hqt : ¬ natGenerator v ∣ t := fun ⟨s, hs⟩ =>
      hq.one_lt.ne' (Nat.isUnit_iff.mp (hsq (natGenerator v) ⟨s, by rw [hs]; ring⟩))
    have hq2 : natGenerator v ≠ 2 := by rintro h; rw [h] at h12; omega
    have hq3 : natGenerator v ≠ 3 := by rintro h; rw [h] at h3ℓ; exact h3ℓ (dvd_mul_right 3 t)
    refine not_hasGoodReduction_minimal (irreducible_natGenerator v)
      (w := ((2304 * (t : ℤ) ^ 6 : ℤ) : v.adicCompletionIntegers ℚ)) ?_ (m := 6) (by norm_num) ?_
    · refine (ZInQ.Literature.isUnit_intCast_iff v _).mpr ?_
      intro h
      rcases hqZ.dvd_or_dvd h with h | h
      · have h' : natGenerator v ∣ 2 ^ 8 * 3 ^ 2 := by exact_mod_cast h
        rcases (Nat.Prime.dvd_mul hq).mp h' with h' | h'
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h'))
        · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h'))
      · exact hqt (Int.natCast_dvd_natCast.mp (hqZ.dvd_of_dvd_pow h))
    · rw [ecurve_baseChange_Δ, ← Int.cast_pow, ← Int.cast_mul]
      congr 2
      push_cast
      ring

end Local

/-- **The primes of `3ℓ` divide `2N`** for the level `N` of the newform of `E_ℓ`, the newform
being that of the counted tie `AtkinPin.consumerNewformNBNC`. -/
theorem h3l_of_newform {ℓ : ℕ} {W : Wiring.WData ℓ} (I : Wiring.GenusOddInstanceNC W)
    [NeZero (newformLevel (Ecurve ℓ))] (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hadm : Adm ℓ) :
    ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ) := by
  intro q hq hdvd
  have hnf : PrintsAnalytic.IsNewformOf (Ecurve ℓ) (AtkinPin.consumerNewformNBNC I hM).form :=
    (@ElkikMD.curveNewform_eq_assemblyFormNB ℓ I.hE _ hM I.f I.hf).choose_spec.1
  refine Dvd.dvd.mul_left ?_ 2
  by_contra hN
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, hv⟩ := ZInQ.Literature.exists_natGenerator_eq q
  subst hv
  exact not_hasGoodReduction_of_dvd v hadm hdvd
    (TwistDictionary.hasGoodReduction_of_isNewformOf hnf v hN)

end ZInQ.Contrib.OneProof.H3l
