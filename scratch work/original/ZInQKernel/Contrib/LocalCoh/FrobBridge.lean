import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.LocalPrints
import ZInQKernel.Contrib.OneProof.RC.Local.TamePlaceBridge
import ZInQKernel.Contrib.TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import ZInQKernel.Contrib.TauCeti.RingTheory.Valuation.RootMonic

/-!
# An arithmetic Frobenius in Disk's sense is a Tau Ceti Frobenius lift (lane C, R4/R5 support)

Disk's prints quantify over every `σ ∈ G_{K_v}` with `IsArithFrobenius σ q` (`σ x ≡ x^q` modulo
the maximal ideal on integral elements of `K̄_v`, `q = |𝓞_K/v|`). The converse of lane c-B's
`isArithFrobenius_of_isArithFrobeniusLift`:

* `valuation_le_one_of_pow_eq_one` (PROVED): roots of unity are integral;
* `eq_of_pow_eq_one_of_valuation_sub_lt_one` (PROVED): two `M`-th roots of unity congruent modulo
  the maximal ideal are equal when `M` is a unit (`M = Σ_{k<M} (1 − ζ^k)` for `ζ ≠ 1`);
* `valuation_lt_one_of_maxIdealV` (PROVED): `MaxIdealV d` gives `v̄(d) < 1`;
* **`isArithFrobeniusLift_of_isArithFrobenius`** (PROVED): `IsArithFrobenius σ |𝓞_K/v|` implies
  `TauCeti.IsArithFrobeniusLift K_v σ` (Tau Ceti's `isArithFrobeniusLift_iff`: `σ x = x^q` on the
  `x` with `x^{q^f} = x`, all `0` or roots of unity of order `q^f − 1`, a unit).

The valuation on `K̄_v` is Tau Ceti's `algebraicExtensionValuativeRel` (as in lane c-B's
`FrobArith`). Kinds: PROVED. No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open NumberField IsDedekindDomain Polynomial ValuativeRel TauCeti
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (IsArithFrobenius IntegralV MaxIdealV)

section RootsOfUnity

variable {Ω : Type*} [Field Ω] [ValuativeRel Ω]

/-- A root of `X^M − 1` has valuation at most one. PROVED. -/
theorem valuation_le_one_of_pow_eq_one {z : Ω} {M : ℕ} (hM : M ≠ 0) (hz : z ^ M = 1) :
    valuation Ω z ≤ 1 := by
  refine (valuation Ω).le_one_of_root_monic (p := X ^ M - C 1) (monic_X_pow_sub_C 1 hM)
    (fun i hi => ?_) (by simp [hz])
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp

/-- **Roots of unity of unit order congruent modulo the maximal ideal are equal.** PROVED. -/
theorem eq_of_pow_eq_one_of_valuation_sub_lt_one {y z : Ω} {M : ℕ} (hM : M ≠ 0)
    (hMv : ¬ valuation Ω (M : Ω) < 1) (hy : y ^ M = 1) (hz : z ^ M = 1)
    (hyz : valuation Ω (y - z) < 1) : y = z := by
  by_contra hne
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hM] at hz
    exact zero_ne_one hz
  set ζ := y / z with hζdef
  have hζ : ζ ^ M = 1 := by rw [hζdef, div_pow, hy, hz, div_one]
  have hζ1 : ζ ≠ 1 := fun h => hne ((div_eq_one_iff_eq hz0).mp h)
  have hzinv : valuation Ω z⁻¹ ≤ 1 :=
    valuation_le_one_of_pow_eq_one hM (by rw [inv_pow, hz, inv_one])
  have h1 : valuation Ω (ζ - 1) < 1 := by
    have e : ζ - 1 = (y - z) * z⁻¹ := by
      rw [hζdef, sub_mul, mul_inv_cancel₀ hz0, div_eq_mul_inv]
    rw [e, map_mul]
    calc valuation Ω (y - z) * valuation Ω z⁻¹ ≤ valuation Ω (y - z) * 1 :=
          mul_le_mul' le_rfl hzinv
      _ < 1 := by rw [mul_one]; exact hyz
  have hζle : ∀ j, valuation Ω (ζ ^ j) ≤ 1 := fun j =>
    valuation_le_one_of_pow_eq_one hM (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow])
  have hk : ∀ k, valuation Ω (ζ ^ k - 1) < 1 := fun k => by
    rw [← geom_sum_mul, map_mul]
    have hs : valuation Ω (∑ i ∈ Finset.range k, ζ ^ i) ≤ 1 :=
      (valuation Ω).map_sum_le (fun i _ => hζle i)
    calc valuation Ω (∑ i ∈ Finset.range k, ζ ^ i) * valuation Ω (ζ - 1) ≤
          1 * valuation Ω (ζ - 1) := mul_le_mul' hs le_rfl
      _ < 1 := by rw [one_mul]; exact h1
  have hsum : ∑ i ∈ Finset.range M, ζ ^ i = 0 := by
    have h := geom_sum_mul ζ M
    rw [hζ, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ1)
  have hMeq : (M : Ω) = ∑ i ∈ Finset.range M, (1 - ζ ^ i) := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_range, nsmul_one]
  apply hMv
  rw [hMeq]
  refine (valuation Ω).map_sum_lt one_ne_zero (fun i _ => ?_)
  rw [← Valuation.map_neg, neg_sub]
  exact hk i

end RootsOfUnity

section Kv

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem valued_le_iff_vle' (a b : v.adicCompletion K) :
    Valued.v a ≤ Valued.v b ↔ a ≤ᵥ b :=
  (Valuation.Compatible.vle_iff_le
    (v := (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))) a b).symm

variable [ValuativeRel (AlgebraicClosure (v.adicCompletion K))]
  [ValuativeExtension (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))]

theorem valuation_algebraMap_lt_one_of_valued {a : v.adicCompletion K} (ha : Valued.v a < 1) :
    valuation (AlgebraicClosure (v.adicCompletion K))
      (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) a) < 1 := by
  have h : ¬ (1 : v.adicCompletion K) ≤ᵥ a := by
    rw [← valued_le_iff_vle', map_one, not_le]
    exact ha
  rw [← ValuativeExtension.vle_iff_vle (B := AlgebraicClosure (v.adicCompletion K)), map_one,
    (valuation _).vle_iff_le, map_one, not_le] at h
  exact h

theorem valuation_algebraMap_le_one_of_valued {a : v.adicCompletion K} (ha : Valued.v a ≤ 1) :
    valuation (AlgebraicClosure (v.adicCompletion K))
      (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) a) ≤ 1 := by
  have h : a ≤ᵥ 1 := (valued_le_iff_vle' v a 1).mp (by simpa using ha)
  rw [← ValuativeExtension.vle_iff_vle (B := AlgebraicClosure (v.adicCompletion K)), map_one,
    (valuation _).vle_iff_le, map_one] at h
  exact h

/-- **`MaxIdealV d` gives `v̄(d) < 1`.** PROVED. -/
theorem valuation_lt_one_of_maxIdealV {d : AlgebraicClosure (v.adicCompletion K)}
    (hd : MaxIdealV d) : valuation (AlgebraicClosure (v.adicCompletion K)) d < 1 := by
  obtain ⟨p, hpm, hpc, hpd⟩ := hd
  by_contra hge
  rw [not_lt] at hge
  set w := valuation (AlgebraicClosure (v.adicCompletion K)) with hw
  have hd0 : w d ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hge)
  have h0 : aeval d p = 0 := hpd
  rw [hpm.as_sum] at h0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h0
  have hlt : w (∑ i ∈ Finset.range p.natDegree,
      algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) (p.coeff i) * d ^ i) <
        w d ^ p.natDegree := by
    refine w.map_sum_lt (pow_ne_zero _ hd0) (fun i hi => ?_)
    rw [map_mul, map_pow]
    have hc := valuation_algebraMap_lt_one_of_valued v (hpc i (Finset.mem_range.mp hi))
    calc _ < 1 * w d ^ i := by
          refine lt_of_le_of_ne (mul_le_mul' hc.le le_rfl) (fun hEq => ?_)
          exact (ne_of_lt hc) (mul_right_cancel₀ (pow_ne_zero _ hd0) hEq)
      _ ≤ w d ^ p.natDegree := by
        rw [one_mul]
        exact pow_le_pow_right₀ hge (Finset.mem_range.mp hi).le
  have e := eq_neg_of_add_eq_zero_left h0
  have := congrArg w e
  rw [Valuation.map_neg, map_pow] at this
  rw [← this] at hlt
  exact lt_irrefl _ hlt

end Kv

section Bridge

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- **An arithmetic Frobenius in Disk's sense is a Tau Ceti arithmetic Frobenius lift.** PROVED. -/
theorem isArithFrobeniusLift_of_isArithFrobenius
    {σ : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
      AlgebraicClosure (v.adicCompletion K)}
    (hσ : IsArithFrobenius σ (Nat.card (𝓞 K ⧸ v.asIdeal))) :
    IsArithFrobeniusLift (v.adicCompletion K) σ := by
  let _ : ValuativeRel (AlgebraicClosure (v.adicCompletion K)) :=
    algebraicExtensionValuativeRel (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
  have : ValuativeExtension (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
    algebraicExtension_valuativeExtension (v.adicCompletion K)
      (AlgebraicClosure (v.adicCompletion K))
  rw [← ZInQ.Manuscript.RC.Local.natCard_residueField_adicCompletion] at hσ
  refine isArithFrobeniusLift_iff.mpr ?_
  intro x f hf hx
  set q := Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion K)).integer)
    with hqdef
  have hq1 : 1 < q := Finite.one_lt_card
  have hN1 : 1 < q ^ f := Nat.one_lt_pow hf hq1
  set M := q ^ f - 1 with hMdef
  have hM : M ≠ 0 := by omega
  have hNM : q ^ f = M + 1 := by omega
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, zero_pow (by omega : q ≠ 0)]
  have hxM : x ^ M = 1 := by
    have h := hx
    rw [hNM, pow_succ] at h
    exact mul_left_cancel₀ hx0 (by rw [mul_comm, h, mul_one])
  have hyM : (σ x) ^ M = 1 := by rw [← map_pow, hxM, map_one]
  have hzM : (x ^ q) ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hxM, one_pow]
  have hint : IntegralV x := by
    refine ⟨X ^ M - C 1, monic_X_pow_sub_C 1 hM, fun j => ?_, by simp [hxM]⟩
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp
  have hyz := valuation_lt_one_of_maxIdealV v (hσ x hint)
  have hMv : ¬ valuation (AlgebraicClosure (v.adicCompletion K)) (M : AlgebraicClosure _) < 1 := by
    intro hlt
    -- `M ≡ -1` in the residue field, so `M` is a unit of `𝒪[K_v]`
    have _ : Fintype (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) :=
      Fintype.ofFinite _
    have hq0 : ((q : ℕ) : IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) = 0 := by
      rw [hqdef, Nat.card_eq_fintype_card]
      exact FiniteField.cast_card_eq_zero _
    have hres : IsLocalRing.residue _ ((M : ℕ) : ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) ≠ 0 := by
      rw [map_natCast, hMdef, Nat.cast_sub hN1.le, Nat.cast_pow, hq0, zero_pow hf, Nat.cast_one,
        zero_sub, neg_ne_zero]
      exact one_ne_zero
    have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres
    have hv1 := ((Valuation.integer.integers (valuation (v.adicCompletion K))).isUnit_iff_valuation_eq_one).mp hunit
    rw [map_natCast] at hv1
    have h1 : (1 : v.adicCompletion K) ≤ᵥ (M : v.adicCompletion K) := by
      rw [(valuation _).vle_iff_le, map_one, hv1]
    rw [← ValuativeExtension.vle_iff_vle (B := AlgebraicClosure (v.adicCompletion K)), map_one,
      map_natCast, (valuation _).vle_iff_le, map_one] at h1
    exact absurd hlt (not_lt.mpr h1)
  exact eq_of_pow_eq_one_of_valuation_sub_lt_one hM hMv hyM hzM hyz

end Bridge

end ZInQ.Contrib.LocalCoh
