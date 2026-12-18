import Mathlib

/-!
# Avoiding summable sets on a prime progression

The pole of the von Mangoldt series in a reduced class implies divergence
of the sum of the *unweighted* prime reciprocals. Multiplying by `s - 1`
allows us to remove the logarithm by dominated convergence. In particular
we can avoid two exceptional sets after two different fixed dilations.
-/

namespace ZInQ.Manuscript.PoleS12.PrimeExtension

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- A set of positive integers of finite reciprocal mass. Zero is immaterial. -/
def Thin (S : Set ℕ) : Prop := Summable (S.indicator fun n => (n : ℝ)⁻¹)

private theorem majorant {q : ℕ} (a : ZMod q) {s : ℝ} (hs : s ∈ Set.Ioc 1 2) (n : ℕ) :
    ‖(s - 1) * (residueClass a n / (n : ℝ) ^ s)‖ ≤
      {p : ℕ | p.Prime ∧ (p : ZMod q) = a}.indicator (fun p => (p : ℝ)⁻¹) n +
        (if n.Prime then 0 else residueClass a n) / n := by
  have hd := sub_pos.mpr hs.1
  rw [Real.norm_of_nonneg (mul_nonneg hd.le (div_nonneg (residueClass_nonneg a n)
    (Real.rpow_nonneg (Nat.cast_nonneg n) s)))]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Set.indicator]
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, zero_div, add_zero]
    by_cases he : (n : ZMod q) = a
    · rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime ∧ (p : ZMod q) = a} from ⟨hp, he⟩)]
      have hr : residueClass a n = Real.log n := by
        rw [residueClass, Set.indicator_of_mem (show n ∈ {p : ℕ | (p : ZMod q) = a} from he),
          vonMangoldt_apply_prime hp]
      have hb := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (s - 1))
      rw [Real.log_rpow hpos] at hb
      rw [hr, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hpos s)]
      calc (s - 1) * Real.log n ≤ (n : ℝ) ^ (s - 1) := by linarith
        _ = (n : ℝ)⁻¹ * (n : ℝ) ^ s := by rw [Real.rpow_sub_one hpos.ne', div_eq_inv_mul]
    · simp [residueClass, Set.indicator, he]
  · rw [ite_eq_right hp, Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime ∧ (p : ZMod q) = a}
        from fun h => hp h.1), zero_add]
    refine (mul_le_of_le_one_left (div_nonneg (residueClass_nonneg a n)
      (Real.rpow_nonneg hpos.le s)) (by linarith [hs.2] : s - 1 ≤ 1)).trans ?_
    apply div_le_div_of_nonneg_left (residueClass_nonneg a n) hpos
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n : ℝ)) hs.1.le

/-- Divergence in every reduced prime progression, with no logarithmic weight. -/
theorem not_thin_primes {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Thin {p : ℕ | p.Prime ∧ (p : ZMod q) = a} := by
  intro h
  unfold Thin at h
  have ht : Tendsto (fun s : ℝ => ∑' n : ℕ, (s - 1) * (residueClass a n / (n : ℝ) ^ s))
      (𝓝[>] 1) (𝓝 0) := by
    have hz : (∑' _n : ℕ, (0 : ℝ)) = 0 := by simp
    rw [← hz]
    refine tendsto_tsum_of_dominated_convergence (h.add (summable_residueClass_non_primes_div a))
      (fun n => ?_) (Filter.eventually_of_mem (Ioc_mem_nhdsGT one_lt_two) fun _ hs => majorant a hs)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hh : ContinuousAt (fun s : ℝ => (s - 1) * (residueClass a n / (n : ℝ) ^ s)) 1 := by
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      exact (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.div
        (Real.continuousAt_const_rpow hne) (by simp [hne]))
    simpa using hh.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hl : Tendsto (fun s : ℝ => (q.totient : ℝ)⁻¹ - C * (s - 1)) (𝓝[>] 1)
      (𝓝 (q.totient : ℝ)⁻¹) := by
    have hc : ContinuousAt (fun s : ℝ => (q.totient : ℝ)⁻¹ - C * (s - 1)) 1 := by fun_prop
    simpa using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  have hpos : 0 < (q.totient : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  apply (not_le.mpr hpos)
  refine le_of_tendsto_of_tendsto hl ht ?_
  filter_upwards [Ioc_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with s hs
  rw [tsum_mul_left]
  have hbound := (div_le_iff₀ (sub_pos.mpr hs.1)).mp (sub_le_iff_le_add.mp (hC hs))
  linarith

private theorem scaled_sum {S : Set ℕ} (h : Thin S) {d : ℕ} (hd : 0 < d) :
    Summable (fun p : ℕ => (d : ℝ) * S.indicator (fun n => (n : ℝ)⁻¹) (d * p)) := by
  have hi : Function.Injective (fun p : ℕ => d * p) := fun _ _ => Nat.mul_left_cancel hd
  exact (Summable.comp_injective h hi).mul_left _

/-- A single prime in the prescribed class simultaneously avoids both
pullbacks of a thin exceptional set. -/
theorem exists_prime_avoiding {q a u v : ℕ} (hq : q ≠ 0) (ha : a.Coprime q)
    (hu : 0 < u) (hv : 0 < v) {S : Set ℕ} (h : Thin S) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ u * p ∉ S ∧ v * p ∉ S := by
  classical
  have : NeZero q := ⟨hq⟩
  by_contra! hbad
  apply not_thin_primes ((ZMod.isUnit_iff_coprime a q).mpr ha)
  let w := S.indicator (fun n => (n : ℝ)⁻¹)
  have hw : ∀ d p : ℕ, 0 ≤ (d : ℝ) * w (d * p) := fun d p =>
    mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun n _ => by positivity) _)
  have he : ∀ d p : ℕ, 0 < d → d * p ∈ S → (d : ℝ) * w (d * p) = (p : ℝ)⁻¹ := by
    intro d p hd hdp
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show w (d * p) = ((↑(d * p) : ℝ))⁻¹ from Set.indicator_of_mem hdp _, Nat.cast_mul,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]
  refine Summable.of_nonneg_of_le (Set.indicator_nonneg (fun _ _ => by positivity)) (fun p => ?_)
    ((scaled_sum h hu).add (scaled_sum h hv))
  by_cases hp : p ∈ {p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q)}
  · rw [Set.indicator_of_mem hp]
    by_cases hpu : u * p ∈ S
    · exact (he u p hu hpu).symm.le.trans (le_add_of_nonneg_right (hw v p))
    · have hpv := hbad p hp.1 ((ZMod.natCast_eq_natCast_iff _ _ _).mp hp.2) hpu
      exact (he v p hv hpv).symm.le.trans (le_add_of_nonneg_left (hw u p))
  · rw [Set.indicator_of_notMem hp]
    exact add_nonneg (hw u p) (hw v p)

end ZInQ.Manuscript.PoleS12.PrimeExtension

#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.not_thin_primes
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.exists_prime_avoiding
