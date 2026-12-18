import ZInQKernel.Contrib.OneProof.Marker.GuardedProduct
import ZInQKernel.Contrib.OneProof.Marker.ShiftMultiples
import ZInQKernel.Assembly.Top

/-!
# Exact arithmetic with a guarded shift

Keep the original precision relation and the six local tests. One extra
condition on the shift code absorbs the unknown coefficient of a
logarithmic height bound. The statements are about the arithmetic
relations, not the compilation of a modified library of templates.
-/

namespace ZInQ.Marker
open Assembly Compiler.Precision

/-- At a sufficiently large shift, the old precision bound is sufficient. -/
theorem height_of_large_shift {K : ℕ}
    (he : ∀ u : ℚ, u ∉ contactSet → ratHeight u ≤ (K : ℝ) *
      (1 + Real.log (contactSupport Mult.S_mul u : ℝ)))
    {n κ : ℤ} {t : ℚ} (hn : n ∉ contacts) (hκ : K ≤ κ.natAbs) (ht : Assembly.Test n κ t) :
    ratHeight t ≤ (bound n κ : ℝ) := by
  let E := (κ * sixF n).natAbs
  have hf : sixF n ≠ 0 := mt (sixF_eq_zero_iff n).mp hn
  have he0 : 0 < E := Int.natAbs_pos.mpr (mul_ne_zero ht.1 hf)
  have hke : K ≤ E := hκ.trans (by
    unfold E
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hf))
  have hme : contactSupport Mult.S_mul t ≤ E := Nat.le_of_dvd he0
    ((contactSupport_dvd_of_subset Mult.heightPrimes_subset_S_mul t).trans (test_dvd ht))
  have hm : (0 : ℝ) < contactSupport Mult.S_mul t := by exact_mod_cast contactSupport_pos _ _
  have hlog : 1 + Real.log (contactSupport Mult.S_mul t : ℝ) ≤ (E : ℝ) := by
    exact le_trans (by linarith [Real.log_le_sub_one_of_pos hm] :
      1 + Real.log (contactSupport Mult.S_mul t : ℝ) ≤ contactSupport Mult.S_mul t)
      (by exact_mod_cast hme)
  have he1 : (1 : ℝ) ≤ E := by exact_mod_cast he0
  calc
    ratHeight t ≤ _ := he t ht.2.1
    _ ≤ (K : ℝ) * E := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ (E : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hke) (by positivity)
    _ ≤ (E : ℝ) ^ 24 := pow_le_pow_right₀ he1 (by decide)
    _ ≤ (bound n κ : ℝ) := by
      rw [bound, Nat.cast_mul, Nat.cast_pow]
      exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr A0_pos)

/-- The decoded form of the original precision and real-window checks. -/
def Window (n κ : ℤ) (t : ℚ) : Prop := ∃ a l : ℤ,
  acceptsInt n κ a l (n * a) ∧ |t - rRatio a (n * a)| < epsIdx l

private theorem window_self {n κ : ℤ} (hn : n ∉ contacts) (hk : κ ≠ 0) : Window n κ n := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by decide)
  let B := bound n κ
  have h4 : (0 : ℝ) < 4 ^ B := by positivity
  obtain ⟨l, hl, hεl⟩ := exists_epsIdx_lt (θ := ((4 : ℝ) ^ B)⁻¹ / 4) (by positivity)
  have hladm : Admissible (l : ℤ) := admissible_of_ne_zero (by omega)
  have hε : (0 : ℝ) < epsIdx l := by exact_mod_cast epsIdx_pos hladm
  obtain ⟨a, ha, hr⟩ := exists_rRatio_close hn0 hε
  have hclose : |rRatio a (n * a) - n| < epsIdx l := by exact_mod_cast hr
  have hprec : 4 * epsIdx l * 4 ^ B < 1 := by
    have : 4 * (epsIdx l : ℝ) * 4 ^ B < 1 := by
      calc 4 * (epsIdx l : ℝ) * 4 ^ B < 4 * (((4 : ℝ) ^ B)⁻¹ / 4) * 4 ^ B := by gcongr
           _ = 1 := by field_simp
    exact_mod_cast this
  exact ⟨a, l, ⟨⟨hn, hk, by omega, by omega, rfl⟩,
    ⟨hladm, admissible_of_ne_zero (by omega), admissible_of_ne_zero (mul_ne_zero hn0 (by omega))⟩,
    hclose, hprec⟩, by rw [abs_sub_comm]; exact hclose⟩

/-- The decoded ordinary-value test with a single extra guard on the shift. -/
def GuardedValue (G : (Fin 5 → ℚ) → Prop) (t : ℚ) : Prop :=
  t ∈ contactSet ∨ ∃ n κ : ℤ, G (iota κ) ∧ Assembly.Test n κ t ∧ Window n κ t

/-- The same precision relation recovers precisely the cast integers once
the allowed shifts contain all positive multiples of a sufficiently large index. -/
theorem value_iff {K : ℕ}
    (he : ∀ u : ℚ, u ∉ contactSet → ratHeight u ≤ (K : ℝ) *
      (1 + Real.log (contactSupport Mult.S_mul u : ℝ))) (hp : PoleCompleteness)
    {G : (Fin 5 → ℚ) → Prop} (hg : Guard G K) (t : ℚ) :
    GuardedValue G t ↔ ∃ z : ℤ, (z : ℚ) = t := by
  constructor
  · rintro (ht | ⟨n, κ, hG, ht, a, l, ha, hw⟩)
    · obtain ⟨z, hz, -⟩ := contactSet_int ht
      exact ⟨z, hz⟩
    have hb := height_of_large_shift he ha.1.1 (hg.large κ hG) ht
    have hc : |(t : ℝ) - n| < Real.exp (-(bound n κ : ℝ)) :=
      abs_sub_lt_exp_of_tests ha.2.2.1 ha.2.2.2 hw
    exact ⟨n, (eq_int_of_real_abs_sub_lt_exp_neg_of_height_le t n _
      ((ratHeight_eq_rationalLogHeight t).symm ▸ hb) hc).symm⟩
  · rintro ⟨n, rfl⟩
    by_cases hn : (n : ℚ) ∈ contactSet
    · exact Or.inl hn
    obtain ⟨r, hr, htest⟩ := local_test_multiples hp n hn
    obtain ⟨s, hs, hguard⟩ := hg.multiples
    have hpos : 0 < r * s := mul_pos (by omega) (by omega)
    exact Or.inr ⟨n, r * s, hguard _ hpos.ne' (dvd_mul_left _ _),
      htest _ (by omega) (dvd_mul_right _ _), window_self ((cast_mem_contactSet_iff _).not.mp hn) hpos.ne'⟩

end ZInQ.Marker

#print axioms ZInQ.Marker.height_of_large_shift
#print axioms ZInQ.Marker.value_iff
