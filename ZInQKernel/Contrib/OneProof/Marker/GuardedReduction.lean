import ZInQKernel.Contrib.OneProof.Marker.IndexGuard
import ZInQKernel.Contrib.OneProof.Marker.GuardedValue
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.KernelHeight
import ZInQKernel.Contrib.OneProof.PoleS12.SparseDescent

/-!
# A common guard for multiplication and rational recovery

Both arithmetic uses of the fixed height inequality can instead be handled
by a single 11-adic guard and a logarithmic estimate. These are decoded
relations: in particular the quantifiers over integer indices have not
been translated into a modified rational polynomial here.
-/

namespace ZInQ.Marker

/-- The numerical coefficient and depth are selected before the pole input. -/
theorem guarded_arithmetic (hh : LogContactMin) :
    ∃ K L : ℕ, 1 ≤ K ∧ (2 * (48 * K) ^ 13 + 2 ≤ 11 ^ L) ∧
      11 ^ L ≤ 11 * (2 * (48 * K) ^ 13 + 2) ∧
      (∀ u : ℚ, u ∉ contactSet → ratHeight u ≤ (K : ℝ) *
        (1 + Real.log (contactSupport Mult.S_mul u : ℝ))) ∧
      (PoleCompleteness →
        (∀ X Y Z, GuardedProduct (indexGuard L) X Y Z ↔
          ∃ a b : ℤ, X = iota a ∧ Y = iota b ∧ Z = iota (a * b)) ∧
        (∀ t : ℚ, GuardedValue (indexGuard L) t ↔ ∃ z : ℤ, (z : ℚ) = t)) := by
  obtain ⟨C, hc⟩ := hh
  let K := max 1 ⌈C⌉₊
  have hk : 1 ≤ K := le_max_left _ _
  have hck : C ≤ (K : ℝ) := (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hlog : ∀ u : ℚ, u ∉ contactSet → ratHeight u ≤ (K : ℝ) *
      (1 + Real.log (contactSupport Mult.S_mul u : ℝ)) := by
    intro u hu
    have hm : (1 : ℝ) ≤ contactSupport Mult.S_mul u := Nat.one_le_cast.mpr (contactSupport_pos _ _)
    exact (hc u hu).trans (mul_le_mul_of_nonneg_right hck (by linarith [Real.log_nonneg hm]))
  have he : Estimate K := by
    intro u hu
    have hm : (1 : ℝ) ≤ contactSupport Mult.S_mul u := Nat.one_le_cast.mpr (contactSupport_pos _ _)
    have h₁ := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)
    refine (hlog u hu).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact le_trans (by linarith : 1 + Real.log (contactSupport Mult.S_mul u : ℝ) ≤
      (contactSupport Mult.S_mul u : ℝ)) (le_self_pow₀ hm (by decide))
  obtain ⟨L, hlo, hhi⟩ := exists_depth (2 * (48 * K) ^ 13 + 2) (by positivity)
  refine ⟨K, L, hk, hlo, hhi, hlog, fun hp => ?_⟩
  have hkl : K ≤ 11 ^ L := by
    have hpow := le_self_pow₀ (show 1 ≤ 48 * K by omega) (by decide : (13 : ℕ) ≠ 0)
    omega
  exact ⟨product_iff hk he hp (indexGuard_spec hp hlo), value_iff hlog hp (indexGuard_spec hp hkl)⟩

open Manuscript.PoleS12.PrimeExtension in
/-- The joint specialization to the sparse arithmetic obstruction. -/
theorem guarded_of_sparse (habc : BhargavaBurungale.ClassicalABC) :
    ∃ L : ℕ, SparseLayers {m | Defect m} →
      (∀ X Y Z, GuardedProduct (indexGuard L) X Y Z ↔
        ∃ a b : ℤ, X = iota a ∧ Y = iota b ∧ Z = iota (a * b)) ∧
      (∀ t : ℚ, GuardedValue (indexGuard L) t ↔ ∃ z : ℤ, (z : ℚ) = t) := by
  obtain ⟨_, L, _, _, _, _, h⟩ := guarded_arithmetic
    (BhargavaBurungale.logContactMin_of_classicalABC habc)
  exact ⟨L, fun hs => h (pole_of_sparse_defect hs)⟩

end ZInQ.Marker

#print axioms ZInQ.Marker.guarded_arithmetic
#print axioms ZInQ.Marker.guarded_of_sparse
