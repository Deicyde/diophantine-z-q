import ZInQKernel.Contrib.OneProof.Marker.GatePolynomial
import ZInQKernel.Contrib.OneProof.Marker.OffsetValue
import ZInQKernel.Contrib.OneProof.Marker.GuardedReduction

/-!
# The polynomial guard in both arithmetic relations

The same fourteen-witness guard suffices in both places. Only the guard is
compiled here. The arithmetic relations around it are still decoded.
-/

namespace ZInQ.Marker

theorem scale_eq (L : ℕ) : scale L = (11 * 11 ^ L) ^ 4 := by
  rw [scale, deepOffset_eq_one, mul_comm 4, pow_mul, pow_add, pow_one]

theorem scale_bound {N L : ℕ} (h : 11 ^ L ≤ 11 * N) : scale L ≤ (121 * N) ^ 4 := by
  rw [scale_eq]
  apply Nat.pow_le_pow_left
  exact (Nat.mul_le_mul_left 11 h).trans_eq (by rw [← mul_assoc]; rfl)

/-- At an actual point code the guard enforces this exact progression. -/
theorem gateTemplate_exact (hp : PoleCompleteness) (L : ℕ) (d : ℤ) :
    (gateTemplate L).Rel (iota d) ↔ d ≠ 0 ∧ 5 * 11 ^ L ∣ d := by
  rw [gateTemplate_iota hp, deepPeriod_eq_five]

/-- The literal scale grows polynomially in the logarithmic height
coefficient. The same polynomial guard works in both decoded relations. -/
theorem guarded_projection (hh : LogContactMin) :
    ∃ K L : ℕ, 1 ≤ K ∧ (∀ u : ℚ, u ∉ contactSet → ratHeight u ≤ (K : ℝ) *
        (1 + Real.log (contactSupport Mult.S_mul u : ℝ))) ∧
      scale L ≤ (121 * (2 * (48 * K) ^ 13 + 2)) ^ 4 ∧
      (gateTemplate L).WF ∧ (gateTemplate L).witnesses = 14 ∧
      (PoleCompleteness →
        (∀ X Y Z, GuardedProduct (gateTemplate L).Rel X Y Z ↔
          ∃ a b : ℤ, X = iota a ∧ Y = iota b ∧ Z = iota (a * b)) ∧
        (∀ t : ℚ, GuardedValue (gateTemplate L).Rel t ↔ ∃ z : ℤ, (z : ℚ) = t)) := by
  obtain ⟨K, L, hk, _, hhi, hlog, h⟩ := guarded_arithmetic hh
  have he : (gateTemplate L).Rel = indexGuard L := funext fun P => propext (gateTemplate_iff L P)
  exact ⟨K, L, hk, hlog, scale_bound hhi, gateTemplate_wf L, rfl, by rw [he]; exact h⟩

end ZInQ.Marker

#print axioms ZInQ.Marker.gateTemplate_exact
#print axioms ZInQ.Marker.guarded_projection
