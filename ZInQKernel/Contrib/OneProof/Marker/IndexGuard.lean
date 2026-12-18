import ZInQKernel.Contrib.OneProof.Marker.GuardedProduct
import ZInQKernel.Contrib.OneProof.Marker.ElevenGate
import ZInQKernel.Contrib.OneProof.Marker.DeepIndex

/-!
# A single index guard from one pole call

The index is not a scalar argument of the test. It acts only through two
rational coordinates of the point code. Its zero value is rejected.
-/

namespace ZInQ.Marker

/-- The rational test on code coordinates followed by the pole gate. -/
def indexGuard (L : ℕ) (P : Fin 5 → ℚ) : Prop := Gate (testCode L P)

/-- In the presence of pole completeness this is an exact congruence test. -/
theorem indexGuard_iff (hp : PoleCompleteness) (L : ℕ) (d : ℤ) :
    indexGuard L (iota d) ↔ d ≠ 0 ∧ deepPeriod * 11 ^ L ∣ d :=
  (show indexGuard L (iota d) ↔ 0 ≤ padicValRat 11 (Test L d) from
    ⟨gate_sound, gate_complete hp⟩).trans (test_iff L d)

/-- Soundness of the lower cutoff is unconditional. -/
theorem indexGuard_large {L : ℕ} {d : ℤ} (h : indexGuard L (iota d)) :
    (11 : ℕ) ^ L ≤ d.natAbs := test_bound (L := L) (d := d) (gate_sound h)

theorem indexGuard_spec (hp : PoleCompleteness) {N L : ℕ} (h : N ≤ 11 ^ L) :
    Guard (indexGuard L) N := by
  refine ⟨fun _ hd => h.trans (indexGuard_large hd), deepPeriod * 11 ^ L, ?_, ?_⟩
  · exact Int.add_one_le_iff.mpr (show 0 < deepPeriod * 11 ^ L from
      mul_pos deepPeriod_pos (by positivity))
  · exact fun d hne hd => (indexGuard_iff hp L d).mpr ⟨hne, hd⟩

/-- Choose the exponent so `11 ^ L` grows at most linearly in the threshold.
The coefficient in `testCode` uses its fourth power and a fixed offset. -/
theorem exists_depth (N : ℕ) (hn : 0 < N) : ∃ L : ℕ, N ≤ 11 ^ L ∧ 11 ^ L ≤ 11 * N := by
  refine ⟨Nat.log 11 N + 1, (Nat.lt_pow_succ_log_self (by decide : 1 < 11) N).le, ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')

end ZInQ.Marker

#print axioms ZInQ.Marker.indexGuard_large
#print axioms ZInQ.Marker.indexGuard_spec
#print axioms ZInQ.Marker.exists_depth
