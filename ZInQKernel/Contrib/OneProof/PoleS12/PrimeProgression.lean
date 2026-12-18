import ZInQKernel.Contrib.OneProof.PoleS12.PrimeExtension
import ZInQKernel.Contrib.OneProof.PoleS12.PrimeMass
import ZInQKernel.Contrib.OneProof.PoleCompletenessFromRCGenuine

/-!
# A progression of simultaneous two-Selmer witnesses

Once the two matrices have been realized, a single reduced prime progression
allows one more prime on both supports, without changing either Selmer count
or the distinguished class. This extension may be repeated. In particular,
the two parameters can simultaneously avoid sets of finite reciprocal mass,
even if that finiteness is known only separately on the relevant layers.
-/

namespace ZInQ.Manuscript.PoleS12.PrimeExtension

open Finset ZInQ.Manuscript.PoleRC

/-- Fix the two base parameters, including the original matrix information
needed for further extensions. -/
structure Pair (β θ n : ℕ) : Prop where
  pos : 0 < n
  sf : Squarefree (n * θ)
  mod12 : n % 12 = 11
  dvd : β ∣ n
  first : MatrixConditions n β
  second : MatrixConditions (n * θ) β
  theta : θ % 24 = 1
  beta : β % 24 = 17

variable {β θ n : ℕ}

theorem Pair.second_mod (h : Pair β θ n) : n * θ % 12 = 11 := by
  have ht := h.theta
  rw [Nat.mul_mod, h.mod12, show θ % 12 = 1 by omega]

/-- The two classes and exact Selmer counts, for any pair in the construction. -/
theorem Pair.count (h : Pair β θ n) :
    ((SelM n).ncard = 8 ∧ ((β : ℤ), 1) ∈ SelM n) ∧
    ((SelM (n * θ)).ncard = 8 ∧ ((β : ℤ), 1) ∈ SelM (n * θ)) := by
  have hb := h.beta
  have hb8 : β % 8 = 1 := by omega
  exact ⟨dimThreeCount _ _ h.pos (Squarefree.of_mul_left h.sf) h.mod12 h.dvd hb8 h.first,
    dimThreeCount _ _ (Nat.pos_of_ne_zero h.sf.ne_zero) h.sf h.second_mod
      (h.dvd.mul_right θ) hb8 h.second⟩

private theorem attach_class {m r : ℕ} (hm : m % 12 = 11) :
    ∃ a : ℕ, a.Coprime (12 * m) ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD 12 * m] →
      p % 12 = 1 ∧ ¬ p ∣ m ∧ ∀ i ∈ m.primeFactors, lsym (p : ℤ) i = if i = r then 1 else 0 := by
  have hQ : ∀ i ∈ m.primeFactors, Odd3 i := fun _ hi => odd3_of_dvd (by omega) (by omega) hi
  obtain ⟨a, ha, h1, hf, hs⟩ := exists_prime_lsym 1 (by decide) m.primeFactors hQ
    (fun i => if i = r then 1 else 0) m.primeFactors
  have hc : a.Coprime (12 * m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, (show a ≡ 1 [MOD 12] from h1).gcd_eq]; decide
    · exact ha.coprime_iff_not_dvd.mpr fun had => hf (Nat.mem_primeFactors.mpr ⟨ha, had, by omega⟩)
  refine ⟨a, hc, fun p hp hpa => ⟨?_, ?_, fun i hi => ?_⟩⟩
  · exact (Nat.ModEq.of_dvd (dvd_mul_right 12 m) hpa).trans (show a ≡ 1 [MOD 12] from h1)
  · have hcp : p.Coprime (12 * m) := by rw [Nat.Coprime, hpa.gcd_eq]; exact hc
    exact hp.coprime_iff_not_dvd.mp (hcp.of_dvd_right (dvd_mul_left m 12))
  · have hi' := (Nat.mem_primeFactors.mp hi).2.1
    exact (lsym_congr_nat ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.of_dvd (hi'.trans (dvd_mul_left m 12)) hpa))).trans (hs i hi)

private theorem card_step {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hf : ¬ p ∣ m) :
    (m * p).primeFactors.card = m.primeFactors.card + 1 := by
  rw [Nat.primeFactors_mul hm hp.ne_zero, hp.primeFactors, union_comm, singleton_union,
    card_insert_of_notMem (fun h => hf (Nat.mem_primeFactors.mp h).2.1)]

/-- Every prime of one reduced class, modulo exactly `12 n θ`, works for
both curves. It adds one prime factor to each parameter. -/
theorem Pair.progression (h : Pair β θ n) :
    ∃ a : ℕ, a.Coprime (12 * (n * θ)) ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD 12 * (n * θ)] →
      Pair β θ (n * p) ∧ (n * p).primeFactors.card = n.primeFactors.card + 1 ∧
        (n * θ * p).primeFactors.card = (n * θ).primeFactors.card + 1 := by
  obtain ⟨r, hr, hrb⟩ := exists_anchor h.first
  have hsub := Nat.primeFactors_mono (dvd_mul_right n θ) h.sf.ne_zero
  obtain ⟨a, ha, hclass⟩ := attach_class (r := r) h.second_mod
  refine ⟨a, ha, fun p hp hpa => ?_⟩
  obtain ⟨hp1, hf, hs⟩ := hclass p hp hpa
  have hfn : ¬ p ∣ n := fun hd => hf (hd.trans (dvd_mul_right n θ))
  refine ⟨⟨Nat.mul_pos h.pos hp.pos, ?_, ?_, h.dvd.mul_right p, ?_, ?_, h.theta, h.beta⟩,
    card_step h.pos.ne' hp hfn, card_step h.sf.ne_zero hp hf⟩
  · rw [mul_right_comm]
    exact Nat.squarefree_mul_iff.mpr ⟨(hp.coprime_iff_not_dvd.mpr hf).symm, h.sf, hp.squarefree⟩
  · rw [Nat.mul_mod, h.mod12, hp1]
  · exact matrixConditions_mul_prime h.first h.mod12 h.dvd hr hrb hp hp1 hfn
      (fun i hi => hs i (hsub hi))
  · rw [mul_right_comm]
    exact matrixConditions_mul_prime h.second h.second_mod (h.dvd.mul_right θ) (hsub hr) hrb hp hp1 hf hs

/-- Iterate the extension without changing the input squareclasses. -/
theorem Pair.iterate (h : Pair β θ n) (t : ℕ) :
    ∃ m : ℕ, Pair β θ m ∧ m.primeFactors.card = n.primeFactors.card + t ∧
      (m * θ).primeFactors.card = (n * θ).primeFactors.card + t := by
  induction t with
  | zero => exact ⟨n, h, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨m, hm, h1, h2⟩ := ih
    obtain ⟨a, ha, hc⟩ := hm.progression
    obtain ⟨p, _, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq 0
      (mul_ne_zero (by decide : (12 : ℕ) ≠ 0) hm.sf.ne_zero) ha
    obtain ⟨hp', hi, hj⟩ := hc p hp hpa
    exact ⟨m * p, hp', by rw [hi, h1, Nat.add_assoc], by rw [mul_right_comm, hj, h2, Nat.add_assoc]⟩

/-- Restrict the exceptions to parameters with exactly `k` prime factors. -/
def layer (S : Set ℕ) (k : ℕ) : Set ℕ := {m | m ∈ S ∧ m.primeFactors.card = k}

theorem Thin.union {S T : Set ℕ} (hS : Thin S) (hT : Thin T) : Thin (S ∪ T) := by
  have h0 : ∀ m : ℕ, 0 ≤ (m : ℝ)⁻¹ := fun _ => by positivity
  refine Summable.of_nonneg_of_le (Set.indicator_nonneg (fun m _ => h0 m)) (fun m => ?_)
    (Summable.add hS hT)
  by_cases hs : m ∈ S <;> by_cases ht : m ∈ T <;> simp [Set.indicator, hs, ht, h0]

/-- The two exceptional layers may be different. One progression suffices
for avoiding them both, with the same β and θ as before. -/
theorem Pair.avoid (h : Pair β θ n) {S : Set ℕ}
    (hu : Thin (layer S (n.primeFactors.card + 1)))
    (hv : Thin (layer S ((n * θ).primeFactors.card + 1))) :
    ∃ m : ℕ, Pair β θ m ∧ m ∉ S ∧ m * θ ∉ S := by
  obtain ⟨a, ha, hc⟩ := h.progression
  obtain ⟨p, hp, hpa, h1, h2⟩ := exists_prime_avoiding
    (mul_ne_zero (by decide : (12 : ℕ) ≠ 0) h.sf.ne_zero) ha h.pos
    (Nat.pos_of_ne_zero h.sf.ne_zero) (hu.union hv)
  obtain ⟨hm, hi, hj⟩ := hc p hp hpa
  refine ⟨n * p, hm, fun he => h1 (Or.inl ⟨he, hi⟩), ?_⟩
  rw [mul_right_comm]
  exact fun he => h2 (Or.inr ⟨he, hj⟩)

end ZInQ.Manuscript.PoleS12.PrimeExtension

#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.Pair.progression
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.Pair.iterate
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.Pair.avoid
