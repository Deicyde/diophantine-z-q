import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The 2-adic size of the disk bound

Manuscript `diophantine_zq.tex`, (5.7c) and (B) (tex 5326–5342): the bound on the stage
comparison is `d_s = r (r + 1 − a_r)` with `r` odd; the trace bounds of the moving primes give
`2^(c+1) ∤ 1 − a_r + r`, so `d_s` divides `2^c` in `ℤ₂`, uniformly in `s`.

* `intCast_dvd_two_pow_of_not_dvd` (PROVED): if `2^(c+1) ∤ m` then `m ∣ 2^c` in `ℤ₂`.
* `isUnit_intCast_of_odd` (PROVED): odd integers are units of `ℤ₂`.
* **`diskBound_pow_dvd`** (PROVED): `((r (r + 1 − a))²)^10 ∣ 2^(20 c)` in `ℤ₂`.

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

/-- **Odd integers are units of `ℤ₂`.** PROVED. -/
theorem isUnit_intCast_of_odd {u : ℤ} (hu : Odd u) : IsUnit (u : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
  rcases hu with ⟨k, rfl⟩
  refine ⟨1, -k, ?_⟩
  push_cast
  ring

/-- **If `2^(c+1) ∤ m`, then `m ∣ 2^c` in `ℤ₂`.** PROVED. -/
theorem intCast_dvd_two_pow_of_not_dvd {m : ℤ} {c : ℕ} (h : ¬ (2 : ℤ) ^ (c + 1) ∣ m) :
    (m : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ c := by
  induction c generalizing m with
  | zero =>
    have hne : ¬ Even m := by
      rw [even_iff_two_dvd]
      simpa using h
    exact (isUnit_intCast_of_odd (Int.not_even_iff_odd.mp hne)).dvd
  | succ c ih =>
    by_cases hodd : Odd m
    · exact (isUnit_intCast_of_odd hodd).dvd
    · obtain ⟨m', rfl⟩ := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hodd)
      have h' : ¬ (2 : ℤ) ^ (c + 1) ∣ m' := by
        intro hd
        apply h
        rw [pow_succ']
        exact mul_dvd_mul_left 2 hd
      obtain ⟨w, hw⟩ := ih h'
      refine ⟨w, ?_⟩
      push_cast
      rw [pow_succ', hw]
      ring

/-- **The disk bound is uniformly small**: for `r` odd and `2^(c+1) ∤ 1 − a + r`,
`((r (r + 1 − a))²)^10 ∣ 2^(20 c)` in `ℤ₂`. PROVED. -/
theorem diskBound_pow_dvd {r a : ℤ} {c : ℕ} (hr : Odd r) (h : ¬ (2 : ℤ) ^ (c + 1) ∣ 1 - a + r) :
    (((r : ℤ_[2]) * ((r : ℤ_[2]) + 1 - (a : ℤ_[2]))) *
        ((r : ℤ_[2]) * ((r : ℤ_[2]) + 1 - (a : ℤ_[2])))) ^ 10 ∣ (2 : ℤ_[2]) ^ (20 * c) := by
  have h1 : ((r : ℤ_[2]) + 1 - (a : ℤ_[2])) ∣ (2 : ℤ_[2]) ^ c := by
    have := intCast_dvd_two_pow_of_not_dvd h
    have e : ((1 - a + r : ℤ) : ℤ_[2]) = (r : ℤ_[2]) + 1 - (a : ℤ_[2]) := by push_cast; ring
    rwa [e] at this
  have h2 : (r : ℤ_[2]) * ((r : ℤ_[2]) + 1 - (a : ℤ_[2])) ∣ (2 : ℤ_[2]) ^ c := by
    obtain ⟨w, hw⟩ := (isUnit_intCast_of_odd hr).exists_right_inv
    obtain ⟨k, hk⟩ := h1
    exact ⟨w * k, by rw [hk]; linear_combination (-(↑r + 1 - ↑a) * k) * hw⟩
  have h3 := pow_dvd_pow_of_dvd (mul_dvd_mul h2 h2) 10
  rwa [← pow_add, ← pow_mul, show (c + c) * 10 = 20 * c by ring] at h3

end ZInQ.Contrib.OneProof.Ms3StageInverse
