import ZInQKernel.Contrib.OneProof.BhargavaBurungale.ABCHeight
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.ContactHeight
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.RatABCPrimitive
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.LogHeight

namespace ZInQ.BhargavaBurungale

private def contactBudget (S : Finset ℕ) : ℕ :=
  30 ^ 2 * 3907 ^ 2 * 15884400 * S.prod id

private theorem contactTriple_of_rational {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℚ} (hu : u ∉ contactSet) : Nonempty (ContactTriple S u (contactBudget S)) := by
  let a := u.num
  let b : ℤ := u.den
  let Δ := (quadratic a b).natAbs
  let f := (firstCubic a b).natAbs
  let k := (secondCubic a b).natAbs
  let X := 243 * f ^ 2
  let Y := 100 * k ^ 2
  let g := X.gcd Y
  let x := X / g
  let y := Y / g
  let z := (X + Y) / g
  have hDelta : ContactHeight.delta a b = quadratic a b := ContactHeight.delta_eq_sum_sq a b
  have hN : contactNumerators u = f * k := by
    simpa only [firstCubic, secondCubic, Int.natAbs_mul, a, b, f, k] using
      ContactHeight.contactNumerators_eq_natAbs u
  have hfk : f * k ≠ 0 := hN ▸ contactNumerators_ne_zero hu
  have hf : 0 < f := Nat.pos_of_ne_zero (left_ne_zero_of_mul hfk)
  have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hfk)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hident : X + Y = Δ ^ 3 := (sixContact_identity_nat a b).symm
  obtain ⟨-, hx, hy, -, hsum, hcop, hgZ, -, -, -⟩ :=
    RatABCPrimitive.primitive_triple (g := g) (x := x) (y := y) (z := z) hX hY rfl rfl rfl rfl
  have hgdvd : g ∣ 24300 * contactGcdConstant ^ 4 :=
    gcd_scaled_contact_dvd f k (gcd_contact_cubics_dvd u.num u.den u.reduced)
  have hgLe : g ≤ 24300 * contactGcdConstant ^ 4 :=
    Nat.le_of_dvd (by unfold contactGcdConstant; positivity) hgdvd
  have hDeltaPos : 0 < Δ := by
    have h := ContactHeight.delta_pos u
    change 0 < ContactHeight.delta a b at h
    rw [hDelta] at h
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h.ne')
  have hDeltaUpper : Δ ≤ 3907 * (max u.num.natAbs u.den) ^ 2 := by
    show (quadratic a b).natAbs ≤ _
    rw [← hDelta]
    exact ContactHeight.delta_natAbs_le u
  have hH : (max u.num.natAbs u.den) ^ 2 ≤ 2 * Δ := by
    show _ ≤ 2 * (quadratic a b).natAbs
    rw [← hDelta]
    exact ContactHeight.height_sq_le_twice_delta_natAbs u
  refine ⟨⟨x, y, z, g, hx, hy, hsum, hcop, hgLe, ?_, ?_⟩⟩
  · calc
      _ = ((max u.num.natAbs u.den) ^ 2) ^ 3 := by ring
      _ ≤ (2 * Δ) ^ 3 := by gcongr
      _ = 8 * (Δ ^ 3) := by ring
      _ = 8 * g * z := by rw [← hident, ← hgZ]; ring
  · have hr : radical (x * y * z) ∣ 30 * Δ * radical (contactNumerators u) := by
      rw [hN]
      exact RatABCPrimitive.prod_primeFactors_dvd hX hY rfl rfl rfl rfl hident rfl rfl rfl
    exact contact_radical_size hS hu hDeltaUpper hDeltaPos (ContactHeight.contactNumerators_le u) hr

/-- The rational specialization of the contact height input in the height criterion.
This derives the required bound from classical ABC without a fixed numerical threshold. -/
theorem rationalHeightInput_of_classicalABC (hABC : ClassicalABC) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) : RationalHeightInput S :=
  rationalHeightInput_of_contactTriples S (contactBudget S) hABC
    (fun _ hu => contactTriple_of_rational hS hu)

/-- The same arithmetic reduction supplies the stronger logarithmic height bound. -/
theorem rationalLogHeightInput_of_classicalABC (hABC : ClassicalABC) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) : RationalLogHeightInput S := by
  obtain ⟨B, hB, h⟩ := exists_power_contact_bound S (contactBudget S) hABC
    (fun _ hu => contactTriple_of_rational hS hu)
  exact log_height_of_power_contact S B hB h

end ZInQ.BhargavaBurungale
