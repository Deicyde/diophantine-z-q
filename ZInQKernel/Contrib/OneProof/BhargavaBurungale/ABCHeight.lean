import ZInQKernel.Contrib.OneProof.BhargavaBurungale.ABCAlgebra
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.ContactGcd
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.HeightInput
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.Radical

namespace ZInQ.BhargavaBurungale

private theorem excludedProduct_pos (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < S.prod id :=
  Finset.prod_pos (fun p hp => (hS p hp).pos)

/-- The quantitative data needed from the primitive triple of a single rational parameter. -/
structure ContactTriple (S : Finset ℕ) (u : ℚ) (A : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  g : ℕ
  x_pos : 0 < x
  y_pos : 0 < y
  sum_eq : x + y = z
  coprime : Nat.Coprime x y
  common_le : g ≤ 24300 * contactGcdConstant ^ 4
  height_le : (max u.num.natAbs u.den) ^ 6 ≤ 8 * g * z
  rad_le : radical (x * y * z) ^ 2 ≤
    A * (max u.num.natAbs u.den) ^ 10 * contactSupport S u

/-- Uniform primitive-triple data imply a logarithmic bound with slope one.
The constant is isolated here so both height interfaces can use the same estimate. -/
theorem exists_power_contact_bound (S : Finset ℕ) (A : ℕ)
    (hABC : ClassicalABC) (h : ∀ u : ℚ, u ∉ contactSet → Nonempty (ContactTriple S u A)) :
    ∃ B : ℕ, 0 < B ∧ ∀ u : ℚ, u ∉ contactSet →
      (max u.num.natAbs u.den) ^ 6 ≤ B * contactSupport S u ^ 6 := by
  obtain ⟨L, hL⟩ := exists_tripleBound_of_classical hABC
  let B := (8 * (24300 * contactGcdConstant ^ 4)) ^ 11 * L * A ^ 6
  refine ⟨max 1 B, by omega, ?_⟩
  intro u hu
  obtain ⟨t⟩ := h u hu
  have hH : 0 < max u.num.natAbs u.den := (Rat.den_pos u).trans_le (le_max_right _ _)
  calc
    _ ≤ (8 * t.g) ^ 11 * L * A ^ 6 * contactSupport S u ^ 6 :=
      heightPow_of_primitive_triple hL hH t.x_pos t.y_pos t.sum_eq t.coprime t.height_le t.rad_le
    _ ≤ B * contactSupport S u ^ 6 := by
      dsimp only [B]
      gcongr
      exact t.common_le
    _ ≤ max 1 B * contactSupport S u ^ 6 := Nat.mul_le_mul_right _ (le_max_right _ _)

/-- Uniform primitive-triple data and classical ABC give the rational height input
at exponent one quarter without choosing a numerical ABC cutoff. -/
theorem rationalHeightInput_of_contactTriples (S : Finset ℕ) (A : ℕ)
    (hABC : ClassicalABC) (h : ∀ u : ℚ, u ∉ contactSet → Nonempty (ContactTriple S u A)) :
    RationalHeightInput S := by
  obtain ⟨B, hB, hb⟩ := exists_power_contact_bound S A hABC h
  exact rationalHeightInput_of_power_contact S B hB hb

/-- Given a divisibility estimate for the radical of the primitive triple, the already
proved contact-parity envelope gives the numerical input to `ContactTriple`. -/
theorem contact_radical_size {S : Finset ℕ} {u : ℚ} {r delta K : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hu : u ∉ contactSet)
    (hdelta : delta ≤ 3907 * (max u.num.natAbs u.den) ^ 2) (hdeltaPos : 0 < delta)
    (hprod : contactNumerators u ≤ K * (max u.num.natAbs u.den) ^ 6)
    (hrad : r ∣ 30 * delta * radical (contactNumerators u)) :
    r ^ 2 ≤ (30 ^ 2 * 3907 ^ 2 * K * S.prod id) *
      (max u.num.natAbs u.den) ^ 10 * contactSupport S u := by
  let N := contactNumerators u
  let H := max u.num.natAbs u.den
  have hnr : 0 < radical N := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hN : 0 < N := Nat.pos_of_ne_zero (contactNumerators_ne_zero hu)
  have hM : 0 < contactSupport S u := contactSupport_pos S u
  have hSp := excludedProduct_pos S hS
  have hR := Nat.le_of_dvd (by positivity : 0 < 30 * delta * radical N) hrad
  have env := Nat.le_of_dvd (by positivity : 0 < N * (S.prod id * contactSupport S u))
    (radical_sq_dvd_contact_envelope (S := S) hu)
  have henv : radical N ^ 2 ≤ N * (S.prod id * contactSupport S u) := env
  calc
    _ ≤ (30 * delta * radical N) ^ 2 := by gcongr
    _ = 30 ^ 2 * delta ^ 2 * (radical N ^ 2) := by ring
    _ ≤ 30 ^ 2 * (3907 * H ^ 2) ^ 2 * (K * H ^ 6 * (S.prod id * contactSupport S u)) := by
      gcongr
      exact henv.trans (Nat.mul_le_mul_right _ hprod)
    _ = _ := by dsimp only [H]; ring

end ZInQ.BhargavaBurungale
