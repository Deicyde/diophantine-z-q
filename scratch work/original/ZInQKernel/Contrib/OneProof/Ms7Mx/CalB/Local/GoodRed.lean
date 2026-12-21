import ZInQKernel.Contrib.OneProof.Ms3Calibration.Core

/-!
# Good reduction at the local-block places (lane c-B, `cal` fields `hgood`, `hgood'`, `hgooda`)

`GoodReductionV` asks for an integral model with unit discriminant after a change of variables.
For `E_ℓ : y² = x³ + 2ℓx² - 3ℓ²x` (`ZInQ.Manuscript.curve`) and its quadratic twist by an integer
`h` (`twistK`: `y² = x³ + 2hℓx² - 3h²ℓ²x`), the identity change of variables works at every place
prime to `6ℓ` (resp. `6hℓ`): the coefficients are integers and the discriminant is
`2⁸ 3² ℓ⁶` (resp. `2⁸ 3² h⁶ ℓ⁶`).

* `valued_intCast_le_one`, `valued_intCast_eq_one` (PROVED): integers at a completion.
* `goodReductionV_of_int` (PROVED): a short Weierstrass model `y² = x³ + A₂x² + A₄x` over `ℤ`
  with discriminant prime to `p` has good reduction at a place above `p`.
* `localTwist_ecurve_eq`, `baseChange_ecurve_eq` (PROVED): the two curves in that form.
* **`goodReductionV_localTwist`**, **`goodReductionV_baseChange`** (PROVED): the fields' shapes.

Kinds: PROVED theorems. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.Local

open NumberField IsDedekindDomain
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (GoodReductionV)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {K : Type} [Field K] [NumberField K]

/-- An integer has valuation at most one at a completion. PROVED. -/
theorem valued_intCast_le_one (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    Valued.v ((n : v.adicCompletion K)) ≤ 1 := by
  rw [ZInQ.Contrib.OneProof.Ms3Calibration.valued_intCast]
  have h := v.valuation_of_algebraMap (K := K) (n : 𝓞 K)
  rw [h]
  exact v.intValuation_le_one _

/-- An integer prime to `p` is a unit at a place above `p`. PROVED. -/
theorem valued_intCast_eq_one (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 K) ∈ v.asIdeal) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    Valued.v ((n : v.adicCompletion K)) = 1 := by
  rw [ZInQ.Contrib.OneProof.Ms3Calibration.valued_intCast]
  have h := v.valuation_of_algebraMap (K := K) (n : 𝓞 K)
  rw [h]
  refine le_antisymm (v.intValuation_le_one _) (not_lt.mp fun hlt => hn ?_)
  exact (ZInQ.Contrib.OneProof.Ms3Calibration.intCast_mem_iff_dvd v hp hpv n).mp
    ((v.intValuation_lt_one_iff_mem _).mp hlt)

/-- The short model `y² = x³ + A₂ x² + A₄ x` over the completion. Definition. -/
def shortCurve (F : Type) [Field F] (A₂ A₄ : ℤ) : WeierstrassCurve F :=
  { a₁ := 0, a₂ := (A₂ : F), a₃ := 0, a₄ := (A₄ : F), a₆ := 0 }

theorem shortCurve_Δ (F : Type) [Field F] (A₂ A₄ : ℤ) :
    (shortCurve F A₂ A₄).Δ = ((16 * A₄ ^ 2 * (A₂ ^ 2 - 4 * A₄) : ℤ) : F) := by
  simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

/-- **Good reduction of a short integral model with discriminant prime to `p`.** PROVED. -/
theorem goodReductionV_of_int (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 K) ∈ v.asIdeal) (A₂ A₄ : ℤ)
    (hΔ : ¬ (p : ℤ) ∣ 16 * A₄ ^ 2 * (A₂ ^ 2 - 4 * A₄)) :
    GoodReductionV (shortCurve (v.adicCompletion K) A₂ A₄) := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [shortCurve]
  · exact valued_intCast_le_one v A₂
  · simp [shortCurve]
  · exact valued_intCast_le_one v A₄
  · simp [shortCurve]
  · rw [shortCurve_Δ]
    exact valued_intCast_eq_one v hp hpv _ hΔ

/-- The completion has characteristic zero. -/
theorem charZero_adicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion K)).injective

/-- **The local twist of `E_ℓ` by `h` is the short model `(2hℓ, -3h²ℓ²)`.** PROVED. -/
theorem localTwist_ecurve_eq (ℓ : ℕ) (h : ℤ) (v : HeightOneSpectrum (𝓞 K)) :
    localTwist ((Ecurve ℓ).baseChange K) (h : K) v =
      shortCurve (v.adicCompletion K) (2 * h * ℓ) (-3 * h ^ 2 * ℓ ^ 2) := by
  have := charZero_adicCompletion v
  simp only [localTwist, ZInQ.Manuscript.RC.TwistDictionary.twistK, shortCurve, Ecurve,
    ZInQ.Manuscript.curve]
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_ofNat] <;> ring

/-- **The base change of `E_ℓ` is the short model `(2ℓ, -3ℓ²)`.** PROVED. -/
theorem baseChange_ecurve_eq (ℓ : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    ((Ecurve ℓ).baseChange K).baseChange (v.adicCompletion K) =
      shortCurve (v.adicCompletion K) (2 * ℓ) (-3 * ℓ ^ 2) := by
  simp only [shortCurve, Ecurve, ZInQ.Manuscript.curve]
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> simp [map_ofNat]

/-- `p ∤ 6m` gives `p ∤ 2⁸ 3² m⁶`. PROVED. -/
theorem not_dvd_disc {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : ¬ (p : ℤ) ∣ 6 * m) :
    ¬ (p : ℤ) ∣ 2 ^ 8 * 3 ^ 2 * m ^ 6 := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hd
  apply hm
  rcases hpr.dvd_or_dvd hd with h1 | h1
  · rcases hpr.dvd_or_dvd h1 with h2 | h2
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hpr.dvd_of_dvd_pow h2) 3) m |>.trans
        (by exact ⟨1, by ring⟩)
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hpr.dvd_of_dvd_pow h2) 2) m |>.trans
        (by exact ⟨1, by ring⟩)
  · exact Dvd.dvd.mul_left (hpr.dvd_of_dvd_pow h1) 6

/-- **Good reduction of the local twist at a place above `r ∤ 6hℓ`.** PROVED. -/
theorem goodReductionV_localTwist (ℓ : ℕ) (h : ℤ) (v : HeightOneSpectrum (𝓞 K)) {r : ℕ}
    (hr : r.Prime) (hrv : (r : 𝓞 K) ∈ v.asIdeal) (hgood : ¬ (r : ℤ) ∣ 6 * h * ℓ) :
    GoodReductionV (localTwist ((Ecurve ℓ).baseChange K) (h : K) v) := by
  rw [localTwist_ecurve_eq]
  apply goodReductionV_of_int v hr hrv
  have e : (16 * (-3 * h ^ 2 * (ℓ : ℤ) ^ 2) ^ 2 * ((2 * h * ℓ) ^ 2 - 4 * (-3 * h ^ 2 * ℓ ^ 2)) : ℤ) =
      2 ^ 8 * 3 ^ 2 * (h * ℓ) ^ 6 := by ring
  rw [e]
  exact not_dvd_disc hr (by rw [← mul_assoc]; exact hgood)

/-- **Good reduction of `E_ℓ` at a place above `p ∤ 6ℓ`.** PROVED. -/
theorem goodReductionV_baseChange (ℓ : ℕ) (v : HeightOneSpectrum (𝓞 K)) {p : ℕ}
    (hp : p.Prime) (hpv : (p : 𝓞 K) ∈ v.asIdeal) (hgood : ¬ (p : ℤ) ∣ 6 * ℓ) :
    GoodReductionV (((Ecurve ℓ).baseChange K).baseChange (v.adicCompletion K)) := by
  rw [baseChange_ecurve_eq]
  apply goodReductionV_of_int v hp hpv
  have e : (16 * (-3 * (ℓ : ℤ) ^ 2) ^ 2 * ((2 * (ℓ : ℤ)) ^ 2 - 4 * (-3 * (ℓ : ℤ) ^ 2)) : ℤ) =
      2 ^ 8 * 3 ^ 2 * (ℓ : ℤ) ^ 6 := by ring
  rw [e]
  exact not_dvd_disc hp hgood

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.Local
