import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFR

/-!
# The moving pair: `v₂ (N_i) = v₂ (m_i)`

At a split moving prime `r` with `r ≡ 1 mod 2^(c_E+1)`, the local length at either place above
`r` is `v₂ (N)` with `N = r + 1 − χ a` (`a = a_r`, `χ = χ_h(r) = ±1`), and `N = (r − 1) − χ m` with
`m = a − 2χ`. If `2^(c_E+1) ∤ m` (a clause of `Ms2Calibration.TraceBounds`), the ultrametric
inequality gives `v₂ (N) = v₂ (m)` (`padicValInt_moving_eq`, `padicValInt_moving_eq_of_traceBounds`),
so the moving pair's two local lengths cancel the two occurrences of `v₂ (m)` in the
class-functional coordinate.
-/

namespace ZInQ.Contrib.OneProof.CentralV2

open ZInQ.Contrib.OneProof.Ms2Calibration (TraceBounds)

/-- **Ultrametric step.** If `2^(k+1) ∣ x` and `2^(k+1) ∤ y`, then `v₂ (x − y) = v₂ y`. PROVED. -/
theorem padicValInt_sub_eq_of_dvd {k : ℕ} {x y : ℤ} (hx : (2 : ℤ) ^ (k + 1) ∣ x)
    (hy : ¬ (2 : ℤ) ^ (k + 1) ∣ y) : padicValInt 2 (x - y) = padicValInt 2 y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (dvd_zero _)
  have hxy0 : x - y ≠ 0 := by
    intro h
    exact hy (by rwa [sub_eq_zero.mp h] at hx)
  have hvk : padicValInt 2 y < k + 1 := by
    by_contra hle
    exact hy ((padicValInt_dvd_iff (k + 1) y).mpr (Or.inr (not_lt.mp hle)))
  apply le_antisymm
  · by_contra hlt
    have h1 : (2 : ℤ) ^ (padicValInt 2 y + 1) ∣ x - y :=
      (padicValInt_dvd_iff _ _).mpr (Or.inr (not_le.mp hlt))
    have h2 : (2 : ℤ) ^ (padicValInt 2 y + 1) ∣ x := (pow_dvd_pow 2 hvk).trans hx
    have h3 : (2 : ℤ) ^ (padicValInt 2 y + 1) ∣ y := by
      have := dvd_sub h2 h1
      rwa [sub_sub_cancel] at this
    rcases (padicValInt_dvd_iff _ _).mp h3 with h | h
    · exact hy0 h
    · exact absurd h (Nat.not_succ_le_self _)
  · have h1 : (2 : ℤ) ^ padicValInt 2 y ∣ y := padicValInt_dvd y
    have h2 : (2 : ℤ) ^ padicValInt 2 y ∣ x := (pow_dvd_pow 2 hvk.le).trans hx
    rcases (padicValInt_dvd_iff _ _).mp (dvd_sub h2 h1) with h | h
    · exact absurd h hxy0
    · exact h

/-- **The moving pair**: for `χ = ±1`, `r ≡ 1 mod 2^(k+1)` and `2^(k+1) ∤ a − 2χ`,
`v₂ (r + 1 − χ a) = v₂ (a − 2χ)`. PROVED. -/
theorem padicValInt_moving_eq {k : ℕ} {r a χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    (hr : (2 : ℤ) ^ (k + 1) ∣ r - 1) (hm : ¬ (2 : ℤ) ^ (k + 1) ∣ a - 2 * χ) :
    padicValInt 2 (r + 1 - χ * a) = padicValInt 2 (a - 2 * χ) := by
  rcases hχ with rfl | rfl
  · have e : r + 1 - 1 * a = (r - 1) - (a - 2 * 1) := by ring
    rw [e]
    exact padicValInt_sub_eq_of_dvd hr hm
  · have e : r + 1 - (-1) * a = (r - 1) - (-(a - 2 * (-1))) := by ring
    have hm' : ¬ (2 : ℤ) ^ (k + 1) ∣ -(a - 2 * (-1)) := by rwa [dvd_neg]
    rw [e, padicValInt_sub_eq_of_dvd hr hm']
    unfold padicValInt
    rw [Int.natAbs_neg]

/-- **The moving pair from the counted trace bounds.** With `a = a_r` (`(Ecurve ℓ).LFunction r`),
`χ = ±1` and `r ≡ 1 mod 2^(c_E+1)`, `TraceBounds ℓ c_E r` gives `v₂ (r + 1 − χ a) = v₂ (a − 2χ)`.
PROVED. -/
theorem padicValInt_moving_eq_of_traceBounds {ℓ cE r : ℕ} (h : TraceBounds ℓ cE r) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hr : (2 : ℤ) ^ (cE + 1) ∣ (r : ℤ) - 1) :
    padicValInt 2 ((r : ℤ) + 1 - χ * (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r) =
      padicValInt 2 ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r - 2 * χ) := by
  refine padicValInt_moving_eq hχ hr ?_
  rcases hχ with rfl | rfl
  · intro hd
    apply h.2.1
    have : (2 : ℤ) - (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r =
        -((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r - 2 * 1) := by ring
    rw [this]
    exact (dvd_neg).mpr hd
  · intro hd
    apply h.1
    have : (2 : ℤ) + (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r =
        (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r - 2 * (-1) := by ring
    rw [this]
    exact hd

/-- The congruence `2^(2i) ∣ r − 1` at a stage `i` with `c_E + 1 ≤ 2i` gives
`2^(c_E+1) ∣ r − 1`. PROVED. -/
theorem dvd_sub_one_of_cong {cE i : ℕ} {r : ℤ} (hi : cE + 1 ≤ 2 * i)
    (hr : (2 : ℤ) ^ (2 * i) ∣ r - 1) : (2 : ℤ) ^ (cE + 1) ∣ r - 1 :=
  (pow_dvd_pow 2 hi).trans hr

/-! ## Non-vacuity -/

/-- **The hypotheses of `padicValInt_moving_eq` are met**: `k = 0`, `r = 3`, `a = 1`, `χ = 1`
(`2 ∣ 2`, `2 ∤ −1`), with `v₂ (3 + 1 − 1) = v₂ (1 − 2) = 0`. PROVED. -/
theorem nv_moving :
    (2 : ℤ) ^ (0 + 1 : ℕ) ∣ (3 : ℤ) - 1 ∧ ¬ (2 : ℤ) ^ (0 + 1 : ℕ) ∣ (1 : ℤ) - 2 * 1 ∧
      padicValInt 2 ((3 : ℤ) + 1 - 1 * 1) = padicValInt 2 ((1 : ℤ) - 2 * 1) := by
  have h1 : (2 : ℤ) ^ (0 + 1 : ℕ) ∣ (3 : ℤ) - 1 := by norm_num
  have h2 : ¬ (2 : ℤ) ^ (0 + 1 : ℕ) ∣ (1 : ℤ) - 2 * 1 := by norm_num
  exact ⟨h1, h2, padicValInt_moving_eq (k := 0) (Or.inl rfl) h1 h2⟩

end ZInQ.Contrib.OneProof.CentralV2
