import Mathlib

/-!
# The sign of a functional equation is fixed by the Euler factors at almost all primes

Let `L₁`, `L₂` be entire functions given by Euler products `∏_q Pᵢ(q, s)⁻¹` on `Re s > 3/2`, with completions
`Λᵢ(s) = Nᵢ^{s/2} (2π)^{-s} Γ(s) Lᵢ(s)` on `Re s > 0` that satisfy `Λᵢ(2 − s) = wᵢ Λᵢ(s)`. If the Euler factors
are entire, do not vanish on `Re s ≥ 1` and agree at all but finitely many primes, and `Λ₁` is not identically
zero, then `w₁ = w₂` (`sign_eq_of_eulerFactors_eq`).

Proof. Let `S` be the finite set of primes where the factors differ and `Fᵢ(s) = ∏_{q ∈ S} Pᵢ(q, s)`. The Euler
products give `L₁ F₁ = L₂ F₂` on `Re s > 3/2`, hence on `ℂ` (identity theorem). With `u = N₂^{s/2} F₁` and
`v = N₁^{s/2} F₂`, `Λ₁ u = Λ₂ v` on `Re s > 0`. Using this at `s` and at `2 − s` together with the two functional
equations gives `Λ₁(s) · (w₁ u(2 − s) v(s) − w₂ u(s) v(2 − s)) = 0` on `0 < Re s < 2`. If the bracket were nonzero
at `1`, continuity would force `Λ₁` to vanish on a neighborhood of `1`, hence everywhere by the identity theorem.
Thus the bracket vanishes at `1`, where it equals
`(w₁ − w₂) u(1) v(1)` with `u(1) v(1) ≠ 0`.
-/

namespace ZInQ.Bridge.RootNumber

open Filter Topology

/-- Splitting the factors at a finite set `S` off an Euler product `∏_q (P q)⁻¹ = L`. -/
theorem hasProd_mul_prod_finset {P : Nat.Primes → ℂ} {L : ℂ} (S : Finset Nat.Primes)
    (hne : ∀ q, P q ≠ 0) (h : HasProd (fun q => (P q)⁻¹) L) :
    HasProd (fun q => if q ∈ S then 1 else (P q)⁻¹) (L * ∏ q ∈ S, P q) := by
  have h2 : HasProd (fun q => if q ∈ S then P q else 1) (∏ q ∈ S, P q) := by
    have h3 : HasProd (fun q => if q ∈ S then P q else 1)
        (∏ q ∈ S, if q ∈ S then P q else 1) :=
      hasProd_prod_of_ne_finset_one (fun q hq => by simp [hq])
    have e : (∏ q ∈ S, if q ∈ S then P q else 1) = ∏ q ∈ S, P q :=
      Finset.prod_congr rfl (fun q hq => by simp [hq])
    rwa [e] at h3
  convert h.mul h2 using 1
  funext q
  by_cases hq : q ∈ S
  · simp [hq, inv_mul_cancel₀ (hne q)]
  · simp [hq]

/-- **The sign of a functional equation is determined by the Euler factors at almost all primes.** Let
`Λᵢ(s) = Nᵢ^{s/2} (2π)^{-s} Γ(s) Lᵢ(s)` on `Re s > 0`, with `Lᵢ` entire and equal to the Euler product
`∏_q Pᵢ(q, s)⁻¹` on `Re s > 3/2`, and `Λᵢ(2 − s) = wᵢ Λᵢ(s)` (`i = 1, 2`). If the Euler factors `Pᵢ(q, ·)` are
entire, do not vanish on `Re s ≥ 1` and agree at all but finitely many primes `q`, and `Λ₁` is not identically
zero, then `w₁ = w₂`. -/
theorem sign_eq_of_eulerFactors_eq
    {L₁ L₂ Λ₁ Λ₂ : ℂ → ℂ} {P₁ P₂ : Nat.Primes → ℂ → ℂ} {N₁ N₂ : ℕ} {w₁ w₂ : ℂ}
    (hL₁ : Differentiable ℂ L₁) (hL₂ : Differentiable ℂ L₂)
    (hΛ₁ : Differentiable ℂ Λ₁) (_hΛ₂ : Differentiable ℂ Λ₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hc₁ : ∀ s : ℂ, 0 < s.re →
      Λ₁ s = (N₁ : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L₁ s)
    (hc₂ : ∀ s : ℂ, 0 < s.re →
      Λ₂ s = (N₂ : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L₂ s)
    (hw₁ : ∀ s : ℂ, Λ₁ (2 - s) = w₁ * Λ₁ s) (hw₂ : ∀ s : ℂ, Λ₂ (2 - s) = w₂ * Λ₂ s)
    (hE₁ : ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun q : Nat.Primes => (P₁ q s)⁻¹) (L₁ s))
    (hE₂ : ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun q : Nat.Primes => (P₂ q s)⁻¹) (L₂ s))
    (hP₁ : ∀ q, Differentiable ℂ (P₁ q)) (hP₂ : ∀ q, Differentiable ℂ (P₂ q))
    (hne₁ : ∀ q (s : ℂ), 1 ≤ s.re → P₁ q s ≠ 0) (hne₂ : ∀ q (s : ℂ), 1 ≤ s.re → P₂ q s ≠ 0)
    (hagree : ∀ᶠ q in Filter.cofinite, P₁ q = P₂ q) (hnz : ∃ s, Λ₁ s ≠ 0) : w₁ = w₂ := by
  -- the finite set of primes where the Euler factors differ
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ q ∉ S, P₁ q = P₂ q := by
    have hfin := Filter.eventually_cofinite.mp hagree
    refine ⟨hfin.toFinset, fun q hq => ?_⟩
    by_contra h
    exact hq (hfin.mem_toFinset.mpr h)
  have hN₁' : (N₁ : ℂ) ≠ 0 := by exact_mod_cast hN₁.ne'
  have hN₂' : (N₂ : ℂ) ≠ 0 := by exact_mod_cast hN₂.ne'
  have hF₁ : Differentiable ℂ (fun s => ∏ q ∈ S, P₁ q s) :=
    Differentiable.fun_finsetProd fun q _ => hP₁ q
  have hF₂ : Differentiable ℂ (fun s => ∏ q ∈ S, P₂ q s) :=
    Differentiable.fun_finsetProd fun q _ => hP₂ q
  -- `L₁ F₁ = L₂ F₂` where the Euler products converge
  have hhalf : ∀ s : ℂ, 3 / 2 < s.re →
      L₁ s * ∏ q ∈ S, P₁ q s = L₂ s * ∏ q ∈ S, P₂ q s := by
    intro s hs
    have hs1 : 1 ≤ s.re := by linarith
    have h₁ := hasProd_mul_prod_finset S (fun q => hne₁ q s hs1) (hE₁ s hs)
    have h₂ := hasProd_mul_prod_finset S (fun q => hne₂ q s hs1) (hE₂ s hs)
    have heq : (fun q => if q ∈ S then 1 else (P₁ q s)⁻¹) =
        (fun q => if q ∈ S then 1 else (P₂ q s)⁻¹) := by
      funext q
      by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq, hS q hq]
    rw [heq] at h₁
    exact h₁.unique h₂
  -- and everywhere, by the identity theorem
  have hall : ∀ s : ℂ, L₁ s * ∏ q ∈ S, P₁ q s = L₂ s * ∏ q ∈ S, P₂ q s := by
    have hA : AnalyticOnNhd ℂ (fun s => L₁ s * ∏ q ∈ S, P₁ q s) Set.univ :=
      fun s _ => (hL₁.mul hF₁).analyticAt s
    have hB : AnalyticOnNhd ℂ (fun s => L₂ s * ∏ q ∈ S, P₂ q s) Set.univ :=
      fun s _ => (hL₂.mul hF₂).analyticAt s
    have hev : (fun s => L₁ s * ∏ q ∈ S, P₁ q s) =ᶠ[𝓝 (2 : ℂ)]
        (fun s => L₂ s * ∏ q ∈ S, P₂ q s) := by
      have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} :=
        isOpen_lt (continuous_const : Continuous fun _ : ℂ => (3 / 2 : ℝ)) Complex.continuous_re
      filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} by norm_num)]
        with s hs
      exact hhalf s hs
    exact fun s => congrFun (hA.eq_of_eventuallyEq hB hev) s
  -- `u = N₂^{s/2} F₁` and `v = N₁^{s/2} F₂`, so that `Λ₁ u = Λ₂ v`
  obtain ⟨u, hu_eq⟩ : ∃ u : ℂ → ℂ, u = fun s => (N₂ : ℂ) ^ (s / 2) * ∏ q ∈ S, P₁ q s :=
    ⟨_, rfl⟩
  obtain ⟨v, hv_eq⟩ : ∃ v : ℂ → ℂ, v = fun s => (N₁ : ℂ) ^ (s / 2) * ∏ q ∈ S, P₂ q s :=
    ⟨_, rfl⟩
  have hu : Differentiable ℂ u := by
    rw [hu_eq]
    exact ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hN₂')).mul hF₁
  have hv : Differentiable ℂ v := by
    rw [hv_eq]
    exact ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hN₁')).mul hF₂
  have hΛuv : ∀ s : ℂ, 0 < s.re → Λ₁ s * u s = Λ₂ s * v s := by
    intro s hs
    rw [hc₁ s hs, hc₂ s hs]
    simp only [hu_eq, hv_eq]
    linear_combination ((N₁ : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
      (N₂ : ℂ) ^ (s / 2)) * hall s
  -- the two functional equations
  have hkey : ∀ s : ℂ, 0 < s.re → s.re < 2 →
      Λ₁ s * (w₁ * u (2 - s) * v s - w₂ * u s * v (2 - s)) = 0 := by
    intro s hs0 hs2
    have h2s : 0 < (2 - s).re := by
      have : (2 - s).re = 2 - s.re := by simp
      rw [this]
      linarith
    have e1 := hΛuv s hs0
    have e2 := hΛuv (2 - s) h2s
    rw [hw₁ s, hw₂ s] at e2
    linear_combination (v s) * e2 - (w₂ * v (2 - s)) * e1
  have hu1 : u 1 ≠ 0 := by
    rw [hu_eq]
    refine mul_ne_zero (fun h => hN₂' ((Complex.cpow_eq_zero_iff _ _).mp h).1) ?_
    exact Finset.prod_ne_zero_iff.mpr fun q _ => hne₁ q 1 (by simp)
  have hv1 : v 1 ≠ 0 := by
    rw [hv_eq]
    refine mul_ne_zero (fun h => hN₁' ((Complex.cpow_eq_zero_iff _ _).mp h).1) ?_
    exact Finset.prod_ne_zero_iff.mpr fun q _ => hne₂ q 1 (by simp)
  -- if `w₁ ≠ w₂`, the bracket does not vanish near `1`, so `Λ₁` vanishes on that neighborhood ...
  by_contra hw
  have hB1 : w₁ * u (2 - 1) * v 1 - w₂ * u 1 * v (2 - 1) ≠ 0 := by
    rw [show (2 : ℂ) - 1 = 1 by norm_num,
      show w₁ * u 1 * v 1 - w₂ * u 1 * v 1 = (w₁ - w₂) * (u 1 * v 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hw) (mul_ne_zero hu1 hv1)
  have hBc : Continuous (fun s => w₁ * u (2 - s) * v s - w₂ * u s * v (2 - s)) := by
    have h2 : Continuous (fun s : ℂ => 2 - s) := continuous_const.sub continuous_id
    exact ((continuous_const.mul (hu.continuous.comp h2)).mul hv.continuous).sub
      ((continuous_const.mul hu.continuous).mul (hv.continuous.comp h2))
  have hev : Λ₁ =ᶠ[𝓝 (1 : ℂ)] 0 := by
    have h1 := hBc.continuousAt.eventually_ne hB1
    have h2 : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re :=
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re).mem_nhds
        (by norm_num)
    have h3 : ∀ᶠ s in 𝓝 (1 : ℂ), s.re < 2 :=
      (isOpen_lt Complex.continuous_re (continuous_const : Continuous fun _ : ℂ => (2 : ℝ))).mem_nhds
        (by norm_num)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    exact (mul_eq_zero.mp (hkey s hs2 hs3)).resolve_right hs1
  -- ... and then `Λ₁ = 0` by the identity theorem
  have hzero : Λ₁ = 0 :=
    (show AnalyticOnNhd ℂ Λ₁ Set.univ from fun s _ => hΛ₁.analyticAt s).eq_of_eventuallyEq
      (show AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ from fun s _ => analyticAt_const) hev
  obtain ⟨s, hs⟩ := hnz
  exact hs (congrFun hzero s)

end ZInQ.Bridge.RootNumber
