import ZInQBridge.AnalyticRank
import OAI.NumberTheory.RankCircuits.Arithmetic

/-!
# Rank one forces the sign `−1`

If `E(ℚ)` has rank one, OpenAI's theorem on the rank (`OAI.NumberTheory.BSD.RADCOM.main`) says that the
`L`-function of `E` has a simple zero at `s = 1`. Near `s = 1` the completed `L`-function is
`Λ(s) = c(s) L(s)` with `c(s) = N^{s/2} (2π)^{-s} Γ(s)` continuous and non-zero at `1`, so `Λ` has a zero of
odd order at the centre, which is impossible if `Λ(2 − s) = Λ(s)`. Hence the sign of the functional equation
of `E` is `−1` (`functionalEquation_neg_of_rank_one`).
-/

namespace ZInQ.Bridge.RootNumber

open Filter Topology

/-- **An elliptic curve over `ℚ` of rank one has root number `−1`**: if `E(ℚ)` has rank one, every completed
`L`-function `Λ` of `E` (in the sense of `OAI.NumberTheory.RankCircuits.HW.IsCompletion`) satisfies
`Λ(2 − s) = −Λ(s)`. -/
theorem functionalEquation_neg_of_rank_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hr : Module.rank ℤ E.toAffine.Point = 1) {L Λ : ℂ → ℂ}
    (h : OAI.NumberTheory.RankCircuits.HW.IsCompletion E L Λ) : ∀ s : ℂ, Λ (2 - s) = -Λ s := by
  obtain ⟨hLF, -, ⟨N, hN, hc⟩, ⟨w, hw, hfe⟩⟩ := h
  rcases hw with rfl | rfl
  swap
  · intro s
    rw [hfe s]
    ring
  -- the sign `+1` is impossible
  exfalso
  -- `L` has a simple zero at `s = 1`
  obtain ⟨-, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance
  obtain ⟨a, ha, hra⟩ := hrank L ⟨hLF.1, hLF.2⟩
  change Module.rank ℤ E.toAffine.Point = (a : Cardinal) at hra
  have ha1 : a = 1 := by exact_mod_cast hra.symm.trans hr
  subst ha1
  obtain ⟨g, hg, hg1, hLg⟩ := (hLF.1.analyticAt 1).analyticOrderAt_eq_natCast.mp ha
  -- the archimedean factor `c(s) = N^{s/2} (2π)^{-s} Γ(s)` is continuous and non-zero at `1`
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  obtain ⟨c, hc_eq⟩ : ∃ c : ℂ → ℂ,
      c = fun s => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s :=
    ⟨_, rfl⟩
  have hcc : ContinuousAt c 1 := by
    rw [hc_eq]
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (s / 2)) 1 :=
      (differentiableAt_id.div_const (2 : ℂ)).const_cpow (Or.inl hN')
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s)) 1 :=
      differentiableAt_id.neg.const_cpow (Or.inl hπ)
    exact ((h1.mul h2).mul Complex.differentiableAt_Gamma_one).continuousAt
  have hc1 : c 1 ≠ 0 := by
    rw [hc_eq]
    simp only [Complex.Gamma_one, mul_one]
    exact mul_ne_zero (fun h => hN' ((Complex.cpow_eq_zero_iff _ _).mp h).1)
      (fun h => hπ ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  have hΛc : ∀ s : ℂ, 0 < s.re → Λ s = c s * L s := by
    intro s hs
    rw [hc s hs, hc_eq]
  -- `s ↦ 2 − s` fixes `1`
  have ht : Tendsto (fun s : ℂ => 2 - s) (𝓝 1) (𝓝 1) := by
    have h : Tendsto (fun s : ℂ => 2 - s) (𝓝 1) (𝓝 (2 - 1)) := tendsto_const_nhds.sub tendsto_id
    rwa [show (2 : ℂ) - 1 = 1 by norm_num] at h
  have hre₁ : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re).mem_nhds
      (by norm_num)
  have hre₂ : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < (2 - s).re := ht.eventually hre₁
  have hLg₂ : ∀ᶠ s in 𝓝 (1 : ℂ), L (2 - s) = (2 - s - 1) ^ 1 • g (2 - s) := ht.eventually hLg
  -- `φ(s) = c(s) g(s) + c(2 − s) g(2 − s)` vanishes near `1` away from `1`, as `Λ(2 − s) = Λ(s)`
  have hle : 𝓝[≠] (1 : ℂ) ≤ 𝓝 1 := nhdsWithin_le_nhds
  have hφ0 : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s => c s * g s + c (2 - s) * g (2 - s)) := by
    filter_upwards [hLg.filter_mono hle, hLg₂.filter_mono hle, hre₁.filter_mono hle,
      hre₂.filter_mono hle, self_mem_nhdsWithin] with s h1 h2 h3 h4 h5
    have e3 := hΛc s h3
    have e4 := hΛc (2 - s) h4
    have e5 := hfe s
    simp only [smul_eq_mul, pow_one] at h1 h2
    have hkey : (s - 1) * (c s * g s + c (2 - s) * g (2 - s)) = 0 := by
      linear_combination (-(c s)) * h1 + (c (2 - s)) * h2 - e3 + e4 - e5
    have h5' : s ≠ 1 := h5
    exact ((mul_eq_zero.mp hkey).resolve_left (sub_ne_zero.mpr h5')).symm
  -- so `φ(1) = 2 c(1) g(1) = 0`, a contradiction
  have hφc : ContinuousAt (fun s => c s * g s + c (2 - s) * g (2 - s)) 1 := by
    have hcg : ContinuousAt (fun s => c s * g s) 1 := hcc.mul hg.continuousAt
    have h2 : ContinuousAt (fun s : ℂ => 2 - s) 1 := (continuous_const.sub continuous_id).continuousAt
    have h3 : ContinuousAt ((fun s => c s * g s) ∘ (fun s : ℂ => 2 - s)) 1 :=
      ContinuousAt.comp_of_eq hcg h2 (by norm_num)
    exact hcg.add h3
  have hφ1 : c 1 * g 1 + c (2 - 1) * g (2 - 1) = 0 := by
    have h1 : Tendsto (fun s => c s * g s + c (2 - s) * g (2 - s)) (𝓝[≠] (1 : ℂ))
        (𝓝 (c 1 * g 1 + c (2 - 1) * g (2 - 1))) := hφc.tendsto.mono_left hle
    have h2 : Tendsto (fun s => c s * g s + c (2 - s) * g (2 - s)) (𝓝[≠] (1 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' hφ0
    exact tendsto_nhds_unique h1 h2
  rw [show (2 : ℂ) - 1 = 1 by norm_num] at hφ1
  have h0 : c 1 * g 1 = 0 := by linear_combination hφ1 / 2
  exact mul_ne_zero hc1 hg1 h0

end ZInQ.Bridge.RootNumber
