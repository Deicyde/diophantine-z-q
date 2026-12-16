import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Parity
import ZInQKernel.Contrib.OneProof.SelmerTwoPower

/-! A negative sign reduces the analytic obstruction to order at least three. -/

open Filter ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsAnalytic
open scoped Topology

namespace ZInQ.Manuscript.LevelTwentyFour

/-- A nonzero first coefficient rules out infinite order. -/
theorem finite_odd_order {E : WeierstrassCurve ℚ} (hs : RootNumber E (-1))
    (h1 : lcoeff E 1 = 1)
    (hconv : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (lcoeff E) s)
    {F : ℂ → ℂ} (hF : IsLContinuation E F) :
    ∃ j : ℕ, analyticOrderAt F 1 = ((2 * j + 1 : ℕ) : ℕ∞) := by
  have hb : LSeries.abscissaOfAbsConv (lcoeff E) ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      hconv y (by rw [Complex.ofReal_re]; exact hy)
  have ht := LSeries.tendsto_atTop (hb.trans_lt (EReal.coe_lt_top _))
  rw [h1] at ht
  obtain ⟨x, hx, hne⟩ := ((eventually_gt_atTop (3/2 : ℝ)).and
    (ht.eventually_ne (by exact one_ne_zero))).exists
  have hz : F x ≠ 0 := by rw [hF.2 _ (by simpa using hx)]; exact hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_ne_top_of_differentiable hF.1 hz 1)
  obtain ⟨j, hj⟩ := rootNumber_odd_of_neg_one hs hF hm.symm
  exact ⟨j, hj ▸ hm.symm⟩

/-- It is enough to exclude a triple zero; a double zero alone is impossible. -/
theorem rank_one_iff_excludes_triple {E : WeierstrassCurve ℚ} (hs : RootNumber E (-1)) :
    AnalyticRankOne E ↔ ∀ F : ℂ → ℂ, IsLContinuation E F → ¬ 3 ≤ analyticOrderAt F 1 := by
  constructor
  · rintro ⟨G, hG, hg, ho⟩ F hF
    rw [isLContinuation_eq hF ⟨hG, hg⟩, ho]
    norm_num
  · intro h
    obtain ⟨_, _, F, hF, _⟩ := id hs
    have ht := h F hF
    refine ⟨F, hF.1, hF.2, ?_⟩
    have hn : analyticOrderAt F 1 ≠ ⊤ := fun he => ht (he.symm ▸ le_top)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hn
    have ho := rootNumber_odd_of_neg_one hs hF hm.symm
    rw [← hm] at ht ⊢
    have hlt : ¬ 3 ≤ m := by exact_mod_cast ht
    rw [Nat.odd_iff] at ho
    simp [show m = 1 by omega]

end ZInQ.Manuscript.LevelTwentyFour

#print axioms ZInQ.Manuscript.LevelTwentyFour.finite_odd_order
#print axioms ZInQ.Manuscript.LevelTwentyFour.rank_one_iff_excludes_triple
