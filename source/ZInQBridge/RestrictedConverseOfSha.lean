import ZInQBridge.AnalyticRank
import ZInQBridge.MordellWeil
import ZInQBridge.SelmerCount.Main

/-!
# Theorem 5.3 (restricted converse) from finiteness of Sha

`RestrictedConverseGenuine` follows from finiteness of the project's `sha E` for the curves `E_ℓ`:
Mordell–Weil (Tau Ceti), the counting argument of `SelmerCount` (Selmer corank one gives rank one) and
OpenAI's Birch–Swinnerton-Dyer theorem (rank one gives analytic rank one).
-/

namespace ZInQ.Bridge

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower

/-- Selmer corank one gives Mordell–Weil rank one, given finiteness of `sha E`. -/
theorem rank_eq_one_of_selmerCorankOne (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hsha : Finite (sha E)) (h : SelmerCorankOne E) :
    Module.rank ℤ E.toAffine.Point = 1 := by
  have hfg := fg_point_rat E
  have hfin : Module.Finite ℤ E.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  have h1 := finrank_eq_one_of_selmerCorankOne E hfg hsha h
  rw [← Module.finrank_eq_rank, h1]; rfl

/-- **Theorem 5.3 of the manuscript, given finiteness of `sha`** for the curves `E_ℓ`. -/
theorem restrictedConverseGenuine_of_finite_sha
    (hsha : ∀ ℓ : ℕ, 0 < ℓ → Finite (sha (curve (ℓ : ℚ)))) : RestrictedConverseGenuine :=
  restrictedConverse_of_rank _ fun ℓ hpos _ _ hSel => by
    have := curve_isElliptic (ℓ := (ℓ : ℚ)) (by exact_mod_cast hpos.ne')
    exact rank_eq_one_of_selmerCorankOne _ (hsha ℓ hpos) hSel

end ZInQ.Bridge
