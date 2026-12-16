import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.RestrictedSign
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.NegativeOrder

/-! The remaining order obstruction for the genuine restricted converse. -/

namespace ZInQ.Manuscript.LevelTwentyFour

open PoleS12.HRankV1 RC.PrintsAnalytic ZInQ.Contrib.CloudB3RC53 SelmerTwoPower

/-- Every admissible curve has an entire continuation, with a positive finite
odd order of vanishing. This assertion does not require a Selmer hypothesis. -/
theorem odd_order_of_es24 (hES : ES24) {ℓ : ℕ} (hℓ : Adm ℓ) :
    ∃ F : ℂ → ℂ, IsLContinuation (Ecurve ℓ) F ∧ F 1 = 0 ∧
      ∃ j : ℕ, analyticOrderAt F 1 = ((2 * j + 1 : ℕ) : ℕ∞) := by
  have hs : RootNumber (Ecurve ℓ) (-1) := ⟨_, rootNumberAt_curve_of_es24 hES hℓ⟩
  obtain ⟨_, _, F, hF, _⟩ := id hs
  refine ⟨F, hF, rootNumber_central_eq_zero_of_neg_one hs hF,
    finite_odd_order hs ?_ (Hasse.hasseConvergence_proved _ (curve_isElliptic hℓ.1)) hF⟩
  obtain ⟨f, _, hf⟩ := hES
  have hsq : Squarefree (ℓ : ℤ) := Int.squarefree_natCast.mpr hℓ.2.1
  have h12 := hℓ.2.2
  have ho : Odd (ℓ : ℤ) := Int.odd_iff.mpr (by omega)
  have h := RouteC.LFunction_qtwist_ecurve_eq 1 (ℓ : ℤ)
    (by rw [Nat.cast_one, one_mul]; exact hsq) (by rw [Nat.cast_one, one_mul]; exact ho) 1
  have he : qtwist (Ecurve 1) ((ℓ : ℤ) : ℚ) = Ecurve ℓ := by
    rw [Ecurve, Ecurve, RouteC.curve_eq_qtwist (ℓ : ℚ)]
    simp only [Nat.cast_one, Int.cast_natCast]
  rw [he, jacobiSym.one_right, one_mul] at h
  rw [lcoeff, h, ← hf 1 one_pos]
  exact f.isNorm

/-- Exact remaining inequality for the original corank-one hypothesis. The
negative functional equation excludes order two; this equivalence does not
provide the upper bound. -/
theorem restrictedConverse_iff_no_triple_zero (hES : ES24) :
    RestrictedConverseGenuine ↔
      ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) →
        ∀ F : ℂ → ℂ, IsLContinuation (Ecurve ℓ) F → ¬ 3 ≤ analyticOrderAt F 1 := by
  constructor
  · intro h ℓ hadm hsel
    exact (rank_one_iff_excludes_triple (rootNumberNode_of_es24 hES ℓ hadm hsel)).mp
      (h ℓ hadm.1 hadm.2.1 hadm.2.2 hsel)
  · intro h ℓ hp hsf hm hsel
    have hadm : Adm ℓ := ⟨hp, hsf, hm⟩
    exact (rank_one_iff_excludes_triple (rootNumberNode_of_es24 hES ℓ hadm hsel)).mpr
      (h ℓ hadm hsel)

end ZInQ.Manuscript.LevelTwentyFour

#print axioms ZInQ.Manuscript.LevelTwentyFour.odd_order_of_es24
#print axioms ZInQ.Manuscript.LevelTwentyFour.restrictedConverse_iff_no_triple_zero
