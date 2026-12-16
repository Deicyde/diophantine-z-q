import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.QuarterSign
import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Twists
import ZInQKernel.Contrib.CloudB3RC53.Hasse.Final
import ZInQKernel.Contrib.CloudB3RC53.Nodes

/-!
# The restricted root number from the level-24 form

No identification of Selmer and analytic parities is required. Translate the
level-24 form by a quarter period and twist by the negative fundamental
discriminant `-ℓ`, which is coprime to 48 even in the case `ℓ ≡ 3 (mod 8)`.
-/

namespace ZInQ.Manuscript.LevelTwentyFour

open PoleS12.HRankV1 RC.PrintsAnalytic ZInQ.Contrib.CloudB3RC53

private theorem curve_coeff {ℓ : ℕ} (hℓ : Adm ℓ) (n : ℕ) :
    (curve (ℓ : ℚ)).LFunction n = jacobiSym (ℓ : ℤ) n * (curve (1 : ℚ)).LFunction n := by
  have h12 := hℓ.2.2
  have hsq : Squarefree (ℓ : ℤ) := Int.squarefree_natCast.mpr hℓ.2.1
  have ho : Odd (ℓ : ℤ) := Int.odd_iff.mpr (by omega)
  have he : qtwist (Ecurve 1) ((ℓ : ℤ) : ℚ) = curve (ℓ : ℚ) := by
    rw [RouteC.curve_eq_qtwist (ℓ : ℚ)]
    simp only [Ecurve, Nat.cast_one, Int.cast_natCast]
  have h := RouteC.LFunction_qtwist_ecurve_eq 1 (ℓ : ℤ)
    (by rw [Nat.cast_one, one_mul]; exact hsq) (by rw [Nat.cast_one, one_mul]; exact ho) n
  rwa [he, Nat.cast_one, one_mul] at h

/-- Recover the nonsplit coefficient at three using that the curve with
parameter eleven has split multiplicative reduction at three. -/
theorem curve_one_at_three : (curve (1 : ℚ)).LFunction 3 = -1 := by
  have e := curve_coeff (ℓ := 11) eleven_hyps 3
  have h11 := curve_LFunction_three eleven_hyps.1 eleven_hyps.2.1 eleven_hyps.2.2
  have hj : jacobiSym ((11 : ℕ) : ℤ) 3 = -1 := by
    rw [jacobiSym.mod_left' (a₂ := -1) (by norm_num : ((11 : ℕ) : ℤ) % ((3 : ℕ) : ℤ) =
      (-1 : ℤ) % ((3 : ℕ) : ℤ)), jacobiSym.at_neg_one (by decide : Odd (3 : ℕ)),
      ZMod.χ₄_nat_three_mod_four (by decide : 3 % 4 = 3)]
  rw [h11, hj] at e
  linarith

/-- For every admissible parameter, the level and sign in the functional
equation of the manuscript curve, using only the level-24 input. -/
theorem rootNumberAt_curve_of_es24 (hES : ES24) {ℓ : ℕ} (hℓ : Adm ℓ) :
    RootNumberAt (Ecurve ℓ) (ℓ ^ 2 * 48) (-1) := by
  obtain ⟨f, hχ, hf⟩ := hES
  have hc : ∀ n : ℕ, 0 < n → nfCoeff f n = ((curve (1 : ℚ)).LFunction n : ℂ) := hf
  have h3 : nfCoeff f 3 = -1 := by rw [hc 3 (by decide), curve_one_at_three]; norm_num
  refine rootNumberAt_of_level24 hℓ.2.1 hℓ.2.2 f hχ h3 ?_ (Ecurve ℓ) ?_
    (Hasse.hasseConvergence_proved _ (curve_isElliptic hℓ.1))
  · intro n hn he
    rw [hc n hn, RouteC.curve_one_LFunction_even he, Int.cast_zero]
  · intro n hn
    rw [hc n hn, lcoeff, Ecurve, curve_coeff hℓ n, Int.cast_mul]

/-- The root-number node of the restricted converse, without a parity input. -/
theorem rootNumberNode_of_es24 (hES : ES24) : RootNumberNode :=
  fun _ hℓ _ => ⟨_, rootNumberAt_curve_of_es24 hES hℓ⟩

end ZInQ.Manuscript.LevelTwentyFour

#print axioms ZInQ.Manuscript.LevelTwentyFour.curve_one_at_three
#print axioms ZInQ.Manuscript.LevelTwentyFour.rootNumberAt_curve_of_es24
#print axioms ZInQ.Manuscript.LevelTwentyFour.rootNumberNode_of_es24
