import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Binder
import ZInQKernel.Contrib.OneProof.RC.HalfIntegral.Twist

/-!
# The two-power character in Appendix E

Once the Waldspurger packet has a classical scalar form at the prescribed
prime support, a half-integral weight twist gives the two-power character
needed for the phase comparison. This uses the proved twist of Appendix E,
preserving the nonzero reference coefficient and the prescribed prime support.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.PrintsAnalytic UpperHalfPlane

/-- The classical scalar-form conclusion at one Appendix E instance, with
no restriction on the order of the scalar character. Its source includes
the realization of a vector of the Waldspurger packet as a classical form. -/
def WaldspurgerScalarFormAt (E : WeierstrassCurve ℚ) (σ : ℤ) (S₀ : Finset ℕ) (D₀ : ℕ) : Prop :=
  E.IsElliptic → (σ = 1 ∨ σ = -1) → (∀ p ∈ S₀, Nat.Prime p) → 2 ∈ S₀ →
    (∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ (p : ℕ), Nat.Prime p → p ∣ N → p ∈ S₀) →
    0 < D₀ → Squarefree D₀ → (∀ p ∈ S₀, ¬p ∣ D₀) →
    AnalyticRank (qtwist E ↑(σ * ↑D₀)) 0 →
    ∃ (N : ℕ), 4 ∣ N ∧ (∀ (p : ℕ), Nat.Prime p → p ∣ N → p ∈ S₀) ∧
      ∃ (ψ : DirichletCharacter ℂ N) (η : DirichletCharacter ℂ N),
        (∀ (n : ℕ), n.Coprime N → η ↑n = ψ ↑n * ↑(kronecker (-σ) n)) ∧
          ∃ (g : UpperHalfPlane → ℂ), IsInWaldspurgerEigenspace E N ψ η g ∧ hiwCoeff g D₀ ≠ 0

/-- Twisting by a power of the character raises it to the odd part of the
order of the group of units. The resulting character has two-power order. -/
private theorem exists_twist_character_twoPower {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    ∃ (ν : DirichletCharacter ℂ N) (k : ℕ), (ψ * ν ^ 2) ^ (2 ^ k) = 1 := by
  have hcard : Fintype.card (ZMod N)ˣ ≠ 0 := Fintype.card_ne_zero
  obtain ⟨k, m, hm, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd hcard
  obtain ⟨j, hj⟩ := hm
  refine ⟨ψ ^ j, k, ?_⟩
  have hpow : ψ * (ψ ^ j) ^ 2 = ψ ^ m := by
    rw [← pow_mul, ← pow_succ', mul_comm j 2, ← hj]
  rw [hpow, ← pow_mul, mul_comm m (2 ^ k), ← hfactor]
  refine MulChar.ext fun u => ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply u.isUnit, ← map_pow,
    ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]

/-- The proved half-integral twist supplies the order and keeps the reference
coefficient nonzero. Both Hecke and scalar characters acquire the same
factor, preserving their quotient at each unit of the new level. -/
theorem wnAt_of_scalarForm {E : WeierstrassCurve ℚ} {σ : ℤ} {S₀ : Finset ℕ} {D₀ : ℕ}
    (h : WaldspurgerScalarFormAt E σ S₀ D₀) : WNAt E σ S₀ D₀ := by
  intro hE hσ hS h2 hcond hD₀ hsq hD₀S hA
  obtain ⟨N, h4, hNS, ψ, η, hψη, g, hg, ha₀⟩ := h hE hσ hS h2 hcond hD₀ hsq hD₀S hA
  have hN : N ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (S₀.sup id + 1)
    have hpS := hNS p hp (dvd_zero p)
    have := Finset.le_sup (f := id) hpS
    simp only [id] at this
    omega
  letI : NeZero N := ⟨hN⟩
  obtain ⟨ν, k, hk⟩ := exists_twist_character_twoPower ψ
  obtain ⟨M, hNM, -, hsupp, g', hg', hcoeff⟩ :=
    AppE.twist_mem_eigenspace HalfIntegral.halfIntegralTwist (Nat.pos_of_ne_zero hN) h4 hg ν
  refine ⟨M, h4.trans hNM, fun p hp hpM => hNS p hp (hsupp p hp hpM),
    (ψ * ν ^ 2).changeLevel hNM, (η * ν ^ 2).changeLevel hNM, ?_, ⟨k, ?_⟩, g', hg', ?_⟩
  · intro n hn
    rw [AppE.changeLevel_apply_coprime _ hNM hn, AppE.changeLevel_apply_coprime _ hNM hn]
    simp only [MulChar.mul_apply, hψη n (Nat.Coprime.coprime_dvd_right hNM hn)]
    ac_rfl
  · rw [← map_pow, hk, map_one]
  · have hD₀N := Even.coprime_of_support hNS hD₀S
    rw [hcoeff D₀]
    exact mul_ne_zero (MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime D₀ N).mpr hD₀N)) ha₀

/-- The scalar form at the source and address instances. The companion
selection is a source instance at its prescribed prime support. -/
structure WaldspurgerScalarFormsAt : Prop where
  source : ∀ ℓ : ℕ, 0 < ℓ → ∀ (S : Finset ℕ) (D₀ : ℕ),
    WaldspurgerScalarFormAt (Ecurve ℓ) (-1) S D₀
  address : ∀ ℓ : ℕ, 0 < ℓ → ∀ k : ℤ, k < 0 → ∀ S : Finset ℕ,
    WaldspurgerScalarFormAt (qtwist (Ecurve ℓ) (k : ℚ)) 1 S 1

/-- Supply the exact Waldspurger nonvanishing input from the classical scalar
forms, deriving the order at each required instance. -/
theorem WaldspurgerNonvanishingAt.of_scalarForms (h : WaldspurgerScalarFormsAt) :
    WaldspurgerNonvanishingAt where
  selection ℓ hℓ _ _ _ D₀ _ :=
    wnAt_of_scalarForm (h.source ℓ hℓ (CompanionUnit.levelPrimes ℓ) D₀)
  address ℓ hℓ k hk S := wnAt_of_scalarForm (h.address ℓ hℓ k hk S)
  source ℓ hℓ S D₀ := wnAt_of_scalarForm (h.source ℓ hℓ S D₀)

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
