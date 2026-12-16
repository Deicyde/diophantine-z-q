import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.QuarterCusp
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Bridges

/-! The sign of the twist of the quarter translate by the odd discriminant `-ℓ`. -/

open HeckeRing.GL2 CongruenceSubgroup Complex
open UpperHalfPlane (qExpansion)
open ZInQ.Manuscript.RC.PrintsAnalytic ZInQ.Contrib.CloudB3RC53
open scoped MatrixGroups ModularForm

noncomputable section
namespace ZInQ.Manuscript.LevelTwentyFour

private theorem negative_disc {ℓ : ℕ} (hs : Squarefree ℓ) (h12 : ℓ % 12 = 11) :
    IsFundamentalDiscriminant (-(ℓ : ℤ)) := by
  refine ⟨by omega, Or.inl ⟨by omega, ?_⟩⟩
  rwa [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]

private theorem coprime_level {ℓ : ℕ} (h12 : ℓ % 12 = 11) :
    Nat.Coprime 48 (-(ℓ : ℤ)).natAbs := by
  rw [Int.natAbs_neg, Int.natAbs_natCast, Nat.coprime_comm]
  have h : ℓ.Coprime 12 := by
    change ℓ.gcd 12 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, h12]
    decide
  exact (h.pow_right 2).coprime_dvd_right (by decide : 48 ∣ 12 ^ 2)

private theorem character_sign {ℓ : ℕ} (h12 : ℓ % 12 = 11)
    (hD : IsFundamentalDiscriminant (-(ℓ : ℤ))) :
    TwistedFE.kroneckerChar hD (-(48 : ℕ) : ZMod (-(ℓ : ℤ)).natAbs) = -1 := by
  have h3 : jacobiSym (-(ℓ : ℤ)) 3 = 1 := by
    rw [← jacobiSym.one_left 3]
    apply jacobiSym.mod_left'
    omega
  have hsign : kroneckerNegOne (-(ℓ : ℤ)) = -1 := Int.sign_eq_neg_one_of_neg (by omega)
  have h48 : kronecker (-(ℓ : ℤ)) 48 = 1 := by
    have hf : (48 : ℕ).factorization 2 = 4 := by
      rw [show (48 : ℕ) = 2 ^ 4 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 3)]
      rfl
    rw [kronecker, hf,
      show 48 / 2 ^ 4 = (3 : ℕ) by decide, h3, mul_one, kroneckerTwo,
      ite_eq_right (by omega : ¬ (-(ℓ : ℤ)) % 2 = 0)]
    split <;> norm_num
  rw [neg_eq_neg_one_mul ((48 : ℕ) : ZMod (-(ℓ : ℤ)).natAbs), map_mul,
    TwistedFE.kroneckerChar_neg_one,
    TwistedFE.kroneckerChar_natCast hD (by decide : (48 : ℕ) ≠ 0), hsign, h48]
  norm_num

/-- The two character factors and the quarter shift recover the positive
twist, including the sign of the shift on the two odd residue classes. -/
private theorem char_times_quarter (ℓ : ℕ) {n : ℕ} (hodd : Odd n) :
    (kronecker (-(ℓ : ℤ)) n : ℂ) * I ^ n = I * (jacobiSym (ℓ : ℤ) n : ℂ) := by
  have hnd : ¬ 2 ∣ n := hodd.not_two_dvd_nat
  rw [kronecker, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero, pow_zero, Nat.div_one, one_mul,
    jacobiSym.neg _ hodd]
  have h4 : I ^ n = I ^ (n % 4) := by
    conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]
  rw [h4]
  have ho := Nat.odd_iff.mp hodd
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, h]; push_cast; ring
  · rw [ZMod.χ₄_nat_three_mod_four h, h, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
    push_cast
    ring

private theorem twisted_coeff {ℓ : ℕ} (hD : IsFundamentalDiscriminant (-(ℓ : ℤ)))
    (f : Newform 24 2) (hχ : f.χ = 1) (hev : ∀ n : ℕ, 0 < n → Even n → nfCoeff f n = 0)
    {n : ℕ} (hn : n ≠ 0) :
    TwistedFE.kroneckerChar hD n * (qExpansion 1 (quarterForm f hχ)).coeff n =
      I * ((jacobiSym (ℓ : ℤ) n : ℂ) * nfCoeff f n) := by
  rw [quarterForm_coeff, TwistedFE.kroneckerChar_natCast hD hn]
  rcases Nat.even_or_odd n with he | ho
  · rw [hev n (Nat.pos_of_ne_zero hn) he]; ring
  rw [← mul_assoc, char_times_quarter ℓ ho, mul_assoc]

/-- Functional equation on the exact half-plane of the elliptic-curve
convention. The curve is supplied by its all-index coefficient formula. -/
theorem rootNumberAt_of_level24 {ℓ : ℕ} (hs : Squarefree ℓ) (h12 : ℓ % 12 = 11)
    (f : Newform 24 2) (hχ : f.χ = 1) (h3 : nfCoeff f 3 = -1)
    (hev : ∀ n : ℕ, 0 < n → Even n → nfCoeff f n = 0)
    (E : WeierstrassCurve ℚ) (hE : ∀ n : ℕ, 0 < n →
      (jacobiSym (ℓ : ℤ) n : ℂ) * nfCoeff f n = lcoeff E n)
    (hconv : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (lcoeff E) s) :
    RootNumberAt E (ℓ ^ 2 * 48) (-1) := by
  let D := -(ℓ : ℤ)
  have hD : IsFundamentalDiscriminant D := negative_disc hs h12
  have hM : D.natAbs = ℓ := by simp [D]
  have : NeZero D.natAbs := ⟨by rw [hM]; omega⟩
  let χ := TwistedFE.kroneckerChar hD
  have hNL : 48 * D.natAbs ∣ D.natAbs ^ 2 * 48 := ⟨D.natAbs, by ring⟩
  have hML : D.natAbs * D.natAbs ∣ D.natAbs ^ 2 * 48 := ⟨48, by ring⟩
  let g := CuspForm.twist (⇑χ) hNL hML (quarterForm f hχ)
  have hd : Differentiable ℂ (fun s => -I * ModularForm.L two_pos g s) :=
    (CuspForm.differentiable_L two_pos g).const_mul (-I)
  rw [← hM]
  refine ⟨NeZero.pos _, _, ⟨hd, eqOn_LSeries_of_forall_summable (σ₀ := ((2 : ℤ) : ℝ) / 2 + 1)
    hd ?_ hconv⟩, ?_⟩
  · intro s hσ
    have hl := CuspForm.LSeries_qExpansion_coeff_eq two_pos g hσ
    rw [strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow, one_mul] at hl
    rw [← hl, ← LSeries_smul]
    refine LSeries_congr (fun {n} hn => ?_) s
    rw [Pi.smul_apply, smul_eq_mul]
    dsimp only [g, χ]
    rw [CuspForm.qExpansion_twist_coeff, twisted_coeff hD f hχ hev hn, hE n (Nat.pos_of_ne_zero hn)]
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    rfl
  · intro s hs0 hs2
    have h2 : nfCoeff f 2 = 0 := hev 2 (by decide) (by decide)
    have hf : TauCeti.atkinLehnerNormalizer 48 2 •
        (⇑(quarterForm f hχ) ∣[(2 : ℤ)] TauCeti.frickeGL ℝ 48) = (-1 : ℂ) • ⇑(quarterForm f hχ) := by
      rw [TauCeti.atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul, neg_one_smul,
        quarterForm_coe, quarter_fricke_newform f hχ h2 h3]
    have ht := TwistedFE.twist_frickeCompletedL_sub (TwistedFE.kroneckerChar_isPrimitive hD)
      (TwistedFE.kroneckerChar_isQuadratic hD) (coprime_level h12) hNL hML (quarterForm f hχ)
      (quarterForm_invariant f hχ) hf s
    rw [character_sign h12 hD, Int.cast_ofNat, zpow_ofNat, I_sq] at ht
    have hz : 0 < (2 - s).re := by rw [Complex.sub_re]; norm_num; linarith
    have he : completedL (D.natAbs ^ 2 * 48) (ModularForm.L two_pos g) (2 - s) =
        -completedL (D.natAbs ^ 2 * 48) (ModularForm.L two_pos g) s := by
      rw [TwistedFE.completedL_L_eq_frickeCompletedL_of_cuspForm two_pos g _ hz,
        TwistedFE.completedL_L_eq_frickeCompletedL_of_cuspForm two_pos g _ hs0]
      simpa only [neg_mul, one_mul, neg_neg] using ht
    simp only [completedL, Int.cast_neg, Int.cast_one] at he ⊢
    linear_combination -I * he

end ZInQ.Manuscript.LevelTwentyFour

#print axioms ZInQ.Manuscript.LevelTwentyFour.rootNumberAt_of_level24
