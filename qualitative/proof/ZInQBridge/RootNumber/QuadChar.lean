import Mathlib

/-!
# The Jacobi symbol modulo `ℓ` as a Dirichlet character

For odd squarefree `ℓ`, `u ↦ J(u | ℓ)` is a primitive quadratic Dirichlet character modulo `ℓ`
(`jacobiChar`, `jacobiChar_isPrimitive`). Its Gauss sum is nonzero (`gaussSum_jacobiChar_ne_zero`), and the
twisted exponential sums `∑_u J(u | ℓ) e(n u / ℓ)` are `J(n | ℓ)` times the Gauss sum
(`sum_jacobiChar_mul_exp`). These are the facts about the character that the twist of a cusp form by it
needs. The file also records the values of the Jacobi symbol used for the curves `E_ℓ`, `ℓ ≡ 11 (mod 12)`,
and quadratic reciprocity in the form `(−ℓ / q) = J(q | ℓ)` (`legendreSym_neg_eq_jacobiSym`).
-/

namespace ZInQ.Bridge.RootNumber

open scoped NumberTheorySymbols

/-- `J(n | ℓ)` depends only on `n mod ℓ`. -/
theorem jacobiSym_val_intCast (ℓ : ℕ) [NeZero ℓ] (n : ℤ) :
    J(((n : ZMod ℓ).val : ℤ) | ℓ) = J(n | ℓ) := by
  rw [ZMod.val_intCast]
  exact (jacobiSym.mod_left n ℓ).symm

/-- `u ↦ J(u | ℓ)` with integer values, as a multiplicative character of `ZMod ℓ`. -/
def jacobiCharZ (ℓ : ℕ) [NeZero ℓ] : MulChar (ZMod ℓ) ℤ where
  toFun a := J((a.val : ℤ) | ℓ)
  map_one' := by
    show J(((1 : ZMod ℓ).val : ℤ) | ℓ) = 1
    have h := jacobiSym_val_intCast ℓ 1
    rw [Int.cast_one] at h
    rw [h, jacobiSym.one_left]
  map_mul' a b := by
    show J(((a * b).val : ℤ) | ℓ) = J((a.val : ℤ) | ℓ) * J((b.val : ℤ) | ℓ)
    have h := jacobiSym_val_intCast ℓ ((a.val : ℤ) * (b.val : ℤ))
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at h
    rw [h, jacobiSym.mul_left]
  map_nonunit' a ha := by
    show J((a.val : ℤ) | ℓ) = 0
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro hc
    apply ha
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
    rw [Int.gcd_natCast_natCast] at hc
    exact hc

theorem jacobiCharZ_intCast (ℓ : ℕ) [NeZero ℓ] (n : ℤ) : jacobiCharZ ℓ (n : ZMod ℓ) = J(n | ℓ) :=
  jacobiSym_val_intCast ℓ n

/-- **The Jacobi symbol `u ↦ J(u | ℓ)` as a Dirichlet character modulo `ℓ`**, with complex values. -/
noncomputable def jacobiChar (ℓ : ℕ) [NeZero ℓ] : DirichletCharacter ℂ ℓ :=
  (jacobiCharZ ℓ).ringHomComp (Int.castRingHom ℂ)

theorem jacobiChar_intCast (ℓ : ℕ) [NeZero ℓ] (n : ℤ) :
    jacobiChar ℓ (n : ZMod ℓ) = ((J(n | ℓ) : ℤ) : ℂ) := by
  rw [jacobiChar, MulChar.ringHomComp_apply, jacobiCharZ_intCast, eq_intCast]

theorem jacobiChar_natCast (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    jacobiChar ℓ (n : ZMod ℓ) = ((J((n : ℤ) | ℓ) : ℤ) : ℂ) := by
  rw [← jacobiChar_intCast, Int.cast_natCast]

theorem jacobiChar_isQuadratic (ℓ : ℕ) [NeZero ℓ] : (jacobiChar ℓ).IsQuadratic :=
  MulChar.IsQuadratic.comp (fun _ => jacobiSym.trichotomy _ _) _

theorem jacobiChar_inv (ℓ : ℕ) [NeZero ℓ] : (jacobiChar ℓ)⁻¹ = jacobiChar ℓ :=
  (jacobiChar_isQuadratic ℓ).inv

/-- The values of the Jacobi character at units square to `1`. -/
theorem jacobiChar_mul_self (ℓ : ℕ) [NeZero ℓ] (u : (ZMod ℓ)ˣ) :
    jacobiChar ℓ (u : ZMod ℓ) * jacobiChar ℓ (u : ZMod ℓ) = 1 := by
  have h0 : jacobiChar ℓ (u : ZMod ℓ) ≠ 0 := by
    rw [← MulChar.coe_toUnitHom]
    exact Units.ne_zero _
  rcases jacobiChar_isQuadratic ℓ (u : ZMod ℓ) with h | h | h
  · exact absurd h h0
  · rw [h, one_mul]
  · rw [h]; norm_num

/-- **The Jacobi character modulo an odd squarefree `ℓ` is primitive.** For a proper divisor `d` of `ℓ`
take a prime `p ∣ ℓ` with `p ∤ d` and, by the Chinese remainder theorem, `u ≡ 1 (mod ℓ / p)` with `u` a
non-residue modulo `p`: then `u ≡ 1 (mod d)` and `J(u | ℓ) = −1`. -/
theorem jacobiChar_isPrimitive {ℓ : ℕ} [NeZero ℓ] (hsf : Squarefree ℓ) (hodd : Odd ℓ) :
    (jacobiChar ℓ).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  set χ := jacobiChar ℓ with hχdef
  set d := χ.conductor with hddef
  have hd : d ∣ ℓ := DirichletCharacter.conductor_dvd_level χ
  have hf : χ.FactorsThrough d := DirichletCharacter.factorsThrough_conductor χ
  by_contra hne
  have hℓ0 : ℓ ≠ 0 := NeZero.ne ℓ
  obtain ⟨k, hk⟩ := hd
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hne (by rw [hk, mul_one])
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  have hpℓ : p ∣ ℓ := hk ▸ Dvd.dvd.mul_left hpk d
  have hpd : ¬p ∣ d := by
    intro hpd
    have : p * p ∣ ℓ := hk ▸ Nat.mul_dvd_mul hpd hpk
    exact hp.not_isUnit (hsf p this)
  obtain ⟨m, hm⟩ := hpℓ
  have hpm : ¬p ∣ m := by
    intro hpm
    have : p * p ∣ ℓ := hm ▸ Nat.mul_dvd_mul_left p hpm
    exact hp.not_isUnit (hsf p this)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hℓ0 (by rw [hm, mul_zero])
  have hcop : Nat.Coprime m p := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm))
  have hdm : d ∣ m := by
    have h1 : d ∣ p * m := hm ▸ (Dvd.intro k hk.symm)
    exact (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)) h1)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ ℓ := ⟨m, hm⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hcl : legendreSym p (c.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff', ZMod.natCast_zmod_val]
    exact hc
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hcop 1 c.val
  have hJp : J((u : ℤ) | p) = -1 := by
    rw [← hcl, jacobiSym.legendreSym.to_jacobiSym]
    apply jacobiSym.mod_left'
    have h : u % p = c.val % p := hu2
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h
  have hJm : J((u : ℤ) | m) = 1 := by
    rw [← jacobiSym.one_left m]
    apply jacobiSym.mod_left'
    have h : u % m = 1 % m := hu1
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h
  have hJ : J((u : ℤ) | ℓ) = -1 := by
    rw [hm, jacobiSym.mul_right' _ hp.ne_zero hm0, hJp, hJm, mul_one]
  have hucop : Nat.Coprime u ℓ := by
    have h0 : J((u : ℤ) | ℓ) ≠ 0 := by rw [hJ]; norm_num
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime, not_not, Int.gcd_natCast_natCast] at h0
    exact h0
  set U := ZMod.unitOfCoprime u hucop with hU
  have hUd : ZMod.unitsMap (Dvd.intro k hk.symm) U = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, hU, ZMod.coe_unitOfCoprime, MonoidHom.coe_coe, map_natCast,
      Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd hdm hu1
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) (Dvd.intro k hk.symm)).mp hf
  have h1 : χ.toUnitHom U = 1 := hker hUd
  have h2 : χ (U : ZMod ℓ) = 1 := by
    rw [← MulChar.coe_toUnitHom, h1, Units.val_one]
  rw [hU, ZMod.coe_unitOfCoprime, hχdef, jacobiChar_natCast, hJ] at h2
  norm_num at h2

/-- The Gauss sum of the Jacobi character of an odd squarefree `ℓ` (with the standard additive character)
is nonzero: the discrete Fourier transform of a primitive character is its Gauss sum times its inverse,
and the Fourier transform is injective. -/
theorem gaussSum_jacobiChar_ne_zero {ℓ : ℕ} [NeZero ℓ] (hsf : Squarefree ℓ) (hodd : Odd ℓ) :
    gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) ≠ 0 := by
  intro h0
  have hχ := jacobiChar_isPrimitive hsf hodd
  have hF : ZMod.dft (⇑(jacobiChar ℓ)) = 0 := by
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum k, h0, mul_zero]
    rfl
  have h : (⇑(jacobiChar ℓ) : ZMod ℓ → ℂ) = 0 := (LinearEquiv.map_eq_zero_iff _).mp hF
  have h1 := congrFun h 1
  rw [MulChar.map_one] at h1
  exact one_ne_zero h1

/-- **The twisted exponential sums of the Jacobi character**:
`∑_{u mod ℓ} J(u | ℓ) e(u / ℓ)^n = J(n | ℓ) · G`, `G` the Gauss sum, for odd squarefree `ℓ`. -/
theorem sum_jacobiChar_mul_exp {ℓ : ℕ} [NeZero ℓ] (hsf : Squarefree ℓ) (hodd : Odd ℓ) (n : ℕ) :
    ∑ u : ZMod ℓ, jacobiChar ℓ u *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u.val : ℚ) / (ℓ : ℚ) : ℚ) : ℂ)) ^ n =
      ((J((n : ℤ) | ℓ) : ℤ) : ℂ) * gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) := by
  have hχ := jacobiChar_isPrimitive hsf hodd
  have he : ∀ u : ZMod ℓ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u.val : ℚ) / (ℓ : ℚ) : ℚ) : ℂ)) ^ n =
        ZMod.stdAddChar ((n : ZMod ℓ) * u) := by
    intro u
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    congr 1
    have hu : ZMod.stdAddChar (N := ℓ) u = ZMod.stdAddChar (((u.val : ℤ)) : ZMod ℓ) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hu, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [he]
  have hg : ∑ u : ZMod ℓ, jacobiChar ℓ u * ZMod.stdAddChar ((n : ZMod ℓ) * u) =
      gaussSum (jacobiChar ℓ) ((ZMod.stdAddChar (N := ℓ)).mulShift (n : ZMod ℓ)) := by
    simp only [gaussSum, AddChar.mulShift_apply]
  rw [hg, gaussSum_mulShift_of_isPrimitive _ hχ, jacobiChar_inv, jacobiChar_natCast]

/-- `J(3 | ℓ) = 1` for `ℓ ≡ 11 (mod 12)`. -/
theorem jacobiSym_three_of_mod_twelve {ℓ : ℕ} (h12 : ℓ % 12 = 11) : J(3 | ℓ) = 1 := by
  have h4 : ℓ % 4 = 3 := by omega
  have h := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := ℓ) (by norm_num) h4
  have h3 : J((ℓ : ℤ) | 3) = J(2 | 3) := by
    rw [jacobiSym.mod_left]
    congr 1
    omega
  have h23 : J(2 | 3) = -1 := by
    rw [jacobiSym.at_two (by decide)]
    rfl
  rw [h3, h23] at h
  simpa using h

/-- For `ℓ ≡ 11 (mod 12)`: `J(−2^a 3^b | ℓ) = −J(2 | ℓ)^a`. -/
theorem jacobiSym_neg_two_pow_mul_three_pow {ℓ : ℕ} (h12 : ℓ % 12 = 11) (a b : ℕ) :
    J(-((2 : ℤ) ^ a * 3 ^ b) | ℓ) = -J(2 | ℓ) ^ a := by
  have hodd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four (by omega), jacobiSym.mul_left,
    jacobiSym.pow_left, jacobiSym.pow_left, jacobiSym_three_of_mod_twelve h12]
  ring

theorem jacobiSym_two_eq_one_or {ℓ : ℕ} (hodd : Odd ℓ) : J(2 | ℓ) = 1 ∨ J(2 | ℓ) = -1 := by
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have : ℓ % 2 = 1 := Nat.odd_iff.mp hodd
  split_ifs <;> simp_all

theorem jacobiSym_two_959 : J(2 | 959) = 1 := by
  rw [jacobiSym.at_two (by decide)]
  rfl

theorem jacobiSym_two_1139 : J(2 | 1139) = -1 := by
  rw [jacobiSym.at_two (by decide)]
  rfl

/-- **Quadratic reciprocity in the form used for the twist**: for an odd prime `q` and `ℓ ≡ 3 (mod 4)`,
`(−ℓ / q) = J(q | ℓ)`. -/
theorem legendreSym_neg_eq_jacobiSym {ℓ : ℕ} (h4 : ℓ % 4 = 3) (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    legendreSym q (-(ℓ : ℤ)) = J((q : ℤ) | ℓ) := by
  have hqodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq
  have hℓodd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hqodd) with hq1 | hq3
  · rw [ZMod.χ₄_nat_one_mod_four hq1, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hq1 hℓodd]
  · rw [ZMod.χ₄_nat_three_mod_four hq3, jacobiSym.quadratic_reciprocity_three_mod_four h4 hq3]
    ring

end ZInQ.Bridge.RootNumber
