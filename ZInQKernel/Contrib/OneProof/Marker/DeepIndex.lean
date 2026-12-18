import ZInQKernel.Assembly.Local.DeepMultiples

/-! An 11-adic test on the two rational coordinates of the abscissa. -/

namespace ZInQ.Marker

open Assembly Mult

noncomputable section

private theorem nonsquare_two : ¬ IsSquare (2 : ZMod 11) := by
  rintro ⟨x, h⟩
  exact (show ∀ a : ZMod 11, (2 : ZMod 11) ≠ a * a by decide) x h

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem elevenPrime : Prime (11 : Zs) :=
  prime_natCast_of_not_isSquare nonsquare_two

/-- Order of the generator modulo the first formal neighbourhood. -/
def deepPeriod : ℤ :=
  addOrderOf (QuotientAddGroup.mk' (Ek 11 elevenPrime 1) genP0)

private theorem first_iff (d : ℤ) : d • genP0 ∈ Ek 11 elevenPrime 1 ↔ deepPeriod ∣ d := by
  rw [deepPeriod, addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem deepPeriod_pos : 0 < deepPeriod := by
  obtain ⟨m, hm, h⟩ := exists_smul_mem_Ek_one elevenPrime
  have hn : deepPeriod ≠ 0 := by
    intro hz
    have hd := (first_iff m).mp h
    rw [hz, zero_dvd_iff] at hd
    omega
  exact lt_of_le_of_ne (by unfold deepPeriod; exact Int.natCast_nonneg _) (Ne.symm hn)

private theorem first_mem : deepPeriod • genP0 ∈ Ek 11 elevenPrime 1 :=
  (first_iff _).mpr dvd_rfl

private theorem first_depth : ∃ k : ℕ, 1 ≤ k ∧
    vP 11 elevenPrime (Mult.zCoord (A := -genD ^ 2) (deepPeriod • genP0)) = (k : ℤ) := by
  obtain ⟨k, hk, h⟩ := val_zCoord_of_mem_W1 (vP_genA_nonneg _ _) first_mem.1
    (zsmul_genP0_ne_zero deepPeriod_pos.ne')
  exact ⟨k.toNat, by omega, by rw [Int.toNat_of_nonneg (by omega)]; exact h⟩

/-- The fixed depth of the first positive multiple in the formal neighbourhood. -/
def deepOffset : ℕ := first_depth.choose

theorem deepOffset_pos : 1 ≤ deepOffset := first_depth.choose_spec.1

private theorem mul_depth {t : ℤ} (ht : t ≠ 0) :
    vP 11 elevenPrime (Mult.zCoord (A := -genD ^ 2) ((deepPeriod * t) • genP0)) =
      ((deepOffset : ℤ) + padicValInt 11 t : ℤ) := by
  rw [mul_comm, mul_smul]
  exact (zCoord_zsmul_eq_mul_unit_K0 (p := 11) (by decide) elevenPrime dvd_rfl first_mem
    first_depth.choose_spec.2 ht).2.1

/-- The indices at depth `deepOffset + L` are exactly a principal ideal of `ℤ`. -/
theorem deep_mem_iff (L : ℕ) (d : ℤ) :
    d • genP0 ∈ Ek 11 elevenPrime ((deepOffset : ℤ) + L) ↔ deepPeriod * 11 ^ L ∣ d := by
  constructor
  · intro hd
    obtain ⟨t, rfl⟩ := (first_iff d).mp ⟨hd.1, one_le_val_zCoord (vP_genA_nonneg _ _) hd.1⟩
    by_cases ht : t = 0
    · rw [ht, mul_zero]; exact dvd_zero _
    have hv := hd.2
    rw [mul_depth ht, WithTop.coe_le_coe] at hv
    have hL : L ≤ padicValInt 11 t := by omega
    apply mul_dvd_mul_left
    have hpow : (11 : ℕ) ^ L ∣ t.natAbs :=
      dvd_trans (pow_dvd_pow 11 hL) pow_padicValNat_dvd
    simpa using Int.natCast_dvd.mpr hpow
  · rintro ⟨t, rfl⟩
    rw [mul_comm _ t, mul_smul]
    apply AddSubgroup.zsmul_mem
    have hv := mul_depth (t := 11 ^ L) (by positivity)
    have hp : padicValInt 11 (11 ^ L) = L := by
      rw [padicValInt, Int.natAbs_pow, show (11 : ℤ).natAbs = 11 by decide,
        padicValNat.prime_pow]
    rw [hp] at hv
    exact ⟨((first_iff _).mpr (dvd_mul_right _ _)).1, hv.ge⟩

/-- Inertness gives twice the local valuation, including the zero convention of `vp`. -/
theorem norm_val_eleven (x : K0) :
    padicValRat 11 (QuadraticAlgebra.norm x) = 2 * vp 11 x := by
  by_cases hx : x = 0
  · simp [hx, vp_zero]
  have hs : star x ≠ 0 := by rwa [ne_eq, star_eq_zero]
  have hc : ((QuadraticAlgebra.norm x : ℚ) : K0) = x * star x := by
    rw [← eq_ratCast (algebraMap ℚ K0), QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have hv := vp_star elevenPrime x
  rw [show star (11 : Zs) = 11 from star_natCast 11] at hv
  rw [← vp_ratCast (p := 11) (by decide) elevenPrime dvd_rfl, hc, vp_mul elevenPrime hx hs,
    ← hv, two_mul]

/-- The norm inequality is exactly the depth condition away from the identity. -/
private theorem affine_depth_iff {x y : K0} (h : genCurve.toAffine.Nonsingular x y)
    {k : ℤ} (hk : 1 ≤ k) :
    padicValRat 11 (QuadraticAlgebra.norm x) ≤ -4 * k ↔
      WeierstrassCurve.Affine.Point.some x y h ∈ Ek 11 elevenPrime k := by
  rw [norm_val_eleven]
  by_cases hx : vP 11 elevenPrime x < 0
  · obtain ⟨N, -, hN, -, -, hz, -⟩ := formal_val_x_y (vP_genA_nonneg _ _) h hx
    have h0 : x ≠ 0 := by
      intro he; rw [he, AddValuation.map_zero] at hx; exact not_top_lt hx
    rw [vP_apply _ h0, WithTop.coe_eq_coe] at hN
    constructor
    · intro hv
      exact ⟨hx, le_trans (WithTop.coe_le_coe.mpr (show k ≤ N by omega)) hz.ge⟩
    · intro hm
      have : k ≤ N := WithTop.coe_le_coe.mp (le_trans hm.2 hz.le)
      omega
  · constructor
    · intro hv
      have h0 : x ≠ 0 := by intro he; rw [he, vp_zero] at hv; omega
      rw [vP_apply _ h0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hx
      omega
    · exact fun hm => (hx hm.1).elim

/-- Quadratic norm of the abscissa, zero at the identity. -/
def xNorm (P : Fin 5 → ℚ) : ℚ := P 1 ^ 2 - 2 * P 2 ^ 2

private theorem code_depth_iff {k : ℤ} (hk : 1 ≤ k) (P : genCurve.toAffine.Point) :
    padicValRat 11 (xNorm (pointCode P)) ≤ -4 * k ↔ P ≠ 0 ∧ P ∈ Ek 11 elevenPrime k := by
  rcases P with _ | ⟨x, y, h⟩
  · change padicValRat 11 (xNorm (pointCode 0)) ≤ -4 * k ↔ (0 : genCurve.toAffine.Point) ≠ 0 ∧ _
    rw [pointCode_zero, show xNorm ![1, 0, 0, 0, 0] = 0 by norm_num [xNorm], padicValRat.zero]
    exact iff_of_false (by omega) (fun hh => hh.1 rfl)
  · have hN : xNorm (pointCode (.some x y h)) = QuadraticAlgebra.norm x := by
      rw [pointCode_some, K0.norm_eq]; rfl
    rw [hN, affine_depth_iff h hk]
    exact ⟨fun hh => ⟨(by intro he; cases he), hh⟩, And.right⟩

/-- Bare norm criterion. No extra test at zero is required, since the cutoff is negative. -/
theorem xNorm_iff (L : ℕ) (d : ℤ) :
    padicValRat 11 (xNorm (iota d)) ≤ -4 * ((deepOffset : ℤ) + L) ↔
      d ≠ 0 ∧ deepPeriod * 11 ^ L ∣ d := by
  have hk : 1 ≤ (deepOffset : ℤ) + L := by have := deepOffset_pos; omega
  rw [iota, code_depth_iff hk, deep_mem_iff]
  exact and_congr ⟨fun h he => h (by rw [he]; exact zero_smul ℤ genP0),
    zsmul_genP0_ne_zero⟩ Iff.rfl

private theorem val_eleven : padicValRat 11 11 = 1 := padicValRat.self (p := 11) (by decide)

/-- An odd valuation and an even valuation cannot cancel. At `q = 0` the reciprocal
has valuation `-1`, so the same test also excludes a zero norm. -/
private theorem reciprocal_iff (q : ℚ) :
    0 ≤ padicValRat 11 (11 + q ^ 2)⁻¹ ↔ q ≠ 0 ∧ padicValRat 11 q ≤ 0 := by
  rw [padicValRat.inv]
  by_cases hq : q = 0
  · rw [hq, zero_pow (by decide : 2 ≠ 0), add_zero, val_eleven]
    simp
  have hne : padicValRat 11 11 ≠ padicValRat 11 (q ^ 2) := by
    rw [val_eleven, padicValRat.pow]; norm_num; omega
  rw [padicValRat.add_eq_min (by positivity) (by norm_num) (pow_ne_zero 2 hq) hne,
    val_eleven, padicValRat.pow, and_iff_right hq]
  norm_num
  omega

/-- Rational expression in entries 1 and 2 of a point code. -/
def testCode (L : ℕ) (P : Fin 5 → ℚ) : ℚ :=
  (11 + ((11 : ℚ) ^ (4 * (deepOffset + L)) * xNorm P) ^ 2)⁻¹

theorem testCode_pos (L : ℕ) (P : Fin 5 → ℚ) : 0 < testCode L P := by
  unfold testCode
  positivity

theorem testCode_iff (L : ℕ) (P : Fin 5 → ℚ) :
    0 ≤ padicValRat 11 (testCode L P) ↔
      padicValRat 11 (xNorm P) ≤ -4 * ((deepOffset : ℤ) + L) := by
  rw [testCode, reciprocal_iff]
  by_cases h : xNorm P = 0
  · rw [h, mul_zero, padicValRat.zero]
    have := deepOffset_pos
    exact iff_of_false (fun hh => hh.1 rfl) (by omega)
  have hpow : (11 : ℚ) ^ (4 * (deepOffset + L)) ≠ 0 := by positivity
  rw [and_iff_right (mul_ne_zero hpow h), padicValRat.mul hpow h, padicValRat.pow, val_eleven]
  push_cast
  omega

/-- An index test with a single 11-integrality condition and no side conditions. -/
def Test (L : ℕ) (d : ℤ) : ℚ := testCode L (iota d)

theorem test_iff (L : ℕ) (d : ℤ) :
    0 ≤ padicValRat 11 (Test L d) ↔ d ≠ 0 ∧ deepPeriod * 11 ^ L ∣ d :=
  (testCode_iff L (iota d)).trans (xNorm_iff L d)

theorem test_bound {L : ℕ} {d : ℤ} (h : 0 ≤ padicValRat 11 (Test L d)) :
    (11 : ℕ) ^ L ≤ d.natAbs := by
  obtain ⟨hd, hm⟩ := (test_iff L d).mp h
  have hdiv : (11 : ℤ) ^ L ∣ d := dvd_trans (dvd_mul_left _ _) hm
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natCast_dvd.mp (by simpa using hdiv))

theorem test_multiples (L : ℕ) {n : ℤ} (hn : n ≠ 0) :
    0 ≤ padicValRat 11 (Test L (deepPeriod * 11 ^ L * n)) := by
  rw [test_iff]
  exact ⟨mul_ne_zero (mul_ne_zero deepPeriod_pos.ne' (by positivity)) hn, dvd_mul_right _ _⟩

theorem exists_test (L : ℕ) : ∃ d : ℤ, 0 < d ∧ 0 ≤ padicValRat 11 (Test L d) := by
  have hp : 0 < deepPeriod * 11 ^ L := mul_pos deepPeriod_pos (by positivity)
  exact ⟨_, hp, (test_iff _ _).mpr ⟨hp.ne', dvd_rfl⟩⟩

#print axioms deep_mem_iff
#print axioms xNorm_iff
#print axioms testCode_pos
#print axioms testCode_iff
#print axioms test_iff
#print axioms test_bound
#print axioms test_multiples
#print axioms exists_test

end
end ZInQ.Marker
