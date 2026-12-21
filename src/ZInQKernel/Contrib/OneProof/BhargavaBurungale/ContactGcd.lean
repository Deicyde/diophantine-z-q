import ZInQKernel.Contrib.OneProof.BhargavaBurungale.Contacts

namespace ZInQ.BhargavaBurungale

/-- A linear contact factor is coprime to the primitive denominator. -/
private theorem lin_coprime_den (a : ℤ) (b : ℕ) (r : ℤ) (h : a.natAbs.Coprime b) :
    (a + r * (b : ℤ)).natAbs.Coprime b := by
  have hg := Int.gcd_add_mul_left_left (b : ℤ) a r
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hg
  exact (show Nat.gcd (a + r * (b : ℤ)).natAbs b = 1 by
    rw [mul_comm r, hg]; exact h.gcd_eq_one)

private theorem gcd_lin_dvd (a : ℤ) (b : ℕ) (r s : ℤ) (h : a.natAbs.Coprime b) :
    (a + r * (b : ℤ)).natAbs.gcd (a + s * (b : ℤ)).natAbs ∣ (r - s).natAbs := by
  let x : ℤ := a + r * (b : ℤ)
  let y : ℤ := a + s * (b : ℤ)
  let d : ℕ := x.natAbs.gcd y.natAbs
  have hd₁ : (d : ℤ) ∣ x := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_left _ _)
  have hd₂ : (d : ℤ) ∣ y := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_right _ _)
  have hprod : d ∣ (r - s).natAbs * b := by
    have hsub := Int.dvd_sub hd₁ hd₂
    have heq : x - y = (r - s) * (b : ℤ) := by dsimp only [x, y]; ring
    rw [heq] at hsub
    have hnat := Int.natAbs_dvd_natAbs.mpr hsub
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hnat
  have hdC : d.Coprime b :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) (lin_coprime_den a b r h)
  exact hdC.dvd_of_dvd_mul_right hprod

private theorem gcd_triple_left_dvd (a b c d : ℕ) :
    Nat.gcd (a * b * c) d ∣ Nat.gcd a d * Nat.gcd b d * Nat.gcd c d :=
  (Nat.gcd_mul_left_dvd_mul_gcd d (a * b) c).trans
    (Nat.mul_dvd_mul (Nat.gcd_mul_left_dvd_mul_gcd d a b) dvd_rfl)

private theorem gcd_triple_right_dvd (d a b c : ℕ) :
    Nat.gcd d (a * b * c) ∣ Nat.gcd d a * Nat.gcd d b * Nat.gcd d c := by
  simpa only [Nat.gcd_comm] using gcd_triple_left_dvd a b c d

/-- A fixed integer divisible by all nine mixed contact differences, counted with multiplicity. -/
def contactGcdConstant : ℕ := (15 * 24 * 60) * (5 * 4 * 40) * (15 * 6 * 30)

/-- For primitive homogeneous coordinates the two cubic products have uniformly bounded gcd. -/
theorem gcd_contact_cubics_dvd (a : ℤ) (b : ℕ) (h : a.natAbs.Coprime b) :
    Nat.gcd (a * (a + 20 * (b : ℤ)) * (a + 30 * (b : ℤ))).natAbs
      ((a + 15 * (b : ℤ)) * (a + 24 * (b : ℤ)) * (a + 60 * (b : ℤ))).natAbs ∣
      contactGcdConstant := by
  have hp : ∀ r s : ℤ, (a + r * (b : ℤ)).natAbs.gcd (a + s * (b : ℤ)).natAbs ∣
      (r - s).natAbs := fun r s => gcd_lin_dvd a b r s h
  let L (r : ℤ) := (a + r * (b : ℤ)).natAbs
  have hrow (r : ℤ) : (L r).gcd (L 15 * L 24 * L 60) ∣
      (r - 15).natAbs * (r - 24).natAbs * (r - 60).natAbs :=
    (gcd_triple_right_dvd ..).trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (hp r 15) (hp r 24)) (hp r 60))
  have hbase := (gcd_triple_left_dvd (L 0) (L 20) (L 30) (L 15 * L 24 * L 60)).trans
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (hrow 0) (hrow 20)) (hrow 30))
  norm_num [L, Int.natAbs_mul, contactGcdConstant] at hbase ⊢
  exact hbase

private theorem gcd_mul_args_dvd (X Y c d : ℕ) (hX : X ∣ c) (hY : Y ∣ d) :
    Nat.gcd X Y ∣ Nat.gcd c d :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left X Y).trans hX) ((Nat.gcd_dvd_right X Y).trans hY)

/-- A uniform bound for the gcd of the two positive summands in the contact identity. -/
theorem gcd_scaled_contact_dvd (F G : ℕ) (h : F.gcd G ∣ contactGcdConstant) :
    (243 * F ^ 2).gcd (100 * G ^ 2) ∣ 24300 * contactGcdConstant ^ 4 := by
  have ha : 243 * F ^ 2 ∣ 24300 * F ^ 2 :=
    Nat.mul_dvd_mul (show 243 ∣ (24300 : ℕ) by decide) dvd_rfl
  have hb : 100 * G ^ 2 ∣ 24300 * G ^ 2 :=
    Nat.mul_dvd_mul (show 100 ∣ (24300 : ℕ) by decide) dvd_rfl
  apply (gcd_mul_args_dvd _ _ _ _ ha hb).trans
  rw [Nat.gcd_mul_left, pow_two F, pow_two G]
  apply Nat.mul_dvd_mul_left
  have hstep : F.gcd (G * G) ∣ contactGcdConstant * contactGcdConstant := by
    calc
      _ ∣ F.gcd G * F.gcd G := by
        simpa only [Nat.gcd_comm] using Nat.gcd_mul_left_dvd_mul_gcd F G G
      _ ∣ _ := Nat.mul_dvd_mul h h
  apply (Nat.gcd_mul_left_dvd_mul_gcd (G * G) F F).trans
  simpa only [show contactGcdConstant ^ 4 =
    (contactGcdConstant * contactGcdConstant) * (contactGcdConstant * contactGcdConstant) by ring] using
    Nat.mul_dvd_mul hstep hstep

end ZInQ.BhargavaBurungale
