import ZInQKernel.MainGreenTao

/-!
# Two slopes for a genuine multiplication triple

Center the reflected shifts of Proposition AP at the target itself. The two
slopes then have the prescribed sum without a third, constant summand.
-/

namespace ZInQ.Marker

open Mult

/-- One progression covers the shifts of both numerators, up to sign. -/
theorem two_good_slopes (A : ℤ) :
    ∃ x y : ℚ, x + y = A ∧ GoodSlopeAP 0 x ∧ GoodSlopeAP 0 y := by
  let hi := max 1 (A + 60)
  let lo := min (-60) (A - 1)
  have h₁ : 1 ≤ hi := le_max_left _ _
  have h₂ : A + 60 ≤ hi := le_max_right _ _
  have h₃ : lo ≤ -60 := min_le_left _ _
  have h₄ : lo ≤ A - 1 := min_le_right _ _
  obtain ⟨p, v, hp, hv, hprog⟩ :=
    goodPrimeAP_of_greenTaoDense greenTaoDense Density.goodPrimeDensity (hi - lo).toNat
  let u : ℤ := p + hi * v
  let w : ℤ := A * v - u
  have hvZ : (0 : ℤ) < v := by exact_mod_cast hv
  have hvQ : (v : ℚ) ≠ 0 := by positivity
  have hterm (c : ℤ) (hl : lo ≤ c) (hh : c ≤ hi) :
      GoodSlopePrime (u - c * v).natAbs ∧ ∀ q ∈ S_b, q < (u - c * v).natAbs := by
    have e : u - c * v = ((p + (hi - c).toNat * v : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      unfold u
      ring
    rw [e, Int.natAbs_natCast]
    exact hprog (hi - c).toNat (by omega)
  have good (z : ℤ) (hz : ∀ c ∈ patternShifts, GoodSlopePrime (z - c * v).natAbs ∧
      ∀ q ∈ S_b, q < (z - c * v).natAbs) (hF : 0 < contactPoly ((z : ℚ) / ((v : ℤ) : ℚ))) :
      GoodSlopeAP 0 ((z : ℚ) / ((v : ℤ) : ℚ)) :=
    goodSlopeAP_of_progression z v hvZ (fun c hc => ⟨(hz c hc).1.1, (hz c hc).2⟩)
      (fun c hc => (hz c (contactInts_sub_patternShifts hc)).1) hF
  have hgt : (hi : ℚ) < (u : ℚ) / ((v : ℤ) : ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast hvZ)]
    unfold u
    push_cast
    have : (0 : ℚ) < p := by exact_mod_cast hp
    linarith
  have hw : (w : ℚ) / ((v : ℤ) : ℚ) = A - (u : ℚ) / ((v : ℤ) : ℚ) := by
    unfold w
    push_cast
    field_simp
  refine ⟨_, _, ?_, good u ?_ ?_, good w ?_ ?_⟩
  · rw [hw]; ring
  · intro c hc
    have := mem_patternShifts_bounds hc
    exact hterm c (by omega) (by omega)
  · apply contactPoly_pos_of_pos
    have : (1 : ℚ) ≤ hi := by exact_mod_cast h₁
    linarith
  · intro c hc
    have := mem_patternShifts_bounds hc
    have e : w - c * v = -(u - (A - c) * v) := by unfold w; ring
    rw [e, Int.natAbs_neg]
    exact hterm (A - c) (by omega) (by omega)
  · apply contactPoly_pos_of_lt
    rw [hw]
    have : (A : ℚ) + 60 ≤ hi := by exact_mod_cast h₂
    linarith

/-- Every integer is a sum of two certified slopes for the same true triple. -/
theorem two_slopes (hPC : ZInQ.PoleCompleteness) (a b A : ℤ) :
    ∃ x y : ℚ, x + y = A ∧
      ZInQ.Mult.SlopePred x ZInQ.Syntax.ell (ZInQ.Mult.certShifts ![a, b, a * b]) ∧
      ZInQ.Mult.SlopePred y ZInQ.Syntax.ell (ZInQ.Mult.certShifts ![a, b, a * b]) := by
  obtain ⟨x, y, hsum, hx, hy⟩ := two_good_slopes A
  exact ⟨x, y, hsum, slope_complete_AP hPC a b hx, slope_complete_AP hPC a b hy⟩

/-- Put any six integer numerators and three integer denominators into the
certificate's order. No coprimality or sign conditions are needed here. -/
theorem two_slopes_nine (hPC : PoleCompleteness) (a b : ℤ)
    (B : Fin 3 → ℤ) (A : Fin 3 → Fin 2 → ℤ) (k : Fin 9) :
    ∃ x y : ℚ, x + y = nineQ (fun i j => (A i j : ℚ)) (fun i => (B i : ℚ)) k ∧
      SlopePred x Syntax.ell (certShifts ![a, b, a * b]) ∧
      SlopePred y Syntax.ell (certShifts ![a, b, a * b]) := by
  let z := ![A 0 0, A 0 1, B 0, A 1 0, A 1 1, B 1, A 2 0, A 2 1, B 2]
  have hz : nineQ (fun i j => (A i j : ℚ)) (fun i => (B i : ℚ)) k = (z k : ℚ) := by
    fin_cases k <;> rfl
  rw [hz]
  exact two_slopes hPC a b (z k)

/-- One nonzero integer clears an entire finite family, as does every multiple. -/
theorem slope_common_den {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ d : ℤ, D ∣ d → ∀ i, ∃ z : ℤ, (d : ℚ) * q i = z := by
  let f := fun i => ((q i).den : ℤ)
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro i _
    unfold f
    exact_mod_cast (q i).den_ne_zero
  · intro d hd i
    obtain ⟨m, rfl⟩ := (Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans hd
    refine ⟨m * (q i).num, ?_⟩
    rw [mul_comm (f i), Int.cast_mul, mul_assoc, Int.cast_mul]
    unfold f
    rw [Int.cast_natCast, Rat.den_mul_eq_num]

/-- The integer witnesses for a prescribed rational vector of relative scales,
with two slopes for each of the nine certificate entries. -/
def ScaledTwoSlopes (a b : ℤ) (r : Fin 3 → ℚ) (d : ℤ) : Prop :=
  ∃ (B : Fin 3 → ℤ) (A : Fin 3 → Fin 2 → ℤ),
    (∀ i, (B i : ℚ) = d * r i) ∧ (∀ i, B i ≠ 0) ∧
    (∀ i, (B i : ℚ) * iota (![a, b, a * b] i) 1 = A i 0 ∧
      (B i : ℚ) * iota (![a, b, a * b] i) 2 = A i 1) ∧
    ∀ k : Fin 9, ∃ x y : ℚ,
      x + y = nineQ (fun i j => (A i j : ℚ)) (fun i => (B i : ℚ)) k ∧
      SlopePred x Syntax.ell (certShifts ![a, b, a * b]) ∧
      SlopePred y Syntax.ell (certShifts ![a, b, a * b])

/-- Choose the common scale once. Every nonzero multiple, of either sign,
still gives integral witnesses with two slopes per entry. -/
theorem two_slopes_complete_multiples (hPC : PoleCompleteness) (a b : ℤ)
    (r : Fin 3 → ℚ) (hr : ∀ i, r i ≠ 0) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ d : ℤ, D ∣ d → d ≠ 0 → ScaledTwoSlopes a b r d := by
  let Y := fun i : Fin 3 => iota (![a, b, a * b] i)
  let q := fun p : Fin 3 × Fin 3 =>
    ![r p.1, r p.1 * Y p.1 1, r p.1 * Y p.1 2] p.2
  obtain ⟨D, hD, hclear⟩ := slope_common_den q
  refine ⟨D, hD, ?_⟩
  intro d hd hd0
  choose z hz using hclear d hd
  let B := fun i => z (i, 0)
  let A := fun i => ![z (i, 1), z (i, 2)]
  have hB (i : Fin 3) : (B i : ℚ) = d * r i := (hz (i, 0)).symm
  refine ⟨B, A, hB, ?_, ?_, two_slopes_nine hPC a b B A⟩
  · intro i
    apply (Int.cast_ne_zero (α := ℚ)).mp
    rw [hB]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd0) (hr i)
  · intro i
    rw [hB, mul_assoc, mul_assoc]
    exact ⟨hz (i, 1), hz (i, 2)⟩

/-- In particular the common clearing scale itself suffices. -/
theorem two_slopes_complete (hPC : PoleCompleteness) (a b : ℤ)
    (r : Fin 3 → ℚ) (hr : ∀ i, r i ≠ 0) :
    ∃ D : ℤ, D ≠ 0 ∧ ScaledTwoSlopes a b r D := by
  obtain ⟨D, hD, h⟩ := two_slopes_complete_multiples hPC a b r hr
  exact ⟨D, hD, h D (dvd_refl D) hD⟩

#print axioms two_good_slopes
#print axioms two_slopes
#print axioms two_slopes_nine
#print axioms slope_common_den
#print axioms two_slopes_complete_multiples
#print axioms two_slopes_complete

end ZInQ.Marker
