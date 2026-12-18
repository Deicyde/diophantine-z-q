import ZInQKernel.Contrib.OneProof.Marker.IndexGuard

/-!
# A polynomial for the auxiliary index test

Use the five point-code parameters and fourteen rational witnesses. Clear
the positive denominator in the integrality test; this costs no variable
for a reciprocal. There is no index quantifier in this template.
-/

namespace ZInQ.Marker
open Syntax MvPolynomial

noncomputable section

/-- The integer literal in the auxiliary test. -/
def scale (L : ℕ) : ℕ := 11 ^ (4 * (deepOffset + L))

private def denominator (L : ℕ) : Syntax.Poly :=
  11 + (C (scale L : ℤ) * (X 1 ^ 2 - 2 * X 2 ^ 2)) ^ 2

private def poleInput : Syntax.Poly :=
  11 * (2730 ^ 2 * (X 5 ^ 2 + 11 * X 6 ^ 2) * (1 - 11 * X 7 ^ 2)) ^ 2

/-- `a,c,t` occupy positions 5,6,7. The eleven pole witnesses follow. -/
def gatePoly (L : ℕ) : Syntax.Poly :=
  (X 5 * denominator L - (1 + 11 * X 6)) ^ 2 +
    polePolyOf poleInput (fun i => X (i.val + 8)) (X 14) (X 15) (X 16) (X 17) (X 18) ^ 2

def gateTemplate (L : ℕ) : ExPoly := ⟨5, 14, gatePoly L⟩

theorem gateTemplate_witnesses (L : ℕ) : (gateTemplate L).witnesses = 14 := rfl

theorem gateTemplate_wf (L : ℕ) : (gateTemplate L).WF := by
  change VarsIn (gatePoly L) (fun i => i < 19)
  have hp : VarsIn poleInput (fun i => i < 19) := by unfold poleInput; scope
  have hb : ArgsIn (fun i : Fin 6 => X (i.val + 8)) (fun i => i < 19) := by
    intro i
    exact VarsIn.X (by omega)
  have hP := VarsIn.polePoly hp hb (VarsIn.X (i := 14) (by decide))
    (VarsIn.X (i := 15) (by decide)) (VarsIn.X (i := 16) (by decide))
    (VarsIn.X (i := 17) (by decide)) (VarsIn.X (i := 18) (by decide))
  unfold gatePoly denominator
  scope

private theorem two_sq (x y : ℚ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x]⟩
  · rintro ⟨rfl, rfl⟩; norm_num

private theorem eval_pole (v : ℕ → ℚ) :
    ev v (polePolyOf poleInput (fun i => X (i.val + 8)) (X 14) (X 15) (X 16) (X 17) (X 18)) =
    polePoly (11 * (2730 ^ 2 * (v 5 ^ 2 + 11 * v 6 ^ 2) * (1 - 11 * v 7 ^ 2)) ^ 2)
      (fun i => v (i.val + 8)) (v 14) (v 15) (v 16) (v 17) (v 18) := by
  simp only [poleInput, polePolyOf, poleBS, poleM, poleH, poleT1, poleT2, polePoly, map_mul,
    map_add, map_sub, map_pow, map_one, map_ofNat, ev_X, Fin.sum_univ_six]

private theorem clear (D a b : ℚ) (hd : 0 < D) : a * D = b ↔ D⁻¹ * b = a := by
  rw [← div_eq_inv_mul, div_eq_iff hd.ne', eq_comm]

private theorem eval_gate (L : ℕ) (P : Fin 5 → ℚ) (w : Fin 14 → ℚ) :
    ev (assign 5 14 P w) (gatePoly L) = 0 ↔
    testCode L P * (1 + 11 * w 1) = w 0 ∧
    polePoly (11 * (2730 ^ 2 * (w 0 ^ 2 + 11 * w 1 ^ 2) * (1 - 11 * w 2 ^ 2)) ^ 2)
      (fun i => w ⟨i.val + 3, by omega⟩) (w 9) (w 10) (w 11) (w 12) (w 13) = 0 := by
  rw [gatePoly, map_add, map_pow, map_pow, two_sq, eval_pole, map_sub, sub_eq_zero,
    map_mul, ev_X, denominator, map_add, map_ofNat, map_pow, map_mul, ev_C,
    map_sub, map_pow, ev_X, map_mul, map_ofNat, map_pow, ev_X, map_add, map_one, map_mul,
    map_ofNat, ev_X, scale, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  apply and_congr
  · rw [testCode, xNorm]
    exact clear _ _ _ (by positivity)
  · apply iff_of_eq
    congr 2
    funext i
    fin_cases i <;> rfl

/-- The rational zero projection is precisely the guard, even off the curve. -/
theorem gateTemplate_iff (L : ℕ) (P : Fin 5 → ℚ) :
    (gateTemplate L).Rel P ↔ indexGuard L P := by
  change (∃ w : Fin 14 → ℚ, ev (assign 5 14 P w) (gatePoly L) = 0) ↔ _
  simp only [eval_gate]
  constructor
  · rintro ⟨w, hw, hp⟩
    exact ⟨_, _, _, hw, _, _, _, _, _, _, hp⟩
  · rintro ⟨a, c, t, ha, b, e, z, r₁, r₂, u, hp⟩
    refine ⟨![a, c, t, b 0, b 1, b 2, b 3, b 4, b 5, e, z, r₁, r₂, u], ha, ?_⟩
    convert hp using 2
    · rfl
    · funext i; fin_cases i <;> rfl
    all_goals rfl

theorem gateTemplate_iota (hp : PoleCompleteness) (L : ℕ) (d : ℤ) :
    (gateTemplate L).Rel (iota d) ↔ d ≠ 0 ∧ deepPeriod * 11 ^ L ∣ d :=
  (gateTemplate_iff _ _).trans (indexGuard_iff hp _ _)

end
end ZInQ.Marker

#print axioms ZInQ.Marker.gateTemplate_wf
#print axioms ZInQ.Marker.gateTemplate_iff
#print axioms ZInQ.Marker.gateTemplate_iota
