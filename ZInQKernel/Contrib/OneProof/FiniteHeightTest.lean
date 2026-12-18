import ZInQKernel.Hypotheses.HeightExists

/-!
# A finite test for the fixed six-contact inequality

Fix a specific logarithmic estimate with coefficient `C`. If the required
inequality fails then `H₆(D) M²³ < C` and the height is strictly less than
`C²`. Thus it suffices to test a finite box of reduced fractions, and within
that box one can discard all large supports. No effectiveness or smallness
of `C` is implicit in this statement.
-/

namespace ZInQ.HeightBox

/-- The logarithmic estimate with its coefficient visible. -/
def Bound (C : ℝ) : Prop := ∀ u : ℚ, u ∉ contactSet →
  ratHeight u ≤ C * (1 + Real.log (contactSupport Mult.S_mul u : ℝ))

/-- The candidate parameters for an exception, with the stated `C`. -/
def candidates (C : ℝ) : Set ℚ := {u | u ∉ contactSet ∧
  max u.num.natAbs u.den ≤ ⌈Real.exp (C ^ 2)⌉₊ ∧
  heightH6 (heightD : ℝ) * (contactSupport Mult.S_mul u : ℝ) ^ 23 < C}

private theorem height_lower : (1 : ℝ) ≤ heightH6 (heightD : ℝ) := by
  rw [← Compiler.Precision.A0_eq_heightH6]
  exact Nat.one_le_cast.mpr Compiler.Precision.A0_pos

private theorem numerical {A M h C : ℝ} (hA : 1 ≤ A) (hm : 1 ≤ M) (hc : 0 ≤ C)
    (hh : h ≤ C * (1 + Real.log M)) (hf : A * M ^ 24 < h) :
    A * M ^ 23 < C ∧ h < C ^ 2 := by
  have hp : 0 < M := by linarith
  have hupper := hh.trans (mul_le_mul_of_nonneg_left
    (show 1 + Real.log M ≤ M by linarith [Real.log_le_sub_one_of_pos hp]) hc)
  have h23 : A * M ^ 23 < C := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_assoc, ← pow_succ]
    exact hf.trans_le hupper
  have hmc : M < C := lt_of_le_of_lt ((le_self_pow₀ hm (by decide : (23 : ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hA)) h23
  exact ⟨h23, hupper.trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_left hmc (hp.trans hmc))⟩

/-- The box uses only ordinary integer numerators and positive denominators. -/
theorem finite_candidates (C : ℝ) : (candidates C).Finite := by
  let N := ⌈Real.exp (C ^ 2)⌉₊
  have h := ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).prod (Set.finite_Icc 1 N)).image
    (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2)
  refine h.subset fun u hu => ?_
  have hnum : u.num.natAbs ≤ N := (max_le_iff.mp hu.2.1).1
  have hden : u.den ≤ N := (max_le_iff.mp hu.2.1).2
  refine ⟨(u.num, u.den), ⟨?_, ⟨u.den_pos, hden⟩⟩, u.num_div_den⟩
  change -(N : ℤ) ≤ u.num ∧ u.num ≤ (N : ℤ)
  omega

/-- A failure is in the box, with the support cutoff at exponent 23. -/
theorem mem_candidates_of_failure {C : ℝ} (hc : 0 ≤ C) (hb : Bound C)
    {u : ℚ} (hu : u ∉ contactSet)
    (hf : heightH6 (heightD : ℝ) * (contactSupport Mult.S_mul u : ℝ) ^ 24 < ratHeight u) :
    u ∈ candidates C := by
  have hm : (1 : ℝ) ≤ contactSupport Mult.S_mul u :=
    Nat.one_le_cast.mpr (contactSupport_pos _ _)
  obtain ⟨h23, hh⟩ := numerical height_lower hm hc (hb u hu) hf
  refine ⟨hu, ?_, h23⟩
  have hp : 0 < max |(u.num : ℝ)| (u.den : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast u.den_pos : (0 : ℝ) < u.den) (le_max_right _ _)
  have hbound := ((Real.log_lt_iff_lt_exp hp).mp hh).le.trans (Nat.le_ceil _)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  exact hbound

/-- For a given bound coefficient the residual test is genuinely finite. -/
theorem sixContactMin_iff {C : ℝ} (hc : 0 ≤ C) (hb : Bound C) :
    SixContactMin ↔ ∀ u ∈ candidates C,
      ratHeight u ≤ heightH6 (heightD : ℝ) * (contactSupport Mult.S_mul u : ℝ) ^ 24 := by
  refine ⟨fun h u hu => h u hu.1, fun h u hu => ?_⟩
  by_contra! hf
  exact (not_le.mpr hf) (h u (mem_candidates_of_failure hc hb hu hf))

/-- The qualitative input controls all but finitely many instances of the
*fixed* estimate. This alone does not settle the remaining instances. -/
theorem finite_failures (h : LogContactMin) :
    {u : ℚ | u ∉ contactSet ∧ heightH6 (heightD : ℝ) * (contactSupport Mult.S_mul u : ℝ) ^ 24 <
      ratHeight u}.Finite := by
  obtain ⟨C, hC⟩ := h
  have hb : Bound (max C 0) := by
    intro u hu
    have hm : (1 : ℝ) ≤ contactSupport Mult.S_mul u := Nat.one_le_cast.mpr (contactSupport_pos _ _)
    exact (hC u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [Real.log_nonneg hm]))
  exact (finite_candidates _).subset fun _ hu =>
    mem_candidates_of_failure (le_max_right C 0) hb hu.1 hu.2

end ZInQ.HeightBox

#print axioms ZInQ.HeightBox.finite_candidates
#print axioms ZInQ.HeightBox.sixContactMin_iff
#print axioms ZInQ.HeightBox.finite_failures
