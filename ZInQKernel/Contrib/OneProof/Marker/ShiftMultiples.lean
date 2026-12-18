import ZInQKernel.Assembly.Local.TestCompleteness

/-!
# Local tests with a prescribed divisor of the shift

This strengthens the construction of `Assembly.test_complete` by taking a
further multiple of the common deep point. In particular the main branch
can restrict the shift to any prescribed subgroup of finite index.
-/

namespace ZInQ.Marker
open Assembly Mult Compiler.Precision

/-- Every positive multiple of a suitable shift passes the local tests.
The pole witnesses and the real approximation may depend on the multiple. -/
theorem local_test_multiples (hPC : PoleCompleteness) (n : ℤ) (hn : (n : ℚ) ∉ contactSet) :
    ∃ r : ℤ, 1 ≤ r ∧ ∀ κ : ℤ, 1 ≤ κ → r ∣ κ → Test n κ n := by
  classical
  set F := sixF n with hFdef
  have hF0 : F ≠ 0 := by
    have := contactPoly_ne_zero_iff.mpr hn
    rw [contactPoly_intCast] at this
    exact_mod_cast this
  set Z : ℤ := 2730 ^ 6 * F with hZdef
  have hZ0 : Z ≠ 0 := mul_ne_zero (by norm_num) hF0
  let η : ℚ := if 0 < F then 1 else -1
  have hη : η ^ 2 = 1 := by unfold η; split_ifs <;> norm_num
  set R₀ : ℕ := Z.natAbs with hR₀def
  have hR₀ : (R₀ : ℚ) = testR₀ η n := by
    rw [hR₀def, Nat.cast_natAbs, Int.cast_abs, testR₀, contactPoly_intCast, hZdef]
    unfold η
    push_cast
    split_ifs with h
    · rw [abs_of_pos (by positivity)]; ring
    · have : (F : ℚ) < 0 := by exact_mod_cast (lt_of_le_of_ne (not_lt.mp h) hF0)
      rw [abs_of_neg (by nlinarith)]; ring
  have hR₀1 : 1 < R₀ := by
    rw [hR₀def, hZdef, Int.natAbs_mul]
    have : 1 ≤ F.natAbs := Int.natAbs_pos.mpr hF0
    have h6 : (2730 ^ 6 : ℤ).natAbs = 2730 ^ 6 := by norm_num
    rw [h6]; nlinarith
  have hR₀Zs : (R₀ : Zs) ≠ 0 := by
    intro h; have := congrArg QuadraticAlgebra.re h; simp at this; omega
  let Ps := (UniqueFactorizationMonoid.factors (R₀ : Zs)).toFinset
  let N : ℤ := 1 + ∑ π ∈ Ps, vp π (F : K0)
  have hnn : ∀ π ∈ Ps, 0 ≤ vp π (F : K0) := fun π hp =>
    vp_nonneg_intCast (UniqueFactorizationMonoid.prime_of_factor π
      (Multiset.mem_toFinset.mp hp)) F
  have hN1 : 1 ≤ N := le_add_of_nonneg_right (Finset.sum_nonneg hnn)
  obtain ⟨r, hr, hm⟩ := exists_common_smul_mem_Ek Ps N hN1
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro κ hκ hk
  have hdeep : ∀ (π : Zs) (hπ : Prime π), π ∣ ((2730 ^ 6 * sixF n : ℤ) : Zs) →
      ∃ N' : ℤ, 1 ≤ N' ∧ vp π (sixF n : K0) ≤ N' ∧ κ • genP0 ∈ Ek π hπ N' := by
    intro π hπ hπZ
    have hπR : π ∣ (R₀ : Zs) := dvd_intCast_iff_natAbs.mp hπZ
    obtain ⟨π₁, hπ₁, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hR₀Zs hπ.irreducible hπR
    have hp := UniqueFactorizationMonoid.prime_of_factor π₁ hπ₁
    have hmem : π₁ ∈ Ps := Multiset.mem_toFinset.mpr hπ₁
    refine ⟨N, hN1, ?_, ?_⟩
    · rw [vp_eq_of_associated hassoc]
      exact (Finset.single_le_sum hnn hmem).trans (le_add_of_nonneg_left zero_le_one)
    · obtain ⟨a, rfl⟩ := hk
      rw [mul_comm]
      exact (Ek_congr hπ hp hassoc N _).mpr (hm π₁ hmem hp a)
  let C := testC n κ n (2 * κ) (2 * κ * n)
  obtain ⟨q, hcop, ha0, hW, hΘ, hpos, hhalf⟩ := poleInput_real R₀ hR₀1 C
  rw [hR₀] at ha0 hW hΘ hpos hhalf
  have hq : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2730 ^ 6 * sixF n → 0 ≤ padicValRat p q :=
    fun _ hp hpZ => padicValRat_nonneg_of_coprime hcop hp (Int.natCast_dvd.mp hpZ)
  obtain ⟨h2, h3, hsq⟩ := poleInput_local hn hη hκ hdeep hq ha0 hW hΘ
  refine ⟨by omega, hn, 2 * κ, 2 * κ * n, η, q, by omega, by omega, hη, ha0, hW,
    hΘ, hPC _ hsq hpos hhalf ?_⟩
  intro p hp
  change 4 ≤ padicValRat p (testB n κ n η q (2 * κ) (2 * κ * n))
  simp only [poleS0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h2
  · have := h3 3 (by simp); omega
  · have := h3 5 (by simp); omega
  · have := h3 7 (by simp); omega
  · have := h3 13 (by simp); omega

end ZInQ.Marker

#print axioms ZInQ.Marker.local_test_multiples
