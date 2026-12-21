import ZInQKernel.Hypotheses.HeightMin

/-!
# Hypothesis H with an existential constant

`SixContactMin` (`Hypotheses/HeightMin.lean`) bounds the height of every `u ∈ ℚ \ 𝒞` by the fixed
constant `H₆(D)` times `M_{S_mul}(u)²⁴`. This file states two bounds whose constant is
existentially quantified:

* `SixContactMinExists`: for some `A`, `h(u) ≤ A · M_{S_mul}(u)²⁴` for every `u ∈ ℚ \ 𝒞`, which is
  `SixContactMin` with its constant quantified;
* `LogContactMin`: for some `C`, `h(u) ≤ C · (1 + log M_{S_mul}(u))` for every `u ∈ ℚ \ 𝒞`.

Each of `SixContactMin` and `LogContactMin` implies `SixContactMinExists`
(`sixContactMinExists_of_sixContactMin`, `sixContactMinExists_of_logContactMin`), and the
constant of `SixContactMinExists` can be taken to be a natural number `K ≥ 1`
(`exists_nat_of_sixContactMinExists`).

## Trust

The file assumes nothing: it defines the two statements and proves the three implications.
-/

namespace ZInQ

/-- **Hypothesis H with an existential constant.** For some `A` and every `u ∈ ℚ \ 𝒞`,
`h(u) ≤ A · M_{S_mul}(u)²⁴`: `SixContactMin` with its constant `H₆(D)` quantified. -/
def SixContactMinExists : Prop :=
  ∃ A : ℝ, ∀ u : ℚ, u ∉ contactSet → ratHeight u ≤ A * (contactSupport Mult.S_mul u : ℝ) ^ 24

/-- **The logarithmic height bound.** For some `C` and every `u ∈ ℚ \ 𝒞`,
`h(u) ≤ C · (1 + log M_{S_mul}(u))`. -/
def LogContactMin : Prop :=
  ∃ C : ℝ, ∀ u : ℚ, u ∉ contactSet →
    ratHeight u ≤ C * (1 + Real.log (contactSupport Mult.S_mul u : ℝ))

/-- `SixContactMin` gives `SixContactMinExists`, with `A = H₆(D)`. -/
theorem sixContactMinExists_of_sixContactMin (hH : SixContactMin) : SixContactMinExists :=
  ⟨heightH6 (heightD : ℝ), hH⟩

/-- `LogContactMin` gives `SixContactMinExists`, with `A = max(C, 0)`: `M_{S_mul}(u) ≥ 1`, and
`1 + log M ≤ M ≤ M²⁴` for `M ≥ 1`. -/
theorem sixContactMinExists_of_logContactMin (hL : LogContactMin) : SixContactMinExists := by
  obtain ⟨C, hC⟩ := hL
  refine ⟨max C 0, fun u hu => ?_⟩
  have h1 : (1 : ℝ) ≤ (contactSupport Mult.S_mul u : ℝ) :=
    Nat.one_le_cast.2 (contactSupport_pos Mult.S_mul u)
  have hlog :
      1 + Real.log (contactSupport Mult.S_mul u : ℝ) ≤ (contactSupport Mult.S_mul u : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)]
  calc ratHeight u ≤ C * (1 + Real.log (contactSupport Mult.S_mul u : ℝ)) := hC u hu
    _ ≤ max C 0 * (1 + Real.log (contactSupport Mult.S_mul u : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith [Real.log_nonneg h1])
    _ ≤ max C 0 * (contactSupport Mult.S_mul u : ℝ) ^ 24 :=
      mul_le_mul_of_nonneg_left (hlog.trans (le_self_pow₀ h1 (by norm_num))) (le_max_right C 0)

/-- The constant of `SixContactMinExists` can be taken to be a natural number `K ≥ 1`, namely
`K = max(1, ⌈A⌉)`. -/
theorem exists_nat_of_sixContactMinExists (h : SixContactMinExists) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ u : ℚ, u ∉ contactSet →
      ratHeight u ≤ (K : ℝ) * (contactSupport Mult.S_mul u : ℝ) ^ 24 := by
  obtain ⟨A, hA⟩ := h
  refine ⟨max 1 ⌈A⌉₊, le_max_left _ _, fun u hu => (hA u hu).trans ?_⟩
  have hK : A ≤ ((max 1 ⌈A⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil A).trans (Nat.cast_le.2 (le_max_right _ _))
  exact mul_le_mul_of_nonneg_right hK (pow_nonneg (Nat.cast_nonneg _) _)

end ZInQ
