import ZInQKernel.Multiplication.Completeness.AP.Completeness
import ZInQKernel.Multiplication.Soundness.FiniteBox
import ZInQKernel.Compiler.Translation.NaturalCode
import ZInQKernel.Hypotheses.HeightExists

/-!
# Multiplication with a guard chosen after the height constant

The multiplication template of the kernel's syntax takes its guard `T` as a parameter
(`Syntax.multiplyTemplate I c_* ℓ T`). The main theorems use the fixed guard `T = (48 A_ht)¹³` of the
manuscript, where `A_ht = H₆(D)` is the constant of hypothesis H (`SixContactMin`). This file proves
the multiplication statement M (`Translation.MultiplicationExact`) at the guard `(48 m)¹³`, for any
natural number `m ≥ 1` with `h(u) ≤ m · M_{S_mul}(u)²⁴` on `ℚ \ 𝒞`. So M holds at some guard as soon as
the six-contact estimate holds with some constant (`SixContactMinExists`,
`Hypotheses/HeightExists.lean`).

Soundness is the finite-box deduction `Mult.finite_box_of_heights` at `A = m`, which the kernel
already states for every `A ≥ 1`, and the guard at `(48 m)¹³`. Completeness does not involve the guard:
a true triple has a height certificate by `Mult.multiply_complete_AP` (from pole completeness and the
slope representation of route AP), and every guard passes true triples.

Ported from `bounded/QualitativeMultiplication.lean` of nasqret/z-in-q-lean (commit `de33a32d`,
Apache 2.0); see `ThirdParty/ZInQLeanQualitative/NOTICE.md`. Changes: the namespace; the slope
representation is a hypothesis here, so that this file does not import the vendored Green–Tao library;
the source's deduction of pole completeness from a rank statement of Route K is left out.
-/

namespace ZInQ.Qualitative

open ZInQ.Syntax

/-- The six-contact estimate at the multiplication prime set with coefficient `C`:
`h(u) ≤ C · M_{S_mul}(u)²⁴` for every `u ∈ ℚ \ 𝒞`. -/
def UniformHeight (C : ℝ) : Prop :=
  ∀ t : ℚ, t ∉ contactSet → ratHeight t ≤ C * (contactSupport Mult.S_mul t : ℝ) ^ 24

/-- `SixContactMinExists` says that the six-contact estimate holds with some coefficient. -/
theorem sixContactMinExists_iff_exists_uniformHeight :
    SixContactMinExists ↔ ∃ C : ℝ, UniformHeight C := Iff.rfl

/-- The coefficient can be taken to be a natural number `m ≥ 1`. -/
theorem exists_nat_uniformHeight (h : SixContactMinExists) :
    ∃ m : ℕ, 1 ≤ m ∧ UniformHeight (m : ℝ) :=
  exists_nat_of_sixContactMinExists h

/-- The radius of the box that contains every accepted false triple: `(48 m)¹³`. -/
def guardCutoff (m : ℕ) : ℤ := (48 * (m : ℤ)) ^ 13

/-- The local congruences bound the height of each slope of a false triple. -/
private theorem slope_bound {m : ℕ} (height : UniformHeight (m : ℝ)) (n : Fin 3 → ℤ)
    (hf : n 0 * n 1 - n 2 ≠ 0) {t : ℚ}
    (slope : Mult.SlopePred t (Syntax.ell : ℚ) (Mult.certShifts n)) :
    ratHeight t ≤ (m : ℝ) * |((n 0 * n 1 - n 2 : ℤ) : ℝ)| ^ ((24 : ℝ) / 25) := by
  have outside (p : ℕ) (hp : p.Prime) (hs : p ∉ Mult.S_mul) :
      324 < p ∧ ¬ (p : ℤ) ∣ (Syntax.cstar : ℤ) ∧ padicValRat p (Syntax.ell : ℚ) = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h324, hc, -, -⟩ := Mult.not_mem_S_mul hp hs
    exact ⟨h324, by exact_mod_cast hc,
      Mult.padicValRat_ell_of_not_mem fun hb => hs (Mult.S_b_subset_S_mul hb)⟩
  exact (Mult.slope_height_le_of (Nat.cast_nonneg m) height outside n hf slope).2

/-- **The finite box at the coefficient `m`.** If `n₁n₂ ≠ n₃` and the height certificate accepts the
codes `ι(nᵢ)` with the shifts `(c_*, c_*n₁, c_*n₂, c_*n₃)`, then `|nᵢ| < (48 m)¹³`. -/
theorem finite_box {m : ℕ} (hm : 1 ≤ m) (height : UniformHeight (m : ℝ))
    (n : Fin 3 → ℤ) (hf : n 0 * n 1 ≠ n 2)
    (cert : Mult.HeightCert (fun i => iota (n i)) (Syntax.ell : ℚ) (Mult.certShifts n)) :
    ∀ i, |n i| < guardCutoff m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨A, b, hb, hQ⟩ := cert
  have entries (k : Fin 9) : ∃ t₁ t₂ t₃ : ℚ, t₁ + t₂ + t₃ = Mult.nineQ A b k ∧
      ∀ t ∈ ({t₁, t₂, t₃} : Set ℚ),
        ratHeight t ≤ (m : ℝ) * |((n 0 * n 1 - n 2 : ℤ) : ℝ)| ^ ((24 : ℝ) / 25) := by
    obtain ⟨s, hsum, hs⟩ := hQ k
    refine ⟨s 0, s 1, s 2, hsum, fun t ht => ?_⟩
    rcases ht with rfl | rfl | rfl
    · exact slope_bound height n (sub_ne_zero.mpr hf) (hs 0)
    · exact slope_bound height n (sub_ne_zero.mpr hf) (hs 1)
    · exact slope_bound height n (sub_ne_zero.mpr hf) (hs 2)
  have box := Mult.finite_box_of_heights hm' n (sub_ne_zero.mpr hf) fun i => by
    obtain ⟨hb0, e₀, e₁⟩ := hb i
    refine ⟨A i 0, A i 1, b i, hb0, e₀, e₁, ?_⟩
    obtain ⟨⟨k₀, h₀⟩, ⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := Mult.nineQ_surj A b i
    intro Q hQm
    rcases hQm with rfl | rfl | rfl
    · rw [← h₀]; exact entries k₀
    · rw [← h₁]; exact entries k₁
    · rw [← h₂]; exact entries k₂
  intro i
  have hi := box i
  have hcut : ((guardCutoff m : ℤ) : ℝ) = (48 * (m : ℝ)) ^ 13 := by simp [guardCutoff]
  rw [← hcut] at hi
  exact_mod_cast hi

/-- **The multiplication statement M at the guard `(48 m)¹³`.** If `m ≥ 1` and
`h(u) ≤ m · M_{S_mul}(u)²⁴` on `ℚ \ 𝒞`, then under pole completeness and the slope representation of
route AP the multiplication template with the guard `(48 m)¹³` accepts `(Y₁, Y₂, Y₃) ∈ (ℚ⁵)³` exactly
when `(Y₁, Y₂, Y₃) = (ι(a), ι(b), ι(ab))` for some integers `a`, `b`. -/
theorem multiplication_exact {m : ℕ} (hm : 1 ≤ m) (height : UniformHeight (m : ℝ))
    (hPC : PoleCompleteness) (slopes : Mult.SlopeRepresentationAP) :
    Translation.MultiplicationExact specConstructors FixedConst.cstar.value FixedConst.ell.value
      (guardCutoff m) := by
  intro P Q R
  change (multiplyTemplate specConstructors _ _ (guardCutoff m)).Rel (codes3 P Q R) ↔ _
  rw [FixedConst.value_cstar, FixedConst.value_ell,
    Mult.multiply_rel_iff_cert specConstructors _ Mult.spec_scalar_cstar_rel_iff]
  constructor
  · rintro ⟨n, rfl, rfl, rfl, cert, guard⟩
    by_cases hf : n 0 * n 1 = n 2
    · exact ⟨n 0, n 1, rfl, rfl, by rw [hf]⟩
    have codes : (![iota (n 0), iota (n 1), iota (n 2)] : Fin 3 → Fin 5 → ℚ) =
        fun i => iota (n i) := by funext i; fin_cases i <;> rfl
    rw [codes] at cert
    exact False.elim (Mult.guard_false_triple specConstructors _ rfl n
      (fun i => (finite_box hm height n hf cert i).le) hf guard)
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    -- A true triple has a height certificate, whatever the guard.
    have original := Mult.multiply_complete_AP hPC slopes a b
    rw [FixedConst.value_cstar, FixedConst.value_ell,
      Mult.multiply_rel_iff_cert specConstructors _ Mult.spec_scalar_cstar_rel_iff] at original
    obtain ⟨n, e₀, e₁, e₂, cert, -⟩ := original
    exact ⟨n, e₀, e₁, e₂, cert, Mult.guard_true_triple specConstructors _ rfl a b⟩

end ZInQ.Qualitative
