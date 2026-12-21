import ZInQKernel.Qualitative.FinitePolynomial
import ZInQKernel.Qualitative.Precision
import ZInQKernel.Target

/-!
# The headline from a six-contact estimate with any constant

`ZInQ.Headline` (`ZInQKernel/Target.lean`) says that `ℤ` is a Diophantine subset of `ℚ`: the integers
are the first coordinates of the rational zeros of one polynomial with integer coefficients. This
file proves it from

* `SixContactMinExists`: for some `A`, `h(u) ≤ A · M_{S_mul}(u)²⁴` on `ℚ \ 𝒞`
  (`Hypotheses/HeightExists.lean`), in place of hypothesis H with its fixed constant `H₆(D)`;
* `PoleCompleteness`, the manuscript's Theorem 5.2;
* `Mult.SlopeRepresentationAP`, the slope representation of route AP, which is proved in Lean from
  Szemerédi's theorem in the primes and Proposition D (`ZInQKernel/MainQualitative.lean` supplies it).

The polynomial is not the manuscript's `P_*`. Round `A` up to a natural number `m ≥ 1`. The relation

  `Joint(q; N, K, K') = Rel_{value.test}(N, K, q) ∧ Rel_{S_m}(K, K') ∧ Rel_close(N, K', q)`,

with the multiplication guard `(48 m)¹³` in the first and third relations, holds for some
`N, K, K' ∈ ℚ⁵` exactly when `q ∈ ℤ ∖ 𝒞` (`Qualitative.main_iff`). Each of the three relations is the
relation of one existential polynomial of the kernel's syntax, a conjunction is a sum of squares, and
the six contact values `𝒞 = {0, -15, -20, -24, -30, -60}` are added by the factor
`X₀ (X₀ + 15)(X₀ + 20)(X₀ + 24)(X₀ + 30)(X₀ + 60)`. The number of variables, the degree and the
coefficients depend on `m`, and nothing here bounds them: this proves `Headline`, not `FrozenTarget`.

Ported from `bounded/IntegerPolynomial.lean` of nasqret/z-in-q-lean (commit `de33a32d`, Apache 2.0);
see `ThirdParty/ZInQLeanQualitative/NOTICE.md`. Changes: the namespace; the conclusion is the kernel's
`Headline`; the hypotheses are the kernel's `SixContactMinExists`, pole completeness and the slope
representation, where the source takes a rank statement of Route K.
-/

namespace ZInQ.Qualitative

open ZInQ.Syntax MvPolynomial

private abbrev Codes := Fin 3 × Fin 5
private abbrev Visible := Unit ⊕ Codes

private def code (i : Fin 3) (j : Fin 5) : Visible := .inr (i, j)

private def two (i j : Fin 3) : Fin 10 → Visible := Fin.append (code i) (code j)
private def three (i j : Fin 3) : Fin 11 → Visible := Fin.append (two i j) ![.inl ()]

private theorem eval_two (a : Visible → ℚ) (i j : Fin 3) :
    a ∘ two i j = Fin.append (a ∘ code i) (a ∘ code j) := by
  funext k
  fin_cases k <;> rfl

private theorem eval_three (a : Visible → ℚ) (i j : Fin 3) :
    a ∘ three i j = Fin.append (Fin.append (a ∘ code i) (a ∘ code j)) ![a (.inl ())] := by
  funext k
  fin_cases k <;> rfl

private noncomputable abbrev test (T : ℤ) :=
  valueTestTemplate specConstructors FixedConst.cstar.value FixedConst.ell.value T

private noncomputable abbrev scale (m : ℕ) := scalarTemplate specConstructors (m : ℤ)

/-- The joint relation on the distinguished rational `a (.inl ())` and three point codes: the value
test of the first two codes, the fixed scalar `m` from the second code to the third, and Close of the
first and third codes. -/
private def Joint (T : ℤ) (m : ℕ) (a : Visible → ℚ) : Prop :=
  (test T).Rel (Fin.append (Fin.append (a ∘ code 0) (a ∘ code 1)) ![a (.inl ())]) ∧
  (scale m).Rel (Fin.append (a ∘ code 1) (a ∘ code 2)) ∧
    CloseAt T (a ∘ code 0) (a ∘ code 2) (a (.inl ()))

private theorem joint_polynomial (T : ℤ) (m : ℕ) : PolynomialRelation (Joint T m) := by
  let τ := getEx (precisionLibrary T) 2
  have hclose : PolynomialRelation (fun a : Visible → ℚ =>
      CloseAt T (a ∘ code 0) (a ∘ code 2) (a (.inl ()))) := by
    apply (PolynomialRelation.template τ (fun k => three 0 2 (Fin.cast (closeParams T) k))).congr
    intro a
    rw [closeAt_iff_rel]
    apply Iff.of_eq
    apply congrArg τ.Rel
    funext k
    exact congrFun (eval_three a 0 2) (Fin.cast (closeParams T) k)
  have hscale := (PolynomialRelation.template (scale m) (two 1 2)).congr
    (fun a => (congrArg (scale m).Rel (eval_two a 1 2)).to_iff)
  have htest := (PolynomialRelation.template (test T) (three 0 1)).congr
    (fun a => (congrArg (test T).Rel (eval_three a 0 1)).to_iff)
  exact htest.conj (hscale.conj hclose)

private def pack (N K K' : Fin 5 → ℚ) (c : Codes) : ℚ :=
  ![N, K, K'] c.1 c.2

/-- The joint relation, with the three codes quantified, holds exactly at the integers outside `𝒞`. -/
private theorem off_contacts {m : ℕ} (hm : 1 ≤ m) (hH : UniformHeight (m : ℝ))
    (hPC : PoleCompleteness) (slopes : Mult.SlopeRepresentationAP) (q : ℚ) :
    (∃ u : Codes → ℚ, Joint (guardCutoff m) m (Sum.elim (fun _ => q) u)) ↔
      ∃ z : ℤ, (z : ℚ) = q ∧ q ∉ contactSet := by
  have hM := multiplication_exact hm hH hPC slopes
  constructor
  · rintro ⟨u, ht, hs, hc⟩
    obtain ⟨z, _, hq, hz⟩ := (main_iff hM hPC hm hH (fun j => u (0, j)) q).1
      ⟨fun j => u (1, j), fun j => u (2, j), ht, hs, hc⟩
    exact ⟨z, hq.symm, hq ▸ hz⟩
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨K, K', ht, hs, hc⟩ := (main_iff hM hPC hm hH (iota z) (z : ℚ)).2 ⟨z, rfl, rfl, hz⟩
    exact ⟨pack (iota z) K K', ht, hs, hc⟩

/-- The polynomial `X₀ (X₀ + 15)(X₀ + 20)(X₀ + 24)(X₀ + 30)(X₀ + 60)`, whose zeros in the first
variable are the six contact values. -/
private noncomputable def exceptional {k : ℕ} : MvPolynomial (Fin (k + 1)) ℤ :=
  X 0 * (X 0 + 15) * (X 0 + 20) * (X 0 + 24) * (X 0 + 30) * (X 0 + 60)

private theorem exceptional_iff {k : ℕ} (q : ℚ) (w : Fin k → ℚ) :
    eval₂ (Int.castRingHom ℚ) (Fin.cons q w) exceptional = 0 ↔ q ∈ contactSet := by
  simp only [exceptional, eval₂_mul, eval₂_add, eval₂_X, eval₂_ofNat, Fin.cons_zero,
    mul_eq_zero, contactSet, Finset.mem_insert, Finset.mem_singleton, add_eq_zero_iff_eq_neg]
  tauto

/-- **The headline from the six-contact estimate with a natural coefficient.** If `m ≥ 1` and
`h(u) ≤ m · M_{S_mul}(u)²⁴` on `ℚ \ 𝒞`, then under pole completeness and the slope representation of
route AP, `ℤ` is a Diophantine subset of `ℚ`. -/
theorem headline_of_uniformHeight {m : ℕ} (hm : 1 ≤ m) (hH : UniformHeight (m : ℝ))
    (hPC : PoleCompleteness) (slopes : Mult.SlopeRepresentationAP) : Headline := by
  obtain ⟨k, P, hPdef⟩ := (joint_polynomial (guardCutoff m) m).project
  refine ⟨k, exceptional * P, ?_⟩
  intro t
  have main := (hPdef t).trans (off_contacts hm hH hPC slopes t)
  constructor
  · rintro ⟨w, hw⟩
    rw [eval₂_mul, mul_eq_zero, exceptional_iff] at hw
    rcases hw with hc | h
    · obtain ⟨z, hz, -⟩ := Assembly.contactSet_int hc
      exact ⟨z, hz⟩
    · obtain ⟨z, hz, -⟩ := main.1 ⟨w, h⟩
      exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    by_cases hc : t ∈ contactSet
    · exact ⟨0, by rw [eval₂_mul, (exceptional_iff t _).2 hc, zero_mul]⟩
    · obtain ⟨w, hw⟩ := main.2 ⟨z, hz, hc⟩
      exact ⟨w, by rw [eval₂_mul, hw, mul_zero]⟩

/-- **The headline from H with an existential constant, PC and the slope representation.** Under
`SixContactMinExists` (for some `A`, `h(u) ≤ A · M_{S_mul}(u)²⁴` on `ℚ \ 𝒞`), pole completeness and the
slope representation of route AP, `ℤ` is a Diophantine subset of `ℚ`. -/
theorem headline_of_sixContactMinExists (hH : SixContactMinExists) (hPC : PoleCompleteness)
    (slopes : Mult.SlopeRepresentationAP) : Headline := by
  obtain ⟨m, hm, hHm⟩ := exists_nat_uniformHeight hH
  exact headline_of_uniformHeight hm hHm hPC slopes

end ZInQ.Qualitative
