import ZInQKernel.Syntax.Language.Basic

/-!
# Relations cut out by one integer polynomial with finitely many rational witnesses

`PolynomialRelation R`, for a relation `R` on `ι → ℚ`, says that there are a finite type `W` and an
integer polynomial `P` in the variables `ι ⊕ W` such that `R a` holds exactly when `P(a, w) = 0` for
some `w : W → ℚ`. The file proves the three closure properties that the qualitative headline needs:

* `PolynomialRelation.template`: the relation of an existential polynomial of the kernel's syntax
  (`Syntax.ExPoly`), with its parameters read from any coordinates;
* `PolynomialRelation.conj`: a conjunction, by a sum of two squares over `ℚ`;
* `PolynomialRelation.project`: when the coordinates are one distinguished rational and finitely many
  others, the others become witnesses, and all witnesses are numbered by `Fin n`.

Nothing here bounds the number of witnesses, the degree or the coefficients.

Ported from `bounded/FinitePolynomial.lean` of nasqret/z-in-q-lean (commit `de33a32d`, Apache 2.0); see
`ThirdParty/ZInQLeanQualitative/NOTICE.md`. The namespace is changed; the proofs are unchanged.
-/

namespace ZInQ.Qualitative

open MvPolynomial ZInQ.Syntax

private noncomputable abbrev evaluate {ι : Type} (x : ι → ℚ) :=
  eval₂Hom (Int.castRingHom ℚ) x

/-- An integer polynomial with visible coordinates indexed by `ι` and a finite set of existentially
quantified rational coordinates cuts out `R`. -/
def PolynomialRelation {ι : Type} (R : (ι → ℚ) → Prop) : Prop :=
  ∃ (W : Type) (_ : Finite W) (P : MvPolynomial (ι ⊕ W) ℤ), ∀ a : ι → ℚ,
    (∃ w : W → ℚ, eval₂ (Int.castRingHom ℚ) (Sum.elim a w) P = 0) ↔ R a

private theorem evaluate_rename {ι κ : Type} (f : ι → κ) (p : MvPolynomial ι ℤ)
    (x : κ → ℚ) (y : ι → ℚ) (h : ∀ i, x (f i) = y i) :
    evaluate x (rename f p) = evaluate y p := by
  rw [evaluate, eval₂Hom_rename]
  exact congrArg (fun z => eval₂Hom (Int.castRingHom ℚ) z p) (funext h)

namespace PolynomialRelation

/-- The relation of an existential polynomial `τ` of the kernel's syntax, with its parameters read
from the coordinates `f`. Variables of `τ.poly` beyond the declared witnesses evaluate to zero, as in
`ExPoly.Rel`. -/
theorem template {ι : Type} (τ : ExPoly) (f : Fin τ.params → ι) :
    PolynomialRelation (fun a => τ.Rel (a ∘ f)) := by
  classical
  let subst (i : ℕ) : MvPolynomial (ι ⊕ Fin τ.witnesses) ℤ :=
    if h : i < τ.params then X (.inl (f ⟨i, h⟩))
    else if h' : i - τ.params < τ.witnesses then X (.inr ⟨i - τ.params, h'⟩) else 0
  refine ⟨Fin τ.witnesses, inferInstance, bind₁ subst τ.poly, ?_⟩
  intro a
  apply exists_congr
  intro w
  change evaluate (Sum.elim a w) (bind₁ subst τ.poly) = 0 ↔
    ev (assign τ.params τ.witnesses (a ∘ f) w) τ.poly = 0
  suffices he : evaluate (Sum.elim a w) (bind₁ subst τ.poly) =
      ev (assign τ.params τ.witnesses (a ∘ f) w) τ.poly by rw [he]
  rw [evaluate, eval₂Hom_bind₁, ev]
  apply congrArg (fun z => eval₂Hom (Int.castRingHom ℚ) z τ.poly)
  funext i
  unfold subst assign
  split_ifs <;> simp

theorem congr {ι : Type} {R S : (ι → ℚ) → Prop} (h : PolynomialRelation R)
    (e : ∀ a, R a ↔ S a) : PolynomialRelation S := by
  obtain ⟨W, hW, p, hp⟩ := h
  exact ⟨W, hW, p, fun a => (hp a).trans (e a)⟩

/-- A conjunction: over `ℚ`, `p² + q² = 0` exactly when `p = 0` and `q = 0`, and the two sets of
witnesses are kept apart. -/
theorem conj {ι : Type} {R S : (ι → ℚ) → Prop}
    (hr : PolynomialRelation R) (hs : PolynomialRelation S) :
    PolynomialRelation (fun a => R a ∧ S a) := by
  classical
  obtain ⟨U, hU, p, hp⟩ := hr
  obtain ⟨V, hV, q, hq⟩ := hs
  let left : ι ⊕ U → ι ⊕ (U ⊕ V) := Sum.map id Sum.inl
  let right : ι ⊕ V → ι ⊕ (U ⊕ V) := Sum.map id Sum.inr
  refine ⟨U ⊕ V, inferInstance, (rename left p)^2 + (rename right q)^2, ?_⟩
  intro a
  have zeros (w : U ⊕ V → ℚ) :
      evaluate (Sum.elim a w) ((rename left p)^2 + (rename right q)^2) = 0 ↔
        evaluate (Sum.elim a (w ∘ Sum.inl)) p = 0 ∧ evaluate (Sum.elim a (w ∘ Sum.inr)) q = 0 := by
    rw [map_add, map_pow, map_pow,
      evaluate_rename left p _ (Sum.elim a (w ∘ Sum.inl)) (by rintro (i|j) <;> rfl),
      evaluate_rename right q _ (Sum.elim a (w ∘ Sum.inr)) (by rintro (i|j) <;> rfl),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hu, hv⟩ := (zeros w).1 hw
    exact ⟨(hp a).1 ⟨_, hu⟩, (hq a).1 ⟨_, hv⟩⟩
  · rintro ⟨hR, hS⟩
    obtain ⟨u, hu⟩ := (hp a).2 hR
    obtain ⟨v, hv⟩ := (hq a).2 hS
    exact ⟨Sum.elim u v, (zeros _).2 ⟨hu, hv⟩⟩

/-- Quantify the coordinates indexed by `κ` and number all witnesses, keeping the distinguished
rational argument at coordinate zero. -/
theorem project {κ : Type} [Finite κ] {R : (Unit ⊕ κ → ℚ) → Prop} (h : PolynomialRelation R) :
    ∃ n : ℕ, ∃ p : MvPolynomial (Fin (n + 1)) ℤ, ∀ q : ℚ,
      (∃ w : Fin n → ℚ, eval₂ (Int.castRingHom ℚ) (Fin.cons q w) p = 0) ↔
        ∃ u : κ → ℚ, R (Sum.elim (fun _ => q) u) := by
  classical
  obtain ⟨W, hW, p, hp⟩ := h
  let _ := Fintype.ofFinite (κ ⊕ W)
  let n := Fintype.card (κ ⊕ W)
  let e : κ ⊕ W ≃ Fin n := Fintype.equivFin _
  let f : (Unit ⊕ κ) ⊕ W → Fin (n + 1) :=
    Sum.elim (Sum.elim (fun _ => 0) (fun c => (e (.inl c)).succ)) (fun k => (e (.inr k)).succ)
  refine ⟨n, rename f p, ?_⟩
  intro q
  have val (w : Fin n → ℚ) : evaluate (Fin.cons q w) (rename f p) =
      evaluate (Sum.elim (Sum.elim (fun _ => q) (fun c => w (e (.inl c))))
        (fun k => w (e (.inr k)))) p := by
    apply evaluate_rename
    rintro ((i|c)|k) <;> simp [f]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, (hp _).1 ⟨_, (val w).symm.trans hw⟩⟩
  · rintro ⟨u, hR⟩
    obtain ⟨v, hv⟩ := (hp _).2 hR
    let w := Sum.elim u v ∘ e.symm
    refine ⟨w, (val w).trans ?_⟩
    simpa [w] using hv

end PolynomialRelation

end ZInQ.Qualitative
