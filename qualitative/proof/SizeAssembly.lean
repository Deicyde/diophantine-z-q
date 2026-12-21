import ZInQKernel.Qualitative.Headline
import ZInQKernel.Size.Majorants.Bound
import ZInQKernel.Compiler.NodeBound.Check

/-!
# One polynomial with simultaneous size bounds

We track an explicit witness type and a bound on total degree and coefficient
norm through every substitution, conjunction and projection. Template levels
7, 2 and 235 become 239 after the two sums of squares. Multiplying by the
six contact factors brings the level to 240, which is below the budget 256.

Adapted from the variable-count extension of the Deicyde fork's
ZInQKernel/Qualitative/{FinitePolynomial,Headline}.lean, originally ported
from nasqret/z-in-q-lean at de33a32d. Apache License 2.0.
-/

namespace ZInQ.DegreeBound

open ZInQ.Syntax ZInQ.Qualitative ZInQ.Size MvPolynomial
open ZInQ.Compiler.Universal (precisionCircuitOf)

private noncomputable abbrev evaluate {ι : Type} (x : ι → ℚ) :=
  eval₂Hom (Int.castRingHom ℚ) x

/-- An integer polynomial with visible coordinates indexed by `ι` and a fixed family of existentially
quantified rational coordinates cuts out `R`. -/
def WithWitnesses {ι : Type} (B h : ℕ) (W : Type) (R : (ι → ℚ) → Prop) : Prop :=
  ∃ P : MvPolynomial (ι ⊕ W) ℤ, Maj B h P ∧ ∀ a : ι → ℚ,
    (∃ w : W → ℚ, eval₂ (Int.castRingHom ℚ) (Sum.elim a w) P = 0) ↔ R a

private theorem evaluate_rename {ι κ : Type} (f : ι → κ) (p : MvPolynomial ι ℤ)
    (x : κ → ℚ) (y : ι → ℚ) (h : ∀ i, x (f i) = y i) :
    evaluate x (rename f p) = evaluate y p := by
  rw [evaluate, eval₂Hom_rename]
  exact congrArg (fun z => eval₂Hom (Int.castRingHom ℚ) z p) (funext h)

namespace WithWitnesses

variable {B h k : ℕ}

/-- The relation of an existential polynomial `τ` of the kernel's syntax, with its parameters read
from the coordinates `f`. Variables of `τ.poly` beyond the declared witnesses evaluate to zero, as in
`ExPoly.Rel`. -/
theorem template {ι : Type} (τ : ExPoly) (f : Fin τ.params → ι)
    (hB : 2 ^ 20 ≤ B) (hτ : Maj B h τ.poly) :
    WithWitnesses B h (Fin τ.witnesses) (fun a => τ.Rel (a ∘ f)) := by
  classical
  let subst (i : ℕ) : MvPolynomial (ι ⊕ Fin τ.witnesses) ℤ :=
    if h : i < τ.params then X (.inl (f ⟨i, h⟩))
    else if h' : i - τ.params < τ.witnesses then X (.inr ⟨i - τ.params, h'⟩) else 0
  refine ⟨bind₁ subst τ.poly, Maj.bind₁_of_maj_zero hτ ?_, ?_⟩
  · intro i _
    unfold subst
    split_ifs
    · exact Maj.X _
    · exact Maj.X _
    · exact Maj.zero 0 (one_le_of_two_pow_twenty_le hB)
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

theorem congr {ι W : Type} {R S : (ι → ℚ) → Prop} (hr : WithWitnesses B h W R)
    (e : ∀ a, R a ↔ S a) : WithWitnesses B h W S := by
  obtain ⟨p, hpMaj, hp⟩ := hr
  exact ⟨p, hpMaj, fun a => (hp a).trans (e a)⟩

/-- A conjunction: over `ℚ`, `p² + q² = 0` exactly when `p = 0` and `q = 0`, and the two sets of
witnesses are kept apart. -/
theorem conj {ι U V : Type} {R S : (ι → ℚ) → Prop}
    (hr : WithWitnesses B h U R) (hs : WithWitnesses B k V S) (hB : 2 ^ 20 ≤ B) :
    WithWitnesses B (max h k + 2) (U ⊕ V) (fun a => R a ∧ S a) := by
  classical
  obtain ⟨p, hpMaj, hp⟩ := hr
  obtain ⟨q, hqMaj, hq⟩ := hs
  let left : ι ⊕ U → ι ⊕ (U ⊕ V) := Sum.map id Sum.inl
  let right : ι ⊕ V → ι ⊕ (U ⊕ V) := Sum.map id Sum.inr
  refine ⟨(rename left p)^2 + (rename right q)^2, ?_, ?_⟩
  · have hB1 := one_le_of_two_pow_twenty_le hB
    have hl := (Maj.rename left hpMaj).mono (le_max_left h k) hB1
    have hr' := (Maj.rename right hqMaj).mono (le_max_right h k) hB1
    rw [sq, sq]
    exact Maj.add hB (Maj.mul hB hl hl) (Maj.mul hB hr' hr') |>.mono
      (by simp only [max_self]; omega) hB1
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
theorem project {κ W : Type} [Fintype κ] [Fintype W] {R : (Unit ⊕ κ → ℚ) → Prop} (hr : WithWitnesses B h W R) :
    ∃ p : MvPolynomial (Fin (Fintype.card (κ ⊕ W) + 1)) ℤ, Maj B h p ∧ ∀ q : ℚ,
      (∃ w : Fin (Fintype.card (κ ⊕ W)) → ℚ, eval₂ (Int.castRingHom ℚ) (Fin.cons q w) p = 0) ↔
        ∃ u : κ → ℚ, R (Sum.elim (fun _ => q) u) := by
  classical
  obtain ⟨p, hpMaj, hp⟩ := hr
  let n := Fintype.card (κ ⊕ W)
  let e : κ ⊕ W ≃ Fin n := Fintype.equivFin _
  let f : (Unit ⊕ κ) ⊕ W → Fin (n + 1) :=
    Sum.elim (Sum.elim (fun _ => 0) (fun c => (e (.inl c)).succ)) (fun k => (e (.inr k)).succ)
  refine ⟨rename f p, Maj.rename f hpMaj, ?_⟩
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

end WithWitnesses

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


/-- Each template contributes its own disjoint block of witnesses. -/
private abbrev Witnesses (T : ℤ) (m : ℕ) :=
  Fin (test T).witnesses ⊕ (Fin (scale m).witnesses ⊕
    Fin (getEx (precisionLibrary T) 2).witnesses)

private theorem close_count (T : ℤ) :
    (getEx (precisionLibrary T) 2).witnesses ≤ 292890196199 := by
  let c : ℤ := Compiler.Universal.c3
  have h := specIntegers_variableCount_le
    (precisionShape_of Compiler.NodeCheck.haltingAddMulBound c)
  rw [specIntegers_variableCount_eq] at h
  rw [precisionLibrary, getEx_specLib_witnesses _ _ _ _ _ _ (i := 2) (by decide)]
  change (specClose (precisionCircuitOf c) c).witnessCount ≤ 292890196199
  rw [specClose_witnessCount]
  omega

private theorem witness_count (T : ℤ) (m : ℕ) :
    Fintype.card (Codes ⊕ Witnesses T m) ≤ 292890231497 := by
  simp only [Codes, Witnesses, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    test, scale, valueTestTemplate_witnesses, scalarTemplate_witnesses]
  have h := close_count T
  omega

set_option maxHeartbeats 1000000 in
private theorem joint_polynomial (T : ℤ) (m : ℕ) {B : ℕ} (hB : 2 ^ 20 ≤ B)
    (hu : Maj B 7 (test T).poly) (hv : Maj B 2 (scale m).poly)
    (hw : Maj B 235 (getEx (precisionLibrary T) 2).poly) :
    WithWitnesses B 239 (Witnesses T m) (Joint T m) := by
  let τ := getEx (precisionLibrary T) 2
  have hclose : WithWitnesses B 235 (Fin τ.witnesses) (fun a : Visible → ℚ =>
      CloseAt T (a ∘ code 0) (a ∘ code 2) (a (.inl ()))) := by
    apply (WithWitnesses.template τ (fun k => three 0 2 (Fin.cast (closeParams T) k)) hB hw).congr
    intro a
    rw [closeAt_iff_rel]
    apply Iff.of_eq
    apply congrArg τ.Rel
    funext k
    exact congrFun (eval_three a 0 2) (Fin.cast (closeParams T) k)
  have hscale := (WithWitnesses.template (scale m) (two 1 2) hB hv).congr
    (fun a => (congrArg (scale m).Rel (eval_two a 1 2)).to_iff)
  have htest := (WithWitnesses.template (test T) (three 0 1) hB hu).congr
    (fun a => (congrArg (test T).Rel (eval_three a 0 1)).to_iff)
  unfold Joint Witnesses
  rw [show 239 = max 7 (max 2 235 + 2) + 2 by decide]
  exact htest.conj (hscale.conj hclose hB) hB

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

/-- A single level-one estimate handles the five literal shifts in the exceptional factor. -/
private theorem literal_maj {σ : Type} {B : ℕ} (hB : 2 ^ 20 ≤ B) (n : ℕ) [n.AtLeastTwo]
    (hn : n ≤ 60) : Maj B 1 (OfNat.ofNat n : MvPolynomial σ ℤ) := by
  rw [← map_ofNat (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ) n]
  apply Maj.C
  rw [show (OfNat.ofNat n : ℤ) = ((n : ℕ) : ℤ) from rfl, Int.natAbs_natCast]
  have h6 : 6 ≤ B ^ 8 :=
    (show 6 ≤ 2 ^ 20 by decide).trans (hB.trans (Nat.le_self_pow (by decide) _))
  exact hn.trans ((show 60 ≤ 2 ^ 6 by decide).trans
    (Nat.pow_le_pow_right (by decide) h6))

private theorem exceptional_maj {k B : ℕ} (hB : 2 ^ 20 ≤ B) :
    Maj B 7 (exceptional (k := k)) := by
  have x : Maj B 0 (X (0 : Fin (k + 1)) : MvPolynomial _ ℤ) := Maj.X _
  have f (n : ℕ) [n.AtLeastTwo] (hn : n ≤ 60) :
      Maj B 2 (X (0 : Fin (k + 1)) + OfNat.ofNat n : MvPolynomial _ ℤ) :=
    Maj.add hB x (literal_maj hB n hn)
  have h1 := Maj.mul hB x (f 15 (by decide))
  have h2 := Maj.mul hB h1 (f 20 (by decide))
  have h3 := Maj.mul hB h2 (f 24 (by decide))
  have h4 := Maj.mul hB h3 (f 30 (by decide))
  exact Maj.mul hB h4 (f 60 (by decide))

/-- The height bound, exact multiplication and precision give one bounded polynomial. -/
theorem bounded_of_uniformHeight {m B D : ℕ} (hm : 1 ≤ m) (hH : UniformHeight (m : ℝ))
    (hPC : PoleCompleteness) (slopes : Mult.SlopeRepresentationAP)
    (hB : 2 ^ 20 ≤ B) (hcap : B ^ 2048 ≤ D)
    (hu : Maj B 7 (valueTestTemplate specConstructors FixedConst.cstar.value FixedConst.ell.value
      (guardCutoff m)).poly)
    (hv : Maj B 2 (scalarTemplate specConstructors (m : ℤ)).poly)
    (hw : Maj B 235 (getEx (precisionLibrary (guardCutoff m)) 2).poly) :
    ∃ n : ℕ, n + 1 ≤ 292890231498 ∧ ∃ P : MvPolynomial (Fin (n + 1)) ℤ,
      P.totalDegree ≤ D ∧ (∀ a, (P.coeff a).natAbs ≤ 2 ^ D) ∧ ∀ q : ℚ,
      (∃ w : Fin n → ℚ, eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔
        ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨P, hpMaj, hPdef⟩ := (joint_polynomial (guardCutoff m) m hB hu hv hw).project
  have hsize : Maj B 256 (exceptional * P) :=
    (Maj.mul hB (exceptional_maj hB) hpMaj).mono (by decide) (one_le_of_two_pow_twenty_le hB)
  obtain ⟨hd, hc⟩ := maj_two_fifty_six hsize
  refine ⟨_, Nat.succ_le_succ (witness_count (guardCutoff m) m), exceptional * P,
    hd.trans hcap, fun a => (natAbs_coeff_le_l1 _ a).trans
      (hc.trans (AmbientPow.natPow_le_natPow_right (by decide) hcap)), ?_⟩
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

end ZInQ.DegreeBound
