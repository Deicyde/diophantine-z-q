import SolutionDefinitions.Hilbert10Q
import ZInQKernel.Contrib.Hilbert10.Endpoints

/-!
# Hilbert's tenth problem over `ℤ`, for the numbering of the challenge

`cameronfreer/hilbert10` (vendored under `ZInQKernel/Contrib/Hilbert10`) proves the theorem of
Davis, Putnam, Robinson and Matiyasevich and deduces `Hilbert10.not_computablePred_intSolvable`:
no algorithm decides whether a polynomial has an integer zero. Its polynomials are lists of terms
`(c, e)` with an integer coefficient `c` and an exponent vector `e`, standing for `c * ∏ Xᵢ ^ eᵢ`.

The challenge `comparator/Hilbert10Q.lean` names a polynomial by a number of variables `n` and
the number of a list of terms `((a, b), v)`, standing for `(a - b) * ∏ X_{vⱼ}`. This file
translates each kind of code into the other, shows that both translations are primitive recursive
and preserve the existence of an integer zero, and concludes `ZInQ.Hilbert10.Hilbert10Z`.

## Main results

* `ZInQ.Hilbert10.intSolvable_iff_intCodeSolvable`, `ZInQ.Hilbert10.intCodeSolvable_iff_intSolvable`:
  the two translations preserve solvability over `ℤ`.
* `ZInQ.Hilbert10.intCodeSolvable_manyOneEquiv_intSolvable`: the two predicates are many-one
  equivalent.
* `ZInQ.Hilbert10.integers_undecidable`: `Hilbert10Z`.
-/

set_option autoImplicit false

namespace ZInQ.Hilbert10

open MvPolynomial

/-- A polynomial code of `cameronfreer/hilbert10`. Inside `ZInQ.Hilbert10` the bare name
`PolynomialCode` is the challenge's list of terms. -/
local notation "ExponentCode" => _root_.Hilbert10.PolynomialCode

/-! ## The challenge's codes at a list of integers -/

/-- The value at `x` of the polynomial in `n` variables that the list of terms `c` stands for.
Variables past the end of `x` are read as `0`, as are indices `k ≥ n`. -/
def listEval (n : ℕ) (c : PolynomialCode) (x : List ℤ) : ℤ :=
  (c.map fun t => ((t.1.1 : ℤ) - t.1.2) * (t.2.map fun k => if k < n then x.getD k 0 else 0).prod).sum

theorem eval_decodePolynomial {n : ℕ} (c : PolynomialCode) (z : Fin n → ℤ) (x : List ℤ)
    (h : ∀ k (hk : k < n), z ⟨k, hk⟩ = x.getD k 0) :
    eval z (decodePolynomial n c) = listEval n c x := by
  have hv : ∀ k, eval z (codeVariable n k) = if k < n then x.getD k 0 else 0 := by
    intro k
    unfold codeVariable
    split_ifs with hk
    · rw [eval_X, h k hk]
    · rw [map_zero]
  simp only [decodePolynomial, listEval, map_list_sum, List.map_map, Function.comp_def, map_mul,
    eval_C, map_list_prod, hv]

/-- A polynomial named by the challenge has an integer zero exactly when its list of terms
vanishes at some list of integers. -/
theorem intCodeSolvable_iff (a : ℕ × ℕ) :
    IntCodeSolvable a ↔ ∃ x : List ℤ, listEval a.1 (decodeCode a.2) x = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨List.ofFn z, ?_⟩
    rw [← eval_decodePolynomial _ z _ fun k hk => ?_]
    · exact hz
    · simp [List.getD_eq_getElem?_getD, hk]
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x.getD i 0, (eval_decodePolynomial _ _ x fun _ _ => rfl).trans hx⟩

theorem decodeCode_encode (c : PolynomialCode) : decodeCode (Encodable.encode c) = c := by
  simp [decodeCode]

theorem primrec_decodeCode : Primrec decodeCode :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-! ## From the challenge's codes to exponent codes -/

/-- The variable with index `k` among `n` variables; an index `k ≥ n` stands for `0`. -/
def variableCode (n k : ℕ) : ExponentCode :=
  if k < n then .X k else .zero

/-- The exponent code of one term `((a, b), v)`, that is of `(a - b) * ∏ X_{vⱼ}`. -/
def termCode (n : ℕ) (t : (ℕ × ℕ) × List ℕ) : ExponentCode :=
  t.2.foldr (fun k p => (variableCode n k).mul p) (.const ((t.1.1 : ℤ) - t.1.2))

/-- The exponent code of the polynomial in `n` variables that a list of terms stands for. -/
def toExponentCode (n : ℕ) (c : PolynomialCode) : ExponentCode :=
  c.foldr (fun t p => (termCode n t).add p) .zero

theorem evalInt_variableCode (n k : ℕ) (x : List ℤ) :
    (variableCode n k).evalInt x = if k < n then x.getD k 0 else 0 := by
  unfold variableCode
  split_ifs <;> simp

theorem evalInt_termCode (n : ℕ) (t : (ℕ × ℕ) × List ℕ) (x : List ℤ) :
    (termCode n t).evalInt x =
      ((t.1.1 : ℤ) - t.1.2) * (t.2.map fun k => if k < n then x.getD k 0 else 0).prod := by
  obtain ⟨ab, v⟩ := t
  unfold termCode
  induction v with
  | nil => simp
  | cons k v ih =>
    simp only [List.foldr_cons, _root_.Hilbert10.PolynomialCode.evalInt_mul, evalInt_variableCode,
      List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    ring

theorem evalInt_toExponentCode (n : ℕ) (c : PolynomialCode) (x : List ℤ) :
    (toExponentCode n c).evalInt x = listEval n c x := by
  unfold toExponentCode listEval
  induction c with
  | nil => simp
  | cons t c ih =>
    simp only [List.foldr_cons, _root_.Hilbert10.PolynomialCode.evalInt_add, evalInt_termCode,
      List.map_cons, List.sum_cons, ih]

/-- **The translation to exponent codes preserves solvability over `ℤ`.** -/
theorem intCodeSolvable_iff_intSolvable (a : ℕ × ℕ) :
    IntCodeSolvable a ↔ _root_.Hilbert10.IntSolvable (toExponentCode a.1 (decodeCode a.2)) := by
  rw [intCodeSolvable_iff]
  exact exists_congr fun x => by rw [evalInt_toExponentCode]

theorem primrec₂_variableCode : Primrec₂ variableCode :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
    (_root_.Hilbert10.PolynomialCode.primrec_X.comp Primrec.snd) (Primrec.const _)

theorem primrec₂_termCode : Primrec₂ termCode := by
  have hstep : Primrec₂ fun (a : ℕ × (ℕ × ℕ) × List ℕ) (q : ℕ × ExponentCode) =>
      (variableCode a.1 q.1).mul q.2 :=
    _root_.Hilbert10.PolynomialCode.primrec₂_mul.comp
      (primrec₂_variableCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hconst : Primrec fun a : ℕ × (ℕ × ℕ) × List ℕ =>
      _root_.Hilbert10.PolynomialCode.const ((a.2.1.1 : ℤ) - a.2.1.2) :=
    _root_.Hilbert10.PolynomialCode.primrec_const.comp
      (Primrec.int_subNat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  exact Primrec.list_foldr (Primrec.snd.comp Primrec.snd) hconst hstep

theorem primrec₂_toExponentCode : Primrec₂ toExponentCode := by
  have hstep : Primrec₂ fun (a : ℕ × PolynomialCode) (q : ((ℕ × ℕ) × List ℕ) × ExponentCode) =>
      (termCode a.1 q.1).add q.2 :=
    _root_.Hilbert10.PolynomialCode.primrec₂_add.comp
      (primrec₂_termCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const _) hstep

/-- **Solvability over `ℤ` in the challenge's numbering reduces to solvability of exponent
codes.** -/
theorem intCodeSolvable_manyOneReducible_intSolvable :
    IntCodeSolvable ≤₀ _root_.Hilbert10.IntSolvable :=
  ⟨fun a => toExponentCode a.1 (decodeCode a.2),
    (primrec₂_toExponentCode.comp Primrec.fst (primrec_decodeCode.comp Primrec.snd)).to_comp,
    intCodeSolvable_iff_intSolvable⟩

/-! ## From exponent codes to the challenge's codes -/

/-- The exponent vector `e` as a list of variable indices: the index `i` occurs `eᵢ` times. -/
def exponentIndices (e : List ℕ) : List ℕ :=
  (List.range e.length).flatMap fun i => List.replicate (e.getD i 0) i

/-- The challenge's list of terms for an exponent code: the term `(c, e)` becomes
`((c⁺, c⁻), v)`, where `c = c⁺ - c⁻` and `v` lists the index `i` with multiplicity `eᵢ`. -/
def ofExponentCode (p : ExponentCode) : PolynomialCode :=
  p.terms.map fun t => ((t.1.toNat, (-t.1).toNat), exponentIndices t.2)

theorem evalMonomialInt_eq_prod (e : List ℕ) (x : List ℤ) :
    _root_.Hilbert10.PolynomialCode.evalMonomialInt e x =
      ((List.range e.length).map fun i => x.getD i 0 ^ e.getD i 0).prod := by
  induction e generalizing x with
  | nil => simp
  | cons a e ih =>
    cases x with
    | nil =>
      simp [_root_.Hilbert10.PolynomialCode.evalMonomialInt, List.range_succ_eq_map, ih,
        Function.comp_def]
    | cons v x =>
      simp [_root_.Hilbert10.PolynomialCode.evalMonomialInt, List.range_succ_eq_map, ih,
        Function.comp_def]

theorem prod_map_flatMap_replicate (l : List ℕ) (m : ℕ → ℕ) (g : ℕ → ℤ) :
    ((l.flatMap fun i => List.replicate (m i) i).map g).prod = (l.map fun i => g i ^ m i).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

theorem prod_map_exponentIndices {n : ℕ} {e : List ℕ} (he : e.length ≤ n) (x : List ℤ) :
    ((exponentIndices e).map fun k => if k < n then x.getD k 0 else 0).prod =
      _root_.Hilbert10.PolynomialCode.evalMonomialInt e x := by
  rw [exponentIndices, prod_map_flatMap_replicate, evalMonomialInt_eq_prod]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [ite_eq_left (lt_of_lt_of_le (List.mem_range.mp hi) he)]

theorem listEval_ofExponentCode (p : ExponentCode) (x : List ℤ) :
    listEval p.arity (ofExponentCode p) x = p.evalInt x := by
  unfold listEval ofExponentCode _root_.Hilbert10.PolynomialCode.evalInt
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_def, Int.toNat_sub_toNat_neg,
    prod_map_exponentIndices (_root_.Hilbert10.PolynomialCode.length_le_arity ht)]

/-- **The translation to the challenge's numbering preserves solvability over `ℤ`.** -/
theorem intSolvable_iff_intCodeSolvable (p : ExponentCode) :
    _root_.Hilbert10.IntSolvable p ↔
      IntCodeSolvable (p.arity, Encodable.encode (ofExponentCode p)) := by
  rw [intCodeSolvable_iff]
  simp only [decodeCode_encode]
  exact exists_congr fun x => by rw [listEval_ofExponentCode]

theorem primrec_exponentIndices : Primrec exponentIndices := by
  have hreplicate : Primrec₂ fun (e : List ℕ) (i : ℕ) => List.replicate (e.getD i 0) i :=
    (Primrec.list_map (f := fun a : ℕ × ℕ => List.range a.1) (g := fun a _ => a.2)
        (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).comp
      ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd |>.pair Primrec.snd)
      |>.of_eq fun a => by simp [List.map_const']
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) hreplicate

theorem primrec_ofExponentCode : Primrec ofExponentCode :=
  Primrec.list_map _root_.Hilbert10.PolynomialCode.primrec_terms
    (((Primrec.int_toNat.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.int_toNat.comp (Primrec.int_neg.comp (Primrec.fst.comp Primrec.snd)))).pair
      (primrec_exponentIndices.comp (Primrec.snd.comp Primrec.snd)))

/-- **Solvability of exponent codes over `ℤ` reduces to solvability in the challenge's
numbering.** -/
theorem intSolvable_manyOneReducible_intCodeSolvable :
    _root_.Hilbert10.IntSolvable ≤₀ IntCodeSolvable :=
  ⟨fun p => (p.arity, Encodable.encode (ofExponentCode p)),
    (_root_.Hilbert10.PolynomialCode.primrec_arity.pair
      (Primrec.encode.comp primrec_ofExponentCode)).to_comp,
    intSolvable_iff_intCodeSolvable⟩

/-! ## Hilbert's tenth problem over `ℤ` -/

/-- **The two ways of posing Hilbert's tenth problem over `ℤ` have the same many-one degree.** -/
theorem intCodeSolvable_manyOneEquiv_intSolvable :
    ManyOneEquiv IntCodeSolvable _root_.Hilbert10.IntSolvable :=
  ⟨intCodeSolvable_manyOneReducible_intSolvable, intSolvable_manyOneReducible_intCodeSolvable⟩

/-- **Hilbert's tenth problem over `ℤ` has a negative answer** for the numbering of the challenge:
an algorithm deciding `IntCodeSolvable` would decide `Hilbert10.IntSolvable` through the
translation above, which `Hilbert10.not_computablePred_intSolvable` excludes. -/
theorem integers_undecidable : Hilbert10Z := fun h =>
  _root_.Hilbert10.not_computablePred_intSolvable
    (ComputablePred.computable_of_manyOneReducible intSolvable_manyOneReducible_intCodeSolvable h)

end ZInQ.Hilbert10

#print axioms ZInQ.Hilbert10.intCodeSolvable_manyOneEquiv_intSolvable
#print axioms ZInQ.Hilbert10.integers_undecidable
