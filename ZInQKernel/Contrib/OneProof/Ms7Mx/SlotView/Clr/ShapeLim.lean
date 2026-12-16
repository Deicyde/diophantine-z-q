import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

/-!
# clrIn-univ, chain-built transfer (γ), part 2: from the stages to the limit

The support shape is read at the limit over `Λ`. Here the stagewise data pass to it:

* `augS b i`: the augmentation at the stage `i`;
* `augLim_dA0/1/2` (PROVED): the differentials of the augmented limit are the ultralimits of the
  augmented stage differentials (`aug ∘ ulimGA = ulimA ∘ aug`);
* `slim_congr`, `slim_one`, `slim_add`, `slim_zero` (PROVED): the matrix ultralimit respects
  eventual equality, `1`, sums and `0`;
* `stg`, `stg_of_mem`: stage fields of data given on a set of stages.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix Filter
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Manuscript.RC.Limits (StageA)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim scalarMatLim_mul
  aug_ulimGA ulimA_eq_of_eventually)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.E3

/-! ### Matrix ultralimits -/

section SLim

variable {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) {m n : Type}

/-- The matrix ultralimit respects eventual equality. PROVED. -/
theorem slim_congr {A B : ∀ i, Matrix m n (StageA i)} (h : ∀ᶠ i in (U : Filter ℕ), A i = B i) :
    scalarMatLim (ulimA U hU) A = scalarMatLim (ulimA U hU) B := by
  refine Matrix.ext fun r c => ?_
  have h0 : ulimA U hU (fun i => A i r c - B i r c) = 0 :=
    ulimA_eq_of_eventually hU (h.mono fun i hi => by rw [hi, sub_self, map_zero])
  have h1 : (fun i => A i r c - B i r c) = (fun i => A i r c) - (fun i => B i r c) := rfl
  rw [h1, map_sub, sub_eq_zero] at h0
  exact h0

/-- The matrix ultralimit of sums. PROVED. -/
theorem slim_add (A B : ∀ i, Matrix m n (StageA i)) :
    scalarMatLim (ulimA U hU) (fun i => A i + B i) =
      scalarMatLim (ulimA U hU) A + scalarMatLim (ulimA U hU) B :=
  Matrix.ext fun r c => map_add (ulimA U hU) (fun i => A i r c) (fun i => B i r c)

/-- The matrix ultralimit of `1`. PROVED. -/
theorem slim_one [DecidableEq n] :
    scalarMatLim (ulimA U hU) (fun _ => (1 : Matrix n n (StageA _))) = 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases h : r = c
  · subst h
    have e : (fun i => (1 : Matrix n n (StageA i)) r r) = 1 :=
      funext fun i => Matrix.one_apply_eq r
    exact (congrArg (ulimA U hU) e).trans ((map_one (ulimA U hU)).trans
      (Matrix.one_apply_eq r).symm)
  · have e : (fun i => (1 : Matrix n n (StageA i)) r c) = 0 :=
      funext fun i => Matrix.one_apply_ne h
    exact (congrArg (ulimA U hU) e).trans ((map_zero (ulimA U hU)).trans
      (Matrix.one_apply_ne h).symm)

/-- The matrix ultralimit of `0`. PROVED. -/
theorem slim_zero : scalarMatLim (ulimA U hU) (fun _ => (0 : Matrix m n (StageA _))) = 0 :=
  Matrix.ext fun _ _ => map_zero (ulimA U hU)

end SLim

/-! ### The augmented stages and the augmented limit -/

section Stages

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]
  (S : HomotopyFamilySource b (Fin 2 × N0)) {U : Ultrafilter ℕ}
  (hU : (U : Filter ℕ) ≤ cofinite)

/-- The degree-one index of the source. Definition. -/
abbrev IxA (S : HomotopyFamilySource b (Fin 2 × N0)) : Type :=
  (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) ⊕ (Fin 2 × N0)

/-- The degree-two index of the source. Definition. -/
abbrev IxB (S : HomotopyFamilySource b (Fin 2 × N0)) : Type :=
  (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) ⊕ (Fin 2 × N0)

/-- The augmentation at the stage `i`. Definition. -/
abbrev augS (b i : ℕ) : MonoidAlgebra (StageA i) (SignGroup b) →+* StageA i :=
  (ZInQ.Manuscript.RC.Determinant.aug (O := StageA i) (G := SignGroup b)).toRingHom

/-- `d⁰` of the augmented limit is the ultralimit of the augmented stages' (`aug_ulimGA`). PROVED. -/
theorem augLim_dA0 :
    scalarMatLim (ulimA U hU) (fun i => ((S.d0 i).map (augS b i) : Matrix (IxA S) (Fin S.m0) _)) =
      dA0 (augLim S U hU) := by
  refine Matrix.ext fun r c => ?_
  rcases r with r | r
  · exact (aug_ulimGA (G := SignGroup b) hU fun i => S.d0 i (Sum.inl r) c).symm
  · exact (aug_ulimGA (G := SignGroup b) hU fun i => S.d0 i (Sum.inr r) c).symm

/-- `d¹` of the augmented limit is the ultralimit of the augmented stages'. PROVED. -/
theorem augLim_dA1 :
    scalarMatLim (ulimA U hU) (fun i => ((S.d1 i).map (augS b i) : Matrix (IxB S) (IxA S) _)) =
      dA1 (augLim S U hU) := by
  refine Matrix.ext fun r c => ?_
  rcases r with r | r <;> rcases c with c | c
  · exact (aug_ulimGA (G := SignGroup b) hU fun i => S.d1 i (Sum.inl r) (Sum.inl c)).symm
  · exact (aug_ulimGA (G := SignGroup b) hU fun i => S.d1 i (Sum.inl r) (Sum.inr c)).symm
  · exact (aug_ulimGA (G := SignGroup b) hU fun i => S.d1 i (Sum.inr r) (Sum.inl c)).symm
  · exact (aug_ulimGA (G := SignGroup b) hU fun i => S.d1 i (Sum.inr r) (Sum.inr c)).symm

/-- `d²` of the augmented limit is the ultralimit of the augmented stages'. PROVED. -/
theorem augLim_dA2 :
    scalarMatLim (ulimA U hU) (fun i => ((S.d2 i).map (augS b i) : Matrix (Fin S.m2) (IxB S) _)) =
      dA2 (augLim S U hU) := by
  refine Matrix.ext fun r c => ?_
  rcases c with c | c
  · exact (aug_ulimGA (G := SignGroup b) hU fun i => S.d2 i r (Sum.inl c)).symm
  · exact (aug_ulimGA (G := SignGroup b) hU fun i => S.d2 i r (Sum.inr c)).symm

/-- A stage field of the stagewise data, `0` off `G`. Definition. -/
abbrev stg (G : Set ℕ) {m n : Type} (F : ∀ i, i ∈ G → Matrix m n (StageA i)) (i : ℕ) :
    Matrix m n (StageA i) :=
  @dite _ (i ∈ G) (Classical.propDecidable _) (fun h => F i h) fun _ => 0


variable {G : Set ℕ}

/-- The stage fields of `G`-stages. PROVED. -/
theorem stg_of_mem {m n : Type} (F : ∀ i, i ∈ G → Matrix m n (StageA i)) {i : ℕ} (hi : i ∈ G) :
    stg G F i = F i hi := by
  simp [stg, hi]


end Stages

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
