import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeStage

/-!
# clrIn-univ, chain-built transfer (γ): non-vacuity

* `nv_leftHEI`, `nv_heqI` (definitions): `LeftHEI` and `HEqI` are inhabited at every complex
  (identity data);
* `nv_padded_minimal` (PROVED): the hypotheses of `PaddedHEIso` are satisfiable: the zero complex
  on `Fin 1` with one pad (`K = Fin 1`) is minimal, and the identity homotopy equivalence of its
  padded reindexing exists.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix IsLocalRing
open ZInQ.Manuscript.RC.Determinant (Lam)

/-- **NV**: `LeftHEI` is inhabited. Definition. -/
def nv_leftHEI {R : Type} [CommRing R] (d0 : Matrix (Fin 1) (Fin 1) R)
    (d1 : Matrix (Fin 1) (Fin 1) R) (d2 : Matrix (Fin 1) (Fin 1) R) : LeftHEI d0 d1 d2 :=
  LeftHEI.refl d0 d1 d2

/-- **NV**: `HEqI` is inhabited. Definition. -/
def nv_heqI {R : Type} [CommRing R] (d0 : Matrix (Fin 1) (Fin 1) R)
    (d1 : Matrix (Fin 1) (Fin 1) R) (d2 : Matrix (Fin 1) (Fin 1) R) : HEqI d0 d1 d2 d0 d1 d2 :=
  nv_heqI_refl d0 d1 d2

/-- **NV**: the hypotheses of `PaddedHEIso` hold at the zero minimal complex over `Λ` with one
pad: it is a complex, it is minimal, and its padded reindexing has a homotopy equivalence with
itself. PROVED. -/
theorem nv_padded_minimal :
    ((0 : Matrix (Fin 1) (Fin 1) Lam) * 0 = 0) ∧
      (∀ i j, (0 : Matrix (Fin 1) (Fin 1) Lam) i j ∈ maximalIdeal Lam) ∧
      Nonempty (HEqI ((padD0 (K := Fin 1) (0 : Matrix (Fin 1) (Fin 1) Lam)).submatrix
          (Equiv.refl _) (Equiv.refl _))
        ((padD1 (K := Fin 1) (0 : Matrix (Fin 1) (Fin 1) Lam)).submatrix
          (Equiv.refl _) (Equiv.refl _))
        ((padD2 (K := Fin 1) (0 : Matrix (Fin 1) (Fin 1) Lam)).submatrix
          (Equiv.refl _) (Equiv.refl _))
        ((padD0 (K := Fin 1) (0 : Matrix (Fin 1) (Fin 1) Lam)).submatrix
          (Equiv.refl _) (Equiv.refl _))
        ((padD1 (K := Fin 1) (0 : Matrix (Fin 1) (Fin 1) Lam)).submatrix
          (Equiv.refl _) (Equiv.refl _))
        ((padD2 (K := Fin 1) (0 : Matrix (Fin 1) (Fin 1) Lam)).submatrix
          (Equiv.refl _) (Equiv.refl _))) :=
  ⟨Matrix.zero_mul 0, fun _ _ => Ideal.zero_mem _, ⟨nv_heqI_refl _ _ _⟩⟩

/-- **NV**: `St0RankPattern` is satisfiable (the empty shape). PROVED. -/
theorem nv_st0RankPattern (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    St0RankPattern (m0 := 0) (m1 := 0) (m2 := 0) (N := Empty) U hU (fun _ => 0) (fun _ => 0)
      (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [slim_zero hU]
    convert Matrix.rank_zero (R := ℤ_[2]) using 2
    · exact Matrix.ext fun _ _ => by simp [Matrix.toRows₁, Matrix.toBlocks₁₁, Matrix.toCols₁]
    · infer_instance

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
