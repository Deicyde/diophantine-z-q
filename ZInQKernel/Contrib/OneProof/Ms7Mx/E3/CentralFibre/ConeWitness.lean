import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeLimit

/-!
# Central fibre lane: non-vacuity of `ConeRetract` (rule 7)

`diskCone R a`: over any commutative ring `R` and any `a : R`, the package with `X = 0` and `Y` the
one-disk complex `0 → R --a--> R → 0` (degrees `1, 2`), retracted onto itself (`Q = Fin 1`,
`qd = (a)`, `i`, `p` the identity, `h = 0`). At every stage `ZMod (2 ^ s)` (with `a = 2`) and over
`ℤ_[2]` it is inhabited; at `ℤ_[2]` with `a = 2` the disk differential is injective and its
cokernel has length one, so the hypotheses of `budget_of_cone` are met by a nontrivial instance.
The `U`-limit of the stage family is again a package (`nv_ulim`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Matrix Module

variable (R : Type*) [CommRing R]

/-- The one-disk complex as a cone package (see the module docstring). -/
def diskCone (a : R) :
    ConeRetract R (Fin 1) (0 : Matrix (Fin 0) (Fin 0) R) (0 : Matrix (Fin 0) (Fin 0) R)
      (0 : Matrix (Fin 0) (Fin 0) R) (0 : Matrix (Fin 1) (Fin 0) R) (Matrix.of fun _ _ => a)
      (0 : Matrix (Fin 0) (Fin 1) R) where
  f0 := 0
  f1 := 0
  f2 := 0
  f3 := 0
  hf0 := by ext i j; exact Fin.elim0 j
  hf1 := by ext i j; exact Fin.elim0 j
  hf2 := by ext i j; exact Fin.elim0 j
  qd := Matrix.of fun _ _ => a
  i1 := fromRows 0 1
  i2 := fromRows 0 1
  p1 := fromCols 0 1
  p2 := fromCols 0 1
  h0 := 0
  h1 := 0
  h2 := 0
  h3 := 0
  hi1 := by
    ext i j
    rcases i with i | i
    · exact Fin.elim0 i
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [coneM, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, Matrix.fromRows_apply_inr]
  hi2 := by ext i j; exact Fin.elim0 i
  hp1 := by
    ext i j
    rcases j with j | j
    · exact Fin.elim0 j
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [coneM, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, Matrix.fromCols_apply_inr]
  hp0 := by ext i j; rcases j with j | j <;> exact Fin.elim0 j
  hpi1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inr,
      Matrix.fromCols_apply_inr]
  hpi2 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inr,
      Matrix.fromCols_apply_inr]
  hh0 := by ext i j; rcases i with i | i <;> exact Fin.elim0 i
  hh1 := by
    ext i j
    rcases i with i | i
    · exact Fin.elim0 i
    · rcases j with j | j
      · exact Fin.elim0 j
      · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inr]
  hh2 := by
    ext i j
    rcases i with i | i
    · exact Fin.elim0 i
    · rcases j with j | j
      · exact Fin.elim0 j
      · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inr]
  hh3 := by ext i j; exact Fin.elim0 i

/-- NV at every stage. -/
theorem nv_stage (s : ℕ) : Nonempty (ConeRetract (ZMod (2 ^ s)) (Fin 1)
    (0 : Matrix (Fin 0) (Fin 0) (ZMod (2 ^ s))) (0 : Matrix (Fin 0) (Fin 0) (ZMod (2 ^ s)))
    (0 : Matrix (Fin 0) (Fin 0) (ZMod (2 ^ s))) (0 : Matrix (Fin 1) (Fin 0) (ZMod (2 ^ s)))
    (Matrix.of fun _ _ => (2 : ZMod (2 ^ s))) (0 : Matrix (Fin 0) (Fin 1) (ZMod (2 ^ s)))) :=
  ⟨diskCone (ZMod (2 ^ s)) 2⟩

/-- The doubling disk over `ℤ_[2]` is injective. -/
theorem ker_lin_two : LinearMap.ker (lin (Matrix.of fun (_ _ : Fin 1) => (2 : ℤ_[2]))) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  funext i
  have := congrFun hv i
  simp [lin, Matrix.mulVec, dotProduct, Fin.fin_one_eq_zero] at this ⊢
  have hi : i = 0 := Fin.fin_one_eq_zero i
  subst hi
  exact this

/-- NV at `ℤ_[2]`: the doubling disk satisfies the injectivity hypothesis of `budget_of_cone`. -/
theorem nv_cone_two : LinearMap.ker (lin (diskCone ℤ_[2] 2).qd) = ⊥ := ker_lin_two

/-- NV: the `U`-limit of the stage family is a package over `ℤ_[2]`. -/
theorem nv_ulim (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    Nonempty (ConeRetract ℤ_[2] (Fin 1)
      (mlim U hU fun _ => (0 : Matrix (Fin 0) (Fin 0) _))
      (mlim U hU fun _ => (0 : Matrix (Fin 0) (Fin 0) _))
      (mlim U hU fun _ => (0 : Matrix (Fin 0) (Fin 0) _))
      (mlim U hU fun _ => (0 : Matrix (Fin 1) (Fin 0) _))
      (mlim U hU fun s => (Matrix.of fun _ _ => (2 : ZMod (2 ^ s))))
      (mlim U hU fun _ => (0 : Matrix (Fin 0) (Fin 1) _))) :=
  ⟨ConeRetract.ulim U hU fun s => diskCone (ZMod (2 ^ s)) 2⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
