import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The singular disk at a place over the moving prime

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5334): "Replacing it by the full condition
adds the singular complex `Q = [ℤ₂² --Φ − r--> ℤ₂²]` in degrees one and two. Here `Φ` is
arithmetic Frobenius on `T`, with trace `a_r` and determinant `r`. In particular
`det(Φ − r) = r(r + 1 − a_r) = r det(1 − Φ)`."

* `det_sub_smul_one_fin_two` (PROVED): `det(Φ − r) = r² − tr(Φ) r + det Φ` for a `2 × 2` matrix;
* `det_sub_smul_one_eq` (PROVED): with `tr Φ = a` and `det Φ = r`, `det(Φ − r) = r (r + 1 − a)`;
* `det_smul_eq_zero_of_mulVec_eq_zero`, `mulVec_adjugate_mulVec` (PROVED): the determinant kills
  the kernel and the cokernel of a square matrix (the adjugate identities).

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open Matrix

variable {R : Type*} [CommRing R]

/-- **The determinant of `Φ − r` for a `2 × 2` matrix**: `r² − tr(Φ) r + det Φ`, the
characteristic polynomial of `Φ` at `r`. PROVED. -/
theorem det_sub_smul_one_fin_two (Φ : Matrix (Fin 2) (Fin 2) R) (r : R) :
    (Φ - r • (1 : Matrix (Fin 2) (Fin 2) R)).det = r ^ 2 - Φ.trace * r + Φ.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diag_apply,
    smul_eq_mul]
  simp
  ring

/-- **`det(Φ − r) = r (r + 1 − a)`** when `tr Φ = a` and `det Φ = r` (tex 5326–5329). PROVED. -/
theorem det_sub_smul_one_eq (Φ : Matrix (Fin 2) (Fin 2) R) {a r : R} (ha : Φ.trace = a)
    (hr : Φ.det = r) : (Φ - r • (1 : Matrix (Fin 2) (Fin 2) R)).det = r * (r + 1 - a) := by
  rw [det_sub_smul_one_fin_two, ha, hr]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A scalar matrix acting on a vector. PROVED. -/
theorem smul_one_mulVec' (c : R) (v : n → R) : (c • (1 : Matrix n n R)) *ᵥ v = c • v := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]

/-- **The determinant kills the kernel** of a square matrix. PROVED. -/
theorem det_smul_eq_zero_of_mulVec_eq_zero (M : Matrix n n R) {x : n → R}
    (hx : M *ᵥ x = 0) : M.det • x = 0 := by
  have h := congrArg (fun v => M.adjugate *ᵥ v) hx
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
    smul_one_mulVec'] at h
  exact h

/-- **The determinant kills the cokernel** of a square matrix: `M (adj M y) = det M • y`.
PROVED. -/
theorem mulVec_adjugate_mulVec (M : Matrix n n R) (y : n → R) :
    M *ᵥ (M.adjugate *ᵥ y) = M.det • y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, smul_one_mulVec']

end ZInQ.Contrib.OneProof.Ms3StageInverse
