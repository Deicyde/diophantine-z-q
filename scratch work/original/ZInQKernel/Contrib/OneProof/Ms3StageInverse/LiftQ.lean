import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Contraction
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Integral lifts of a homotopy inverse up to a scalar

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5336–5342: "Pass to their limit at every
coefficient precision using the same retained finite diagram").

A homotopy inverse up to `λ` constructed over a quotient `A ⧸ I` (in the application,
`ℤ₂/2^s`) lifts entrywise to matrices over `A`, and its fourteen identities then hold modulo
`I`:

* `liftQ` (definition), `liftQ_map` (PROVED): an entrywise lift of a matrix over `A ⧸ I`;
* `mem_of_map_eq` (PROVED): two matrices over `A` with the same reduction agree modulo `I`;
* **`LamInverse.liftCongr`** (PROVED): the congruences modulo `I` of the lifts.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open Matrix

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- An entrywise lift of a matrix over `A ⧸ I` to `A`. Definition. -/
def liftQ {m n : Type*} (X : Matrix m n (A ⧸ I)) : Matrix m n A :=
  Matrix.of fun a b => (Ideal.Quotient.mk_surjective (X a b)).choose

/-- The lift reduces to the matrix. PROVED. -/
theorem liftQ_map {m n : Type*} (X : Matrix m n (A ⧸ I)) :
    (liftQ I X).map (Ideal.Quotient.mk I) = X := by
  ext a b
  exact (Ideal.Quotient.mk_surjective (X a b)).choose_spec

variable {I}

/-- **Two matrices with the same reduction agree modulo `I`**, entrywise. PROVED. -/
theorem mem_of_map_eq {m n : Type*} {X Y : Matrix m n A}
    (h : X.map (Ideal.Quotient.mk I) = Y.map (Ideal.Quotient.mk I)) (a : m) (b : n) :
    (X - Y) a b ∈ I := by
  have e := congrFun (congrFun h a) b
  simp only [Matrix.map_apply] at e
  rw [Matrix.sub_apply]
  exact Ideal.Quotient.eq.mp e

/-- The reduction of a sum. PROVED. -/
theorem map_add_quot {m n : Type*} (X Y : Matrix m n A) :
    (X + Y).map (Ideal.Quotient.mk I) =
      X.map (Ideal.Quotient.mk I) + Y.map (Ideal.Quotient.mk I) :=
  Matrix.map_add _ (map_add _) X Y

/-- The reduction of `λ • 1`. PROVED. -/
theorem map_smul_one_quot {n : Type*} [DecidableEq n] (lam : A) :
    (lam • (1 : Matrix n n A)).map (Ideal.Quotient.mk I) =
      Ideal.Quotient.mk I lam • (1 : Matrix n n (A ⧸ I)) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

section Lift

variable {α0 α1 α2 α3 β0 β1 β2 β3 : Type*} [Fintype α0] [Fintype α1] [Fintype α2]
  [Fintype α3] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]
  [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]
  {A0 : Matrix α1 α0 A} {A1 : Matrix α2 α1 A} {A2 : Matrix α3 α2 A}
  {T0 : Matrix β1 β0 A} {T1 : Matrix β2 β1 A} {T2 : Matrix β3 β2 A}
  {f0 : Matrix β0 α0 A} {f1 : Matrix β1 α1 A} {f2 : Matrix β2 α2 A} {f3 : Matrix β3 α3 A}
  {lam : A}

/-- The reduction of an integral matrix modulo `I`. -/
local notation "red" X => Matrix.map X (Ideal.Quotient.mk I)

/-- **The congruences modulo `I` of the integral lifts of a homotopy inverse up to `λ`** of
the reductions: with `g, h, k` the lifts, the eleven identities of `g, h, k` hold modulo `I`.
PROVED. -/
theorem LamInverse.liftCongr
    (L : LamInverse (red A0) (red A1) (red A2) (red T0) (red T1) (red T2) (red f0) (red f1)
      (red f2) (red f3) (Ideal.Quotient.mk I lam)) :
    (∀ a b, (liftQ I L.g1 * T0 - A0 * liftQ I L.g0) a b ∈ I) ∧
    (∀ a b, (liftQ I L.g2 * T1 - A1 * liftQ I L.g1) a b ∈ I) ∧
    (∀ a b, (liftQ I L.g3 * T2 - A2 * liftQ I L.g2) a b ∈ I) ∧
    (∀ a b, (liftQ I L.g0 * f0 - (lam • (1 : Matrix α0 α0 A) + liftQ I L.h1 * A0)) a b ∈ I) ∧
    (∀ a b, (liftQ I L.g1 * f1 -
      (lam • (1 : Matrix α1 α1 A) + A0 * liftQ I L.h1 + liftQ I L.h2 * A1)) a b ∈ I) ∧
    (∀ a b, (liftQ I L.g2 * f2 -
      (lam • (1 : Matrix α2 α2 A) + A1 * liftQ I L.h2 + liftQ I L.h3 * A2)) a b ∈ I) ∧
    (∀ a b, (liftQ I L.g3 * f3 - (lam • (1 : Matrix α3 α3 A) + A2 * liftQ I L.h3)) a b ∈ I) ∧
    (∀ a b, (f0 * liftQ I L.g0 - (lam • (1 : Matrix β0 β0 A) + liftQ I L.k1 * T0)) a b ∈ I) ∧
    (∀ a b, (f1 * liftQ I L.g1 -
      (lam • (1 : Matrix β1 β1 A) + T0 * liftQ I L.k1 + liftQ I L.k2 * T1)) a b ∈ I) ∧
    (∀ a b, (f2 * liftQ I L.g2 -
      (lam • (1 : Matrix β2 β2 A) + T1 * liftQ I L.k2 + liftQ I L.k3 * T2)) a b ∈ I) ∧
    (∀ a b, (f3 * liftQ I L.g3 - (lam • (1 : Matrix β3 β3 A) + T2 * liftQ I L.k3)) a b ∈ I) := by
  refine ⟨mem_of_map_eq ?_, mem_of_map_eq ?_, mem_of_map_eq ?_, mem_of_map_eq ?_,
    mem_of_map_eq ?_, mem_of_map_eq ?_, mem_of_map_eq ?_, mem_of_map_eq ?_, mem_of_map_eq ?_,
    mem_of_map_eq ?_, mem_of_map_eq ?_⟩ <;>
  simp only [Matrix.map_mul, map_add_quot, map_smul_one_quot, liftQ_map]
  · exact L.d0
  · exact L.d1
  · exact L.d2
  · exact L.e0
  · exact L.e1
  · exact L.e2
  · exact L.e3
  · exact L.e0'
  · exact L.e1'
  · exact L.e2'
  · exact L.e3'

end Lift

end ZInQ.Contrib.OneProof.Ms3StageInverse
