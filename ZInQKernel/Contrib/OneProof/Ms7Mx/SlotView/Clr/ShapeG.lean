import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Adapter
import ZInQKernel.Contrib.OneProof.ClearingLeaf.MinimalModelLocal

/-!
# clrIn-univ, chain-built transfer (γ), part 1: the support shape from minimal-model rigidity

Lemma 9.7 (tex 5394–5425) conjugates the retained family model by group-ring bases so that its
augmentation is the support-change model. Route (γ) does this at the limit over `Λ`:

* `basesMap`: degreewise bases mapped along a ring hom; `liftBases`: bases over `Λ` lifted to
  `Λ[G]` by the scalar inclusion;
* `conjFull_aug_B`, `_T`, `_Y` (PROVED): the augmentation of a complex conjugated by lifted
  bases is the conjugate of the augmented complex;
* **`supportShape_of_conj`** (PROVED): if the augmented limit, conjugated by bases over `Λ`, has the
  support form (`B` block-diagonal Frobenius, `T = Y = 0`), the lifted bases give
  `SupportShape (conjLimR S (liftBases P) U hU) (Equiv.refl _) L`;
* `mul_mem_right/_left`, **`isUnit_det_of_mul_eq`** (PROVED, Nakayama for matrices);
* `dA0/1/2` (the differentials of a pre-cancellation complex) and `LeftHEI` (data: a chain map
  with a left homotopy inverse between four-term matrix complexes), with `LeftHEI.refl`.

Kinds: definitions and PROVED. No new types; helpers live in this sub-namespace.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix IsLocalRing
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.E3

/-! ### Bases along ring homs -/

section Map

variable {R S : Type} [CommRing R] [CommRing S]

/-- Degreewise bases mapped along a ring hom. Definition. -/
def basesMap (φ : R →+* S) {m0 m1 m2 : ℕ} {N : Type} [Fintype N] [DecidableEq N]
    (W : FullBases R m0 m1 m2 N) : FullBases S m0 m1 m2 N where
  G0 := W.G0.map φ
  H0 := W.H0.map φ
  G1 := W.G1.map φ
  H1 := W.H1.map φ
  G2 := W.G2.map φ
  H2 := W.H2.map φ
  G3 := W.G3.map φ
  H3 := W.H3.map φ
  e0 := by rw [← Matrix.map_mul, W.e0, Matrix.map_one _ (map_zero φ) (map_one φ)]
  e0' := by rw [← Matrix.map_mul, W.e0', Matrix.map_one _ (map_zero φ) (map_one φ)]
  e1 := by rw [← Matrix.map_mul, W.e1, Matrix.map_one _ (map_zero φ) (map_one φ)]
  e1' := by rw [← Matrix.map_mul, W.e1', Matrix.map_one _ (map_zero φ) (map_one φ)]
  e2 := by rw [← Matrix.map_mul, W.e2, Matrix.map_one _ (map_zero φ) (map_one φ)]
  e2' := by rw [← Matrix.map_mul, W.e2', Matrix.map_one _ (map_zero φ) (map_one φ)]
  e3 := by rw [← Matrix.map_mul, W.e3, Matrix.map_one _ (map_zero φ) (map_one φ)]
  e3' := by rw [← Matrix.map_mul, W.e3', Matrix.map_one _ (map_zero φ) (map_one φ)]

end Map

/-! ### Lifted bases and the support shape -/

section Shape

variable {b : ℕ}

/-- The scalar inclusion `Λ → Λ[G]`. Definition. -/
abbrev incl (b : ℕ) : Lam →+* MonoidAlgebra Lam (SignGroup b) :=
  algebraMap Lam (MonoidAlgebra Lam (SignGroup b))

/-- The augmentation splits the scalar inclusion. PROVED. -/
theorem augR_incl (a : Lam) : augR b (incl b a) = a :=
  ZInQ.Manuscript.RC.Determinant.aug.commutes a

/-- A matrix over `Λ` lifted to `Λ[G]` and augmented back. PROVED. -/
theorem map_incl_augR {m n : Type} (M : Matrix m n Lam) : (M.map (incl b)).map (augR b) = M :=
  Matrix.ext fun i j => augR_incl (M i j)

/-- Bases over `Λ` lifted to `Λ[G]`. Definition. -/
abbrev liftBases {m0 m1 m2 : ℕ} {N : Type} [Fintype N] [DecidableEq N]
    (P : FullBases Lam m0 m1 m2 N) : FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 N :=
  basesMap (incl b) P

/-- The `B`-block of a lifted conjugate, augmented. PROVED. -/
theorem conjFull_aug_B (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (P : FullBases Lam C.m0 C.m1 C.m2 C.N) :
    (conjFull C (liftBases P)).B.map (augR b) = (conjFull (C.map (augR b)) P).B := by
  show ((P.G2.map (incl b) * fromBlocks C.P C.Q C.T C.B * P.H1.map (incl b)).map
      (augR b)).toBlocks₂₂ = (P.G2 * fromBlocks (C.P.map (augR b)) (C.Q.map (augR b))
        (C.T.map (augR b)) (C.B.map (augR b)) * P.H1).toBlocks₂₂
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.fromBlocks_map, map_incl_augR, map_incl_augR]

/-- The `T`-block of a lifted conjugate, augmented. PROVED. -/
theorem conjFull_aug_T (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (P : FullBases Lam C.m0 C.m1 C.m2 C.N) :
    (conjFull C (liftBases P)).T.map (augR b) = (conjFull (C.map (augR b)) P).T := by
  show ((P.G2.map (incl b) * fromBlocks C.P C.Q C.T C.B * P.H1.map (incl b)).map
      (augR b)).toBlocks₂₁ = (P.G2 * fromBlocks (C.P.map (augR b)) (C.Q.map (augR b))
        (C.T.map (augR b)) (C.B.map (augR b)) * P.H1).toBlocks₂₁
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.fromBlocks_map, map_incl_augR, map_incl_augR]

/-- The `Y`-block of a lifted conjugate, augmented. PROVED. -/
theorem conjFull_aug_Y (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (P : FullBases Lam C.m0 C.m1 C.m2 C.N) :
    (conjFull C (liftBases P)).Y.map (augR b) = (conjFull (C.map (augR b)) P).Y := by
  show ((P.G1.map (incl b) * C.c0.fromRows C.Y * P.H0.map (incl b)).map (augR b)).toRows₂ =
    (P.G1 * (C.c0.map (augR b)).fromRows (C.Y.map (augR b)) * P.H0).toRows₂
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.fromRows_map, map_incl_augR, map_incl_augR]

variable {N0 : Type} [Fintype N0] [DecidableEq N0]
variable {S : HomotopyFamilySource b (Fin 2 × N0)} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}

/-- **The augmented source limit**. Definition. -/
abbrev augLim (S : HomotopyFamilySource b (Fin 2 × N0)) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) : FullPreComplex Lam :=
  (familyLimit S.models U hU).map (augR b)

/-- **The support shape from a conjugation over `Λ`** (tex 5394–5425): if the augmented limit,
conjugated by `P`, has the support form, the lifted bases give the support shape. PROVED. -/
theorem supportShape_of_conj {L : FrobeniusBlocks N0}
    (P : FullBases Lam S.m0 S.m1 S.m2 (Fin 2 × N0))
    (hB : (conjFull (augLim S U hU) P).B = Matrix.blockDiagonal L.A)
    (hT : (conjFull (augLim S U hU) P).T = 0)
    (hY : (conjFull (augLim S U hU) P).Y = 0) :
    SupportShape (conjLimR S (liftBases (b := b) P) U hU) (Equiv.refl _) L where
  hB0 := by
    show (conjFull (familyLimit S.models U hU) (liftBases (b := b) P)).B.map (augR b) = _
    exact (conjFull_aug_B (familyLimit S.models U hU) P).trans hB
  hT0 := (conjFull_aug_T (familyLimit S.models U hU) P).trans hT
  hY0 := (conjFull_aug_Y (familyLimit S.models U hU) P).trans hY

end Shape

/-! ### Rigidity: a left homotopy inverse out of a minimal complex -/

section Rigid

variable {R : Type} [CommRing R]

/-- Entries of a product with a matrix with entries in an ideal lie in the ideal. PROVED. -/
theorem mul_mem_right {l m n : Type} [Fintype m] {I : Ideal R} (M : Matrix l m R)
    {X : Matrix m n R} (hX : ∀ i j, X i j ∈ I) (i : l) (j : n) : (M * X) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hX k j)

/-- Entries of a product with a matrix with entries in an ideal lie in the ideal. PROVED. -/
theorem mul_mem_left {l m n : Type} [Fintype m] {I : Ideal R} {X : Matrix l m R}
    (hX : ∀ i j, X i j ∈ I) (M : Matrix m n R) (i : l) (j : n) : (X * M) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hX i k)

/-- **Nakayama for matrices**: `g * f = 1 + X` with `X ≡ 0` modulo the maximal ideal makes `f`
invertible. PROVED. -/
theorem isUnit_det_of_mul_eq [IsLocalRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g X : Matrix ι ι R}
    (hX : ∀ i j, X i j ∈ maximalIdeal R) (h : g * f = 1 + X) : IsUnit f.det := by
  have hres : (g * f).map (residue R) = 1 := by
    rw [h]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.add_apply, map_add, (residue_eq_zero_iff (X i j)).2 (hX i j),
      add_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  have hu : IsUnit ((g * f).map (residue R)).det := by
    rw [hres, Matrix.det_one]
    exact isUnit_one
  have hgf := isUnit_det_of_isUnit_det_map_residue (g * f) hu
  rw [Matrix.det_mul] at hgf
  exact isUnit_of_mul_isUnit_right hgf

variable (A : FullPreComplex R)

/-- The first differential `X⁰ → X¹` of a pre-cancellation complex. Definition. -/
abbrev dA0 : Matrix ((Fin A.m0 ⊕ Unit ⊕ Fin A.m1) ⊕ A.N) (Fin A.m0) R := A.c0.fromRows A.Y

/-- The middle differential `X¹ → X²`. Definition. -/
abbrev dA1 : Matrix ((Fin A.m1 ⊕ Unit ⊕ Fin A.m2) ⊕ A.N) ((Fin A.m0 ⊕ Unit ⊕ Fin A.m1) ⊕ A.N) R :=
  Matrix.fromBlocks A.P A.Q A.T A.B

/-- The last differential `X² → X³`. Definition. -/
abbrev dA2 : Matrix (Fin A.m2) ((Fin A.m1 ⊕ Unit ⊕ Fin A.m2) ⊕ A.N) R := A.U.fromCols A.V

/-- **A chain map with a left homotopy inverse** out of the complex `d0, d1, d2` (degrees `0..3`),
into target differentials `e0, e1, e2` on the same index types. Definition (data). -/
structure LeftHEI {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3]
    [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    (d0 : Matrix X1 X0 R) (d1 : Matrix X2 X1 R) (d2 : Matrix X3 X2 R) where
  e0 : Matrix X1 X0 R
  e1 : Matrix X2 X1 R
  e2 : Matrix X3 X2 R
  f0 : Matrix X0 X0 R
  f1 : Matrix X1 X1 R
  f2 : Matrix X2 X2 R
  f3 : Matrix X3 X3 R
  g0 : Matrix X0 X0 R
  g1 : Matrix X1 X1 R
  g2 : Matrix X2 X2 R
  g3 : Matrix X3 X3 R
  h1 : Matrix X0 X1 R
  h2 : Matrix X1 X2 R
  h3 : Matrix X2 X3 R
  /-- `f` is a chain map -/
  c0 : f1 * d0 = e0 * f0
  c1 : f2 * d1 = e1 * f1
  c2 : f3 * d2 = e2 * f2
  /-- `g ∘ f ≃ 1` -/
  hgf0 : g0 * f0 = 1 + h1 * d0
  hgf1 : g1 * f1 = 1 + (h2 * d1 + d0 * h1)
  hgf2 : g2 * f2 = 1 + (h3 * d2 + d1 * h2)
  hgf3 : g3 * f3 = 1 + d2 * h3

/-- **The identity left homotopy equivalence** (non-vacuity of `LeftHEI`). Definition. -/
def LeftHEI.refl {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3]
    [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    (d0 : Matrix X1 X0 R) (d1 : Matrix X2 X1 R) (d2 : Matrix X3 X2 R) : LeftHEI d0 d1 d2 where
  e0 := d0
  e1 := d1
  e2 := d2
  f0 := 1
  f1 := 1
  f2 := 1
  f3 := 1
  g0 := 1
  g1 := 1
  g2 := 1
  g3 := 1
  h1 := 0
  h2 := 0
  h3 := 0
  c0 := by rw [Matrix.one_mul, Matrix.mul_one]
  c1 := by rw [Matrix.one_mul, Matrix.mul_one]
  c2 := by rw [Matrix.one_mul, Matrix.mul_one]
  hgf0 := by simp
  hgf1 := by simp
  hgf2 := by simp
  hgf3 := by simp

end Rigid

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
