import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Final

/-!
# The transport (T): normalizing the (S1′) bases (a helper for d1)

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5425).

The transport needs `ClrDetNormalizedAt Z`. Rescaling one degree-one basis vector `★` of the (S1′)
group-ring bases by a unit multiplies their alternating determinant by the inverse unit, and it
keeps the support form of Lemma 9.7 when `★` lies in the old part `D₁`.

* `diagAt` (definition) and its lemmas over any commutative ring (PROVED);
* **`rescale1`** (definition); **`altDet_rescale1`**, **`altDet_rescale1_normalized`** (PROVED);
* **`shape_rescale1`** (PROVED): `SupportShape` of the conjugated limit transfers to the rescaled
  bases, for `★` in `D₁`.

What remains for the normalization of an actual `Z` is d1's (`Clr.clrSmithData_rescale1`, then
`Clr.clrDetNormalized_of_rescale1`): Smith data for the limit re-based by the rescaled bases, with
the same alternating determinant on the constant side.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix Filter
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms7Mx.E3

section Diag

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The diagonal matrix with `a` at `★` and `1` elsewhere. Definition. -/
def diagAt (s : ι) (a : R) : Matrix ι ι R :=
  Matrix.diagonal (Function.update (fun _ => (1 : R)) s a)

theorem diagAt_mul_diagAt [Fintype ι] (s : ι) (a c : R) :
    diagAt s a * diagAt s c = diagAt s (a * c) := by
  unfold diagAt
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = s
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem diagAt_one (s : ι) : diagAt s (1 : R) = 1 := by
  unfold diagAt
  rw [Function.update_eq_self_iff.mpr rfl]
  exact diagonal_one

theorem det_diagAt [Fintype ι] (s : ι) (a : R) : (diagAt s a).det = a := by
  unfold diagAt
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ s)]
  simp

theorem diagAt_conj_eq_one [Fintype ι] (s : ι) (u : Rˣ) {A B : Matrix ι ι R} (h : A * B = 1) :
    diagAt s (↑u⁻¹ : R) * A * (B * diagAt s (↑u : R)) = 1 := by
  calc diagAt s (↑u⁻¹ : R) * A * (B * diagAt s (↑u : R))
      = diagAt s (↑u⁻¹ : R) * (A * B) * diagAt s (↑u : R) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, diagAt_mul_diagAt, Units.inv_mul, diagAt_one]

theorem diagAt_conj_eq_one' [Fintype ι] (s : ι) (u : Rˣ) {A B : Matrix ι ι R} (h : B * A = 1) :
    B * diagAt s (↑u : R) * (diagAt s (↑u⁻¹ : R) * A) = 1 := by
  calc B * diagAt s (↑u : R) * (diagAt s (↑u⁻¹ : R) * A)
      = B * (diagAt s (↑u : R) * diagAt s (↑u⁻¹ : R)) * A := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [diagAt_mul_diagAt, Units.mul_inv, diagAt_one, Matrix.mul_one, h]

variable {m n p : Type*} [DecidableEq m] [DecidableEq n]

theorem diagAt_inl_mul_inr [Fintype m] [Fintype n] (j : m) (a : R)
    (X : Matrix (m ⊕ n) p R) (r : n) (c : p) :
    ((diagAt (Sum.inl j) a : Matrix (m ⊕ n) (m ⊕ n) R) * X) (Sum.inr r) c = X (Sum.inr r) c := by
  unfold diagAt
  rw [Matrix.diagonal_mul, Function.update_of_ne Sum.inr_ne_inl, one_mul]

theorem mul_diagAt_inl_inr [Fintype m] [Fintype n] (j : m) (a : R)
    (X : Matrix p (m ⊕ n) R) (r : p) (c : n) :
    (X * (diagAt (Sum.inl j) a : Matrix (m ⊕ n) (m ⊕ n) R)) r (Sum.inr c) = X r (Sum.inr c) := by
  unfold diagAt
  rw [Matrix.mul_diagonal, Function.update_of_ne Sum.inr_ne_inl, mul_one]

theorem mul_diagAt_inl_inl [Fintype m] [Fintype n] (j : m) (a : R)
    (X : Matrix p (m ⊕ n) R) (r : p) (c : m) :
    (X * (diagAt (Sum.inl j) a : Matrix (m ⊕ n) (m ⊕ n) R)) r (Sum.inl c) =
      X r (Sum.inl c) *
        Function.update (fun _ => (1 : R)) (Sum.inl j : m ⊕ n) a (Sum.inl c) := by
  unfold diagAt
  rw [Matrix.mul_diagonal]

variable {q : Type*}

theorem toRows₂_diagAt_mul [Fintype m] [Fintype n] (j : m) (a : R)
    (X : Matrix (m ⊕ n) p R) :
    ((diagAt (Sum.inl j) a : Matrix (m ⊕ n) (m ⊕ n) R) * X).toRows₂ = X.toRows₂ :=
  Matrix.ext fun r c => diagAt_inl_mul_inr j a X r c

theorem toBlocks₂₂_mul_mul_diagAt [Fintype m] [Fintype n] (j : m) (a : R)
    (X : Matrix (q ⊕ n) (m ⊕ n) R) (H : Matrix (m ⊕ n) (m ⊕ n) R) :
    (X * (H * (diagAt (Sum.inl j) a : Matrix (m ⊕ n) (m ⊕ n) R))).toBlocks₂₂ =
      (X * H).toBlocks₂₂ :=
  Matrix.ext fun r c => by
    rw [← Matrix.mul_assoc]
    exact mul_diagAt_inl_inr j a (X * H) (Sum.inr r) c

theorem toBlocks₂₁_mul_mul_diagAt_map {S : Type*} [CommRing S] (f : R →+* S) [Fintype m]
    [Fintype n] (j : m) (a : R) (X : Matrix (q ⊕ n) (m ⊕ n) R) (H : Matrix (m ⊕ n) (m ⊕ n) R)
    (h0 : (X * H).toBlocks₂₁.map f = 0) :
    (X * (H * (diagAt (Sum.inl j) a : Matrix (m ⊕ n) (m ⊕ n) R))).toBlocks₂₁.map f = 0 :=
  Matrix.ext fun r c => by
    have h1 := congrFun (congrFun h0 r) c
    change f ((X * (H * (diagAt (Sum.inl j) a : Matrix (m ⊕ n) (m ⊕ n) R))) (Sum.inr r)
      (Sum.inl c)) = 0
    change f ((X * H) (Sum.inr r) (Sum.inl c)) = 0 at h1
    rw [← Matrix.mul_assoc, mul_diagAt_inl_inl, map_mul, h1, zero_mul]

theorem toRows₂_diagAt_mul_assoc [Fintype m] [Fintype n] {k : Type*} [Fintype k] (j : m) (a : R)
    (G : Matrix (m ⊕ n) (m ⊕ n) R) (X : Matrix (m ⊕ n) k R) (H : Matrix k p R) :
    ((diagAt (Sum.inl j) a : Matrix (m ⊕ n) (m ⊕ n) R) * G * X * H).toRows₂ =
      (G * X * H).toRows₂ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, toRows₂_diagAt_mul, ← Matrix.mul_assoc]

end Diag

section Rescale

variable {b : ℕ} {m0 m1 m2 : ℕ} {N : Type} [Fintype N] [DecidableEq N]

/-- **Rescaling one degree-one basis vector** of group-ring bases by the inverse of a unit `u`.
Definition. -/
def rescale1 (W : FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 N)
    (s : (Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) (u : (MonoidAlgebra Lam (SignGroup b))ˣ) :
    FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 N where
  G0 := W.G0
  H0 := W.H0
  G1 := diagAt s (↑u⁻¹ : MonoidAlgebra Lam (SignGroup b)) * W.G1
  H1 := W.H1 * diagAt s (↑u : MonoidAlgebra Lam (SignGroup b))
  G2 := W.G2
  H2 := W.H2
  G3 := W.G3
  H3 := W.H3
  e0 := W.e0
  e0' := W.e0'
  e1 := diagAt_conj_eq_one s u W.e1
  e1' := diagAt_conj_eq_one' s u W.e1'
  e2 := W.e2
  e2' := W.e2'
  e3 := W.e3
  e3' := W.e3'

/-- **The alternating determinant of the rescaled bases.** PROVED. -/
theorem altDet_rescale1 (W : FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 N)
    (s : (Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) (u : (MonoidAlgebra Lam (SignGroup b))ˣ) :
    altDet (rescale1 W s u) = (↑u⁻¹ : MonoidAlgebra Lam (SignGroup b)) * altDet W := by
  change (diagAt s (↑u⁻¹ : MonoidAlgebra Lam (SignGroup b)) * W.G1).det * W.G3.det * W.H0.det *
    W.H2.det = _
  rw [det_mul, det_diagAt, altDet]
  ring

/-- **The normalization by rescaling**: with `u := altDet W · c`, the rescaled bases satisfy
`altDet W' · c = 1`. PROVED. -/
theorem altDet_rescale1_normalized (W : FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 N)
    (s : (Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) (c : MonoidAlgebra Lam (SignGroup b))
    (u : (MonoidAlgebra Lam (SignGroup b))ˣ)
    (hu : (u : MonoidAlgebra Lam (SignGroup b)) = altDet W * c) :
    altDet (rescale1 W s u) * c = 1 := by
  rw [altDet_rescale1, mul_assoc, ← hu, Units.inv_mul]

end Rescale

section Shape

variable {b : ℕ} {N0 : Type} [DecidableEq N0]
  (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
  (W : FullBases (MonoidAlgebra Lam (SignGroup b)) C.m0 C.m1 C.m2 C.N)
  (j : Fin C.m0 ⊕ Unit ⊕ Fin C.m1) (u : (MonoidAlgebra Lam (SignGroup b))ˣ)

/-- **The support form of Lemma 9.7 survives the rescaling** at an old index `★ = inl j`
(entrywise: the `N`-rows of `G₁` and the `N`-columns of `H₁` are unchanged, and the `T`-columns are
scaled). PROVED. -/
theorem shape_rescale1 {eN : C.N ≃ Fin 2 × N0} {L : FrobeniusBlocks N0}
    (h : SupportShape (conjFull C W) eN L) :
    SupportShape (conjFull C (rescale1 W (Sum.inl j) u)) eN L := by
  have hB : (conjFull C (rescale1 W (Sum.inl j) u)).B = (conjFull C W).B :=
    toBlocks₂₂_mul_mul_diagAt j _ (W.G2 * fromBlocks C.P C.Q C.T C.B) W.H1
  have hY : (conjFull C (rescale1 W (Sum.inl j) u)).Y = (conjFull C W).Y :=
    toRows₂_diagAt_mul_assoc j _ W.G1 (fromRows C.c0 C.Y) W.H0
  refine ⟨?_, ?_, ?_⟩
  · rw [hB]
    exact h.hB0
  · exact toBlocks₂₁_mul_mul_diagAt_map (augR b) j _ (W.G2 * fromBlocks C.P C.Q C.T C.B) W.H1
      h.hT0
  · rw [hY]
    exact h.hY0

end Shape

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
