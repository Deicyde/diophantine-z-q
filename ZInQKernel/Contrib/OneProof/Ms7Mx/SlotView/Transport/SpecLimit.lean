import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Spec

/-!
# The transport (T), generic part: the specialized model of a re-based source

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 4401–4451, 5394–5425,
5509–5530).

The specialized augmented model `modelBased (rebaseSourceR S W).models U hU x` is the re-basing of
`modelBased S.models U hU x` by the `x`-specialized group-ring bases (`specBasis W x`), with the
identity on the class and functional slots; the multiplier of that basis change is the
`x`-specialization of the alternating determinant `altDet W`.

* `famD0`, `famD1`, `famD2` (definitions): the family-limit differentials, typed in the ranks of
  the source;
* `limR_toFour_d0`, `_d1`, `_d2`, `limR_cycle`, `limR_row` (PROVED): the family limit of the
  re-based source is the conjugate of the family limit, with class `G₁ z` and functional `λ H₂`;
* `specLimit_d0`, `_d1`, `_d2`, `specCycle_eq`, `specRow_eq` (PROVED): the specialized inner limit
  is the family limit carried by `ψₓ = (Λ → Frac 𝒪) ∘ evₓ`;
* `fourS`, `zS`, `lS`, `augS` (definitions): the specialized model of a source typed in its ranks;
  `modelBased_eq_augS` (PROVED, `rfl`);
* `altDet` (definition) and **`specBasis`** (definition): the integral basis change;
* **`augS_rebaseR`**, `specBasis_factor`, `specBasis_classPe/Qe`, `specBasis_funPo/Qo`
  (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix Filter
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup signEval sgnChar)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA ulimA signEval_ulimGA)
open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.MsRetarget (specLimit specCycle specRow specModels specCycle_hz
  specRow_hlam)
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate
open ZInQ.Contrib.OneProof.Ms7Mx.E3
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2)

/-! ### Generic matrix identities (any commutative ring) -/

section GenericMat

variable {R K : Type*} [CommRing R] [CommRing K]

theorem map_conj (f : R →+* K) {l m n p : Type*} [Fintype m] [Fintype n] (G : Matrix l m R)
    (D : Matrix m n R) (H : Matrix n p R) : (G * D * H).map f = G.map f * D.map f * H.map f := by
  rw [Matrix.map_mul, Matrix.map_mul]

theorem eq_conj_of {l m n p : Type*} [Fintype m] [Fintype n] {A : Matrix l p K}
    {G : Matrix l m K} {D D' : Matrix m n K} {H : Matrix n p K} (h1 : A = G * D' * H)
    (h2 : D' = D) : A = G * D * H := h2 ▸ h1

theorem comp_mulVec (f : R →+* K) {m n : Type*} [Fintype n] (G : Matrix m n R) (v : n → R) :
    f ∘ (G *ᵥ v) = G.map f *ᵥ (f ∘ v) := funext fun a => RingHom.map_mulVec f G v a

theorem comp_vecMul (f : R →+* K) {m n : Type*} [Fintype m] (v : m → R) (H : Matrix m n R) :
    f ∘ (v ᵥ* H) = (f ∘ v) ᵥ* H.map f := funext fun a => RingHom.map_vecMul f H v a

theorem eq_mulVec_of {m n : Type*} [Fintype n] {a : m → K} {G : Matrix m n K} {v v' : n → K}
    (h1 : a = G *ᵥ v') (h2 : v' = v) : a = G *ᵥ v := h2 ▸ h1

theorem eq_vecMul_of {m n : Type*} [Fintype m] {a : n → K} {H : Matrix m n K} {v v' : m → K}
    (h1 : a = v' ᵥ* H) (h2 : v' = v) : a = v ᵥ* H := h2 ▸ h1

variable {a c u : Type*}

/-- The even block-diagonal shape `(A ⊕ 1) ⊕ B` of inverse blocks is invertible. PROVED. -/
theorem blkE_mul_eq_one [Fintype a] [Fintype c] [Fintype u] [DecidableEq a] [DecidableEq c]
    [DecidableEq u] (A A' : Matrix a a R) (B B' : Matrix c c R) (hA : A * A' = 1)
    (hB : B * B' = 1) :
    fromBlocks (fromBlocks A 0 0 (1 : Matrix u u R)) 0 0 B *
      fromBlocks (fromBlocks A' 0 0 1) 0 0 B' = 1 := by
  rw [fromBlocks_multiply, fromBlocks_multiply, hA, hB]
  simp [fromBlocks_one]

/-- The odd block-diagonal shape `A ⊕ (B ⊕ 1)`. PROVED. -/
theorem blkO_mul_eq_one [Fintype a] [Fintype c] [Fintype u] [DecidableEq a] [DecidableEq c]
    [DecidableEq u] (A A' : Matrix a a R) (B B' : Matrix c c R) (hA : A * A' = 1)
    (hB : B * B' = 1) :
    fromBlocks A 0 0 (fromBlocks B 0 0 (1 : Matrix u u R)) *
      fromBlocks A' 0 0 (fromBlocks B' 0 0 1) = 1 := by
  rw [fromBlocks_multiply, fromBlocks_multiply, hA, hB]
  simp [fromBlocks_one]

theorem det_blkO [Fintype a] [Fintype c] [Fintype u] [DecidableEq a] [DecidableEq c]
    [DecidableEq u] (A : Matrix a a R) (B : Matrix c c R) :
    (fromBlocks A 0 0 (fromBlocks B 0 0 (1 : Matrix u u R))).det = A.det * B.det := by
  rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem det_blkE [Fintype a] [Fintype c] [Fintype u] [DecidableEq a] [DecidableEq c]
    [DecidableEq u] (A : Matrix a a R) (B : Matrix c c R) :
    (fromBlocks (fromBlocks A 0 0 (1 : Matrix u u R)) 0 0 B).det = A.det * B.det := by
  rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem blkE_row [DecidableEq a] [DecidableEq c] (A : Matrix a a R) (B : Matrix c c R) :
    ∀ j, (fromBlocks (fromBlocks A 0 0 (1 : Matrix Unit Unit R)) 0 0 B) (Sum.inl (Sum.inr ())) j =
      if j = Sum.inl (Sum.inr ()) then 1 else 0 := by
  rintro ((j | j) | j) <;> simp

theorem blkO_col [DecidableEq a] [DecidableEq c] (A : Matrix a a R) (B : Matrix c c R) :
    ∀ i, (fromBlocks A 0 0 (fromBlocks B 0 0 (1 : Matrix Unit Unit R))) i (Sum.inr (Sum.inr ())) =
      if i = Sum.inr (Sum.inr ()) then 1 else 0 := by
  rintro (i | (i | i)) <;> simp

theorem map_blkO [DecidableEq u] (f : R →+* K) (A : Matrix a a R) (B : Matrix c c R) :
    (fromBlocks A 0 0 (fromBlocks B 0 0 (1 : Matrix u u R))).map f =
      fromBlocks (A.map f) 0 0 (fromBlocks (B.map f) 0 0 1) := by
  ext (i | (i | i)) (j | (j | j)) <;> simp [Matrix.one_apply, apply_ite f]

theorem map_blkE [DecidableEq u] (f : R →+* K) (A : Matrix a a R) (B : Matrix c c R) :
    (fromBlocks (fromBlocks A 0 0 (1 : Matrix u u R)) 0 0 B).map f =
      fromBlocks (fromBlocks (A.map f) 0 0 1) 0 0 (B.map f) := by
  ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.one_apply, apply_ite f]

end GenericMat

section Limit

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)
  (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

/-- The family-limit differential in degree 0, typed in the ranks of `S`. -/
abbrev famD0 : Matrix (Ix1 S.m0 S.m1 N) (Fin S.m0) (MonoidAlgebra Lam (SignGroup b)) :=
  (familyLimit S.models U hU).toFour.d0

/-- Degree 1. -/
abbrev famD1 : Matrix (Ix2 S.m1 S.m2 N) (Ix1 S.m0 S.m1 N) (MonoidAlgebra Lam (SignGroup b)) :=
  (familyLimit S.models U hU).toFour.d1

/-- Degree 2. -/
abbrev famD2 : Matrix (Fin S.m2) (Ix2 S.m1 S.m2 N) (MonoidAlgebra Lam (SignGroup b)) :=
  (familyLimit S.models U hU).toFour.d2

/-- The family-limit class. -/
abbrev famZ : Ix1 S.m0 S.m1 N → MonoidAlgebra Lam (SignGroup b) :=
  S.models.limitCycle (ulimGA U hU)

/-- The family-limit functional. -/
abbrev famL : Ix2 S.m1 S.m2 N → MonoidAlgebra Lam (SignGroup b) :=
  S.models.limitRow (ulimGA U hU)

variable (W : FullBases (MonoidAlgebra Lam (SignGroup b)) S.m0 S.m1 S.m2 N)

theorem limit_fromCols {m n₁ n₂ : Type}
    (M : (i : ℕ) → Matrix m (n₁ ⊕ n₂) (MonoidAlgebra (ZInQ.Manuscript.RC.Limits.StageA i)
      (SignGroup b))) :
    (StageModels.pack M).map (ulimGA U hU) =
      fromCols ((StageModels.pack fun i => (M i).toCols₁).map (ulimGA U hU))
        ((StageModels.pack fun i => (M i).toCols₂).map (ulimGA U hU)) :=
  Matrix.ext fun r c => by rcases c with c | c <;> rfl

/-- The family limit of the re-based source, degree 0. PROVED. -/
theorem limR_toFour_d0 : famD0 (rebaseSourceR S W) U hU = W.G1 * famD0 S U hU * W.H0 :=
  (limit_fromRows U hU fun i => (rebaseSourceR S W).d0 i).symm.trans (limR_d0 S W U hU)

/-- Degree 1. PROVED. -/
theorem limR_toFour_d1 : famD1 (rebaseSourceR S W) U hU = W.G2 * famD1 S U hU * W.H1 :=
  (limit_fromBlocks U hU fun i => (rebaseSourceR S W).d1 i).symm.trans (limR_d1 S W U hU)

/-- Degree 2. PROVED. -/
theorem limR_toFour_d2 : famD2 (rebaseSourceR S W) U hU = W.G3 * famD2 S U hU * W.H2 :=
  (limit_fromCols U hU fun i => (rebaseSourceR S W).d2 i).symm.trans
    ((congrArg (fun F => (StageModels.pack F).map (ulimGA U hU)) (funext (rebaseR_d2 S W))).trans
      ((limit_conjR U hU W.G3 (fun i => S.d2 i) W.H2).trans
        (congrArg (fun X => W.G3 * X * W.H2) (limit_fromCols U hU fun i => S.d2 i))))

/-- The limit class of the re-based source is `G₁ z`. PROVED. -/
theorem limR_cycle : famZ (rebaseSourceR S W) U hU = W.G1 *ᵥ famZ S U hU := by
  funext a
  have e : (fun i => (rebaseSourceR S W).cycle i a) =
      ∑ k, ρP b (W.G1 a k) * (fun i => S.cycle i k) := by
    funext i
    rw [Finset.sum_apply, rebaseR_cycle]
    simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, ρP_apply]
    rfl
  change ulimGA U hU (fun i => (rebaseSourceR S W).cycle i a) =
    ∑ k, W.G1 a k * ulimGA U hU (fun i => S.cycle i k)
  rw [e, map_sum]
  simp only [map_mul, ulimGA_ρP]

/-- The limit functional of the re-based source is `λ H₂`. PROVED. -/
theorem limR_row : famL (rebaseSourceR S W) U hU = famL S U hU ᵥ* W.H2 := by
  funext a
  have e : (fun i => (rebaseSourceR S W).row i a) =
      ∑ k, (fun i => S.row i k) * ρP b (W.H2 k a) := by
    funext i
    rw [Finset.sum_apply, rebaseR_row]
    simp only [Matrix.vecMul, dotProduct, Pi.mul_apply, ρP_apply]
    rfl
  change ulimGA U hU (fun i => (rebaseSourceR S W).row i a) =
    ∑ k, ulimGA U hU (fun i => S.row i k) * W.H2 k a
  rw [e, map_sum]
  simp only [map_mul, ulimGA_ρP]

end Limit

section Spec

variable {b : ℕ} (M : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
  (x : Addr b)

/-- The specialization `Λ[G] → Frac 𝒪` at the address `x`. -/
abbrev ψx : MonoidAlgebra Lam (SignGroup b) →+* FractionRing OO :=
  (algebraMap Lam (FractionRing OO)).comp (signEval (O := Lam) (sgnChar x)).toRingHom

theorem specLimit_d0 : (specLimit M U hU x).toFour.d0 =
    (familyLimit M U hU).toFour.d0.map (ψx x) := by
  ext i j
  rcases i with i | i
  · exact congrArg (algebraMap Lam (FractionRing OO)) (signEval_ulimGA hU (sgnChar x) _).symm
  · exact congrArg (algebraMap Lam (FractionRing OO)) (signEval_ulimGA hU (sgnChar x) _).symm

theorem specLimit_d1 : (specLimit M U hU x).toFour.d1 =
    (familyLimit M U hU).toFour.d1.map (ψx x) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    exact congrArg (algebraMap Lam (FractionRing OO)) (signEval_ulimGA hU (sgnChar x) _).symm

theorem specLimit_d2 : (specLimit M U hU x).toFour.d2 =
    (familyLimit M U hU).toFour.d2.map (ψx x) := by
  ext i j
  rcases j with j | j <;>
    exact congrArg (algebraMap Lam (FractionRing OO)) (signEval_ulimGA hU (sgnChar x) _).symm

theorem specCycle_eq : specCycle M U hU x = ψx x ∘ M.limitCycle (ulimGA U hU) :=
  funext fun _ =>
    congrArg (algebraMap Lam (FractionRing OO)) (signEval_ulimGA hU (sgnChar x) _).symm

theorem specRow_eq : specRow M U hU x = ψx x ∘ M.limitRow (ulimGA U hU) :=
  funext fun _ =>
    congrArg (algebraMap Lam (FractionRing OO)) (signEval_ulimGA hU (sgnChar x) _).symm

end Spec

section Basis

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N]

/-- **The alternating determinant of group-ring bases** `det G₁ · det G₃ · det H₀ · det H₂`: the
multiplier of the re-basing (odd `G`, even `H`). Definition. -/
def altDet {m0 m1 m2 : ℕ} (W : FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 N) :
    MonoidAlgebra Lam (SignGroup b) :=
  W.G1.det * W.G3.det * W.H0.det * W.H2.det

/-- The `x`-specialization of a group-ring matrix, over `Λ`. -/
abbrev spx (x : Addr b) {m n : Type} (A : Matrix m n (MonoidAlgebra Lam (SignGroup b))) :
    Matrix m n Lambda :=
  A.map (signEval (O := Lam) (sgnChar x)).toRingHom

theorem spx_inv (x : Addr b) {m : Type} [Fintype m] [DecidableEq m]
    {A B : Matrix m m (MonoidAlgebra Lam (SignGroup b))} (h : A * B = 1) :
    spx x A * spx x B = 1 := by
  rw [spx, spx, ← Matrix.map_mul, h]
  exact Matrix.map_one _ (map_zero _) (map_one _)

variable (S : HomotopyFamilySource b N)
  (W : FullBases (MonoidAlgebra Lam (SignGroup b)) S.m0 S.m1 S.m2 N) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr b)

/-- The specialized inner limit of a source as a four-term complex, typed in its ranks. -/
abbrev fourS (T : HomotopyFamilySource b N) :
    FourCx (FractionRing OO) (Fin T.m0) (Ix1 T.m0 T.m1 N) (Ix2 T.m1 T.m2 N) (Fin T.m2) :=
  (specLimit T.models U hU x).toFour

/-- Its class. -/
abbrev zS (T : HomotopyFamilySource b N) : Ix1 T.m0 T.m1 N → FractionRing OO :=
  specCycle T.models U hU x

/-- Its functional. -/
abbrev lS (T : HomotopyFamilySource b N) : Ix2 T.m1 T.m2 N → FractionRing OO :=
  specRow T.models U hU x

theorem hzS (T : HomotopyFamilySource b N) : (fourS U hU x T).d1 *ᵥ zS U hU x T = 0 :=
  specCycle_hz T.models U hU x

theorem hlS (T : HomotopyFamilySource b N) : lS U hU x T ᵥ* (fourS U hU x T).d1 = 0 :=
  specRow_hlam T.models U hU x

/-- **The specialized augmented model, typed in the ranks** (`modelBased`). Definition. -/
abbrev augS (T : HomotopyFamilySource b N) :
    BasedCx (FractionRing OO) ((Fin T.m0 ⊕ Unit) ⊕ Ix2 T.m1 T.m2 N)
      (Ix1 T.m0 T.m1 N ⊕ (Fin T.m2 ⊕ Unit)) :=
  ((fourS U hU x T).aug (zS U hU x T) (lS U hU x T) (hzS U hU x T) (hlS U hU x T)).toBased

/-- It is `modelBased` of the source's models. PROVED (`rfl`). -/
theorem modelBased_eq_augS (T : HomotopyFamilySource b N) :
    (modelBased T.models U hU x : BasedCx (FractionRing OO) ((Fin T.m0 ⊕ Unit) ⊕ Ix2 T.m1 T.m2 N)
      (Ix1 T.m0 T.m1 N ⊕ (Fin T.m2 ⊕ Unit))) = augS U hU x T := rfl

/-- **The `x`-specialized re-basing**, an integral basis change of the specialized augmented model
of `S`: block-diagonal, the identity on the class and functional slots. Definition. -/
def specBasis : IntegralBasisChange (augS U hU x S) where
  Pe := fromBlocks (fromBlocks (spx x W.G0) 0 0 1) 0 0 (spx x W.G2)
  Qe := fromBlocks (fromBlocks (spx x W.H0) 0 0 1) 0 0 (spx x W.H2)
  Po := fromBlocks (spx x W.G1) 0 0 (fromBlocks (spx x W.G3) 0 0 1)
  Qo := fromBlocks (spx x W.H1) 0 0 (fromBlocks (spx x W.H3) 0 0 1)
  hPQe := blkE_mul_eq_one _ _ _ _ (spx_inv x W.e0) (spx_inv x W.e2)
  hPQo := blkO_mul_eq_one _ _ _ _ (spx_inv x W.e1) (spx_inv x W.e3)
  deg_Pe := hasDeg_fromBlocks (hasDeg_const _ 0) (hasDeg_const _ 2)
  deg_Qe := hasDeg_fromBlocks (hasDeg_const _ 0) (hasDeg_const _ 2)
  deg_Po := hasDeg_fromBlocks (hasDeg_const _ 1) (hasDeg_const _ 3)
  deg_Qo := hasDeg_fromBlocks (hasDeg_const _ 1) (hasDeg_const _ 3)

theorem specR_d0 : (fourS U hU x (rebaseSourceR S W)).d0 =
    HMul.hMul (HMul.hMul (W.G1.map (ψx x)) (fourS U hU x S).d0) (W.H0.map (ψx x)) :=
  eq_conj_of ((specLimit_d0 (rebaseSourceR S W).models U hU x).trans
      ((congrArg (fun A => A.map (ψx x)) (limR_toFour_d0 S U hU W)).trans
        (map_conj (ψx x) W.G1 (famD0 S U hU) W.H0))) (specLimit_d0 S.models U hU x).symm

theorem specR_d1 : (fourS U hU x (rebaseSourceR S W)).d1 =
    HMul.hMul (HMul.hMul (W.G2.map (ψx x)) (fourS U hU x S).d1) (W.H1.map (ψx x)) :=
  eq_conj_of ((specLimit_d1 (rebaseSourceR S W).models U hU x).trans
      ((congrArg (fun A => A.map (ψx x)) (limR_toFour_d1 S U hU W)).trans
        (map_conj (ψx x) W.G2 (famD1 S U hU) W.H1))) (specLimit_d1 S.models U hU x).symm

theorem specR_d2 : (fourS U hU x (rebaseSourceR S W)).d2 =
    HMul.hMul (HMul.hMul (W.G3.map (ψx x)) (fourS U hU x S).d2) (W.H2.map (ψx x)) :=
  eq_conj_of ((specLimit_d2 (rebaseSourceR S W).models U hU x).trans
      ((congrArg (fun A => A.map (ψx x)) (limR_toFour_d2 S U hU W)).trans
        (map_conj (ψx x) W.G3 (famD2 S U hU) W.H2))) (specLimit_d2 S.models U hU x).symm

theorem specR_z : zS U hU x (rebaseSourceR S W) =
    Matrix.mulVec (W.G1.map (ψx x)) (zS U hU x S) :=
  eq_mulVec_of ((specCycle_eq (rebaseSourceR S W).models U hU x).trans
      ((congrArg (fun v => ψx x ∘ v) (limR_cycle S U hU W)).trans
        (comp_mulVec (ψx x) W.G1 (famZ S U hU)))) (specCycle_eq S.models U hU x).symm

theorem specR_l : lS U hU x (rebaseSourceR S W) =
    Matrix.vecMul (lS U hU x S) (W.H2.map (ψx x)) :=
  eq_vecMul_of ((specRow_eq (rebaseSourceR S W).models U hU x).trans
      ((congrArg (fun v => ψx x ∘ v) (limR_row S U hU W)).trans
        (comp_vecMul (ψx x) (famL S U hU) W.H2))) (specRow_eq S.models U hU x).symm

/-- **The specialized model of the re-based source is the re-basing of the specialized model.**
PROVED. -/
theorem augS_rebaseR :
    augS U hU x (rebaseSourceR S W) = (augS U hU x S).rebase (specBasis S W U hU x).toField :=
  aug_toBased_conj (fourS U hU x S) (fourS U hU x (rebaseSourceR S W))
    (zS U hU x S) (zS U hU x (rebaseSourceR S W)) (lS U hU x S) (lS U hU x (rebaseSourceR S W))
    (hzS U hU x S) (hlS U hU x S) (hzS U hU x (rebaseSourceR S W))
    (hlS U hU x (rebaseSourceR S W))
    (W.G0.map (ψx x)) (W.H0.map (ψx x)) (W.G1.map (ψx x)) (W.H1.map (ψx x))
    (W.G2.map (ψx x)) (W.H2.map (ψx x)) (W.G3.map (ψx x)) (W.H3.map (ψx x))
    (specR_d0 S W U hU x) (specR_d1 S W U hU x) (specR_d2 S W U hU x) (specR_z S W U hU x)
    (specR_l S W U hU x) (specBasis S W U hU x).toField
    (map_blkO (algebraMap Lambda (FractionRing OO)) (spx x W.G1) (spx x W.G3))
    (map_blkE (algebraMap Lambda (FractionRing OO)) (spx x W.H0) (spx x W.H2))
    (map_blkE (algebraMap Lambda (FractionRing OO)) (spx x W.G0) (spx x W.G2))
    (map_blkO (algebraMap Lambda (FractionRing OO)) (spx x W.H1) (spx x W.H3))

theorem altDet_spec :
    (spx x W.G1).det * (spx x W.G3).det * ((spx x W.H0).det * (spx x W.H2).det) =
      signEval (O := Lam) (sgnChar x) (altDet W) := by
  have e : ∀ {m : Type} [Fintype m] [DecidableEq m]
      (A : Matrix m m (MonoidAlgebra Lam (SignGroup b))),
      (spx x A).det = (signEval (O := Lam) (sgnChar x)).toRingHom A.det := fun A =>
    (RingHom.map_det _ A).symm
  rw [e, e, e, e, altDet]
  simp only [map_mul]
  change _ = (signEval (O := Lam) (sgnChar x)).toRingHom _ *
    (signEval (O := Lam) (sgnChar x)).toRingHom _ * (signEval (O := Lam) (sgnChar x)).toRingHom _ *
    (signEval (O := Lam) (sgnChar x)).toRingHom _
  ring

/-- The multiplier of the specialized re-basing is the specialized alternating determinant.
PROVED. -/
theorem specBasis_factor :
    (specBasis S W U hU x).factor = signEval (O := Lam) (sgnChar x) (altDet W) :=
  (congrArg₂ (· * ·) (det_blkO (spx x W.G1) (spx x W.G3))
    (det_blkE (spx x W.H0) (spx x W.H2))).trans (altDet_spec S W x)

theorem specBasis_classPe : ∀ j, (specBasis S W U hU x).Pe (Sum.inl (Sum.inr ())) j =
    if j = Sum.inl (Sum.inr ()) then 1 else 0 :=
  blkE_row (spx x W.G0) (spx x W.G2)

theorem specBasis_classQe : ∀ j, (specBasis S W U hU x).Qe (Sum.inl (Sum.inr ())) j =
    if j = Sum.inl (Sum.inr ()) then 1 else 0 :=
  blkE_row (spx x W.H0) (spx x W.H2)

theorem specBasis_funPo : ∀ i, (specBasis S W U hU x).Po i (Sum.inr (Sum.inr ())) =
    if i = Sum.inr (Sum.inr ()) then 1 else 0 :=
  blkO_col (spx x W.G1) (spx x W.G3)

theorem specBasis_funQo : ∀ i, (specBasis S W U hU x).Qo i (Sum.inr (Sum.inr ())) =
    if i = Sum.inr (Sum.inr ()) then 1 else 0 :=
  blkO_col (spx x W.H1) (spx x W.H3)

end Basis

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
