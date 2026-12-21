import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Module

/-!
# Homotopy inverses up to a scalar, from bounds on cohomology

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5353) and Lemma 8.8 (tex 3919–3921: "their
adjugate identities multiplied by a fixed power of two survive the limit").

The linear algebra behind the stagewise comparison of (5.7c), over any commutative ring `R`, for
four-term complexes of finite free modules given by matrices:

* `CohomologyKilled` (definition): `μ` kills the cohomology of a five-term matrix complex;
* **`exists_homotopy_of_cohomologyKilled`** (PROVED): then `μ ^ 5` is null-homotopic;
* `LamQuasiIso` (definition): a chain map whose map on cohomology has kernel and cokernel
  killed by `μ`;
* `LamInverse` (definition): the fourteen identities of a homotopy inverse up to `λ`;
* **`coneKilled_of_lamQuasiIso`** (PROVED): the mapping cone of such a map has cohomology
  killed by `μ ^ 2`;
* **`lamInverseOfCone`** (definition, identities PROVED): a homotopy inverse read off a
  homotopy on the mapping cone;
* **`nonempty_lamInverse_of_lamQuasiIso`** (PROVED): a homotopy inverse up to `μ ^ 10`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open Matrix

variable {R : Type*} [CommRing R]

/-! ### Columns and blocks -/

/-- The columns of a product. PROVED. -/
theorem mulVec_col {γ δ ε : Type*} [Fintype δ] (D : Matrix γ δ R) (N : Matrix δ ε R) (j : ε) :
    (D *ᵥ fun k => N k j) = fun i => (D * N) i j := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **Columns lift along a matrix**: if every column of `N` is in the image of `D`, then
`N = D * H` for some `H`. PROVED. -/
theorem exists_mul_eq_of_cols {γ δ ε : Type*} [Fintype δ] (D : Matrix γ δ R)
    (N : Matrix γ ε R) (h : ∀ j : ε, ∃ y : δ → R, D *ᵥ y = fun i => N i j) :
    ∃ H : Matrix δ ε R, D * H = N := by
  choose y hy using h
  refine ⟨Matrix.of fun k j => y j k, ?_⟩
  ext i j
  have e := congrFun (hy j) i
  simp only [Matrix.mulVec, dotProduct] at e
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact e

/-- A matrix whose columns are zero is zero. PROVED. -/
theorem eq_zero_of_cols {γ ε : Type*} (N : Matrix γ ε R) (h : ∀ j : ε, (fun i => N i j) = 0) :
    N = 0 := by
  ext i j
  exact congrFun (h j) i

/-- **A bound on cohomology lifts matrices**: if `μ` times every cocycle of `Dnext` is in the
image of `Dprev`, then `μ • N = Dprev * H` for every `N` with `Dnext * N = 0`. PROVED. -/
theorem exists_mul_eq_smul {γ δ ε η : Type*} [Fintype γ] [Fintype δ] (Dprev : Matrix γ δ R)
    (Dnext : Matrix η γ R) (μ : R) (hk : ∀ x : γ → R, Dnext *ᵥ x = 0 → ∃ y, Dprev *ᵥ y = μ • x)
    (N : Matrix γ ε R) (hN : Dnext * N = 0) : ∃ H : Matrix δ ε R, Dprev * H = μ • N := by
  refine exists_mul_eq_of_cols Dprev (μ • N) fun j => ?_
  obtain ⟨y, hy⟩ := hk (fun i => N i j) (by rw [mulVec_col, hN]; rfl)
  refine ⟨y, hy.trans ?_⟩
  funext i
  simp [Matrix.smul_apply]

/-- A block matrix times a column of two blocks. PROVED. -/
theorem fromBlocks_mul_fromRows' {l m n p q : Type*} [Fintype l] [Fintype m]
    (A : Matrix p l R) (B : Matrix p m R) (C : Matrix q l R) (D : Matrix q m R)
    (X : Matrix l n R) (Y : Matrix m n R) :
    Matrix.fromBlocks A B C D * Matrix.fromRows X Y =
      Matrix.fromRows (A * X + B * Y) (C * X + D * Y) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- A row of two blocks times a block matrix. PROVED. -/
theorem fromCols_mul_fromBlocks' {l m n o p : Type*} [Fintype l] [Fintype m]
    (X : Matrix n l R) (Y : Matrix n m R) (A : Matrix l o R) (B : Matrix l p R)
    (C : Matrix m o R) (D : Matrix m p R) :
    Matrix.fromCols X Y * Matrix.fromBlocks A B C D =
      Matrix.fromCols (X * A + Y * C) (X * B + Y * D) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- A function on a sum is zero exactly when both of its parts are. PROVED. -/
theorem sum_elim_eq_zero_iff {α β : Type*} (a : α → R) (b : β → R) :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    cases i <;> rfl

/-- A scalar multiple of a function on a sum. PROVED. -/
theorem smul_sum_elim {α β : Type*} (c : R) (a : α → R) (b : β → R) :
    c • Sum.elim a b = Sum.elim (c • a) (c • b) := by
  funext i
  cases i <;> rfl

/-! ### A null-homotopy of a power of `μ` -/

section Homotopy

variable {γ0 γ1 γ2 γ3 γ4 : Type*} [Fintype γ0] [Fintype γ1] [Fintype γ2] [Fintype γ3]
  [Fintype γ4]

/-- **`μ` kills the cohomology of a five-term matrix complex** `D0, D1, D2, D3`: in each degree,
`μ` times a cocycle is a coboundary. Definition. -/
structure CohomologyKilled (D0 : Matrix γ1 γ0 R) (D1 : Matrix γ2 γ1 R) (D2 : Matrix γ3 γ2 R)
    (D3 : Matrix γ4 γ3 R) (μ : R) : Prop where
  k0 : ∀ x : γ0 → R, D0 *ᵥ x = 0 → μ • x = 0
  k1 : ∀ x : γ1 → R, D1 *ᵥ x = 0 → ∃ y, D0 *ᵥ y = μ • x
  k2 : ∀ x : γ2 → R, D2 *ᵥ x = 0 → ∃ y, D1 *ᵥ y = μ • x
  k3 : ∀ x : γ3 → R, D3 *ᵥ x = 0 → ∃ y, D2 *ᵥ y = μ • x
  k4 : ∀ x : γ4 → R, ∃ y, D3 *ᵥ y = μ • x

variable [DecidableEq γ0] [DecidableEq γ1] [DecidableEq γ2] [DecidableEq γ3] [DecidableEq γ4]

/-- **A bound on cohomology gives a null-homotopy of a power** (descending induction, lifting
along the free terms): if `μ` kills the cohomology of the five-term complex `D`, then
`d H + H d = μ ^ 5` for some `H`. PROVED. -/
theorem exists_homotopy_of_cohomologyKilled {D0 : Matrix γ1 γ0 R} {D1 : Matrix γ2 γ1 R}
    {D2 : Matrix γ3 γ2 R} {D3 : Matrix γ4 γ3 R} (h10 : D1 * D0 = 0) (h21 : D2 * D1 = 0)
    (h32 : D3 * D2 = 0) {μ : R} (hK : CohomologyKilled D0 D1 D2 D3 μ) :
    ∃ (H1 : Matrix γ0 γ1 R) (H2 : Matrix γ1 γ2 R) (H3 : Matrix γ2 γ3 R)
      (H4 : Matrix γ3 γ4 R),
      H1 * D0 = μ ^ 5 • 1 ∧ D0 * H1 + H2 * D1 = μ ^ 5 • 1 ∧ D1 * H2 + H3 * D2 = μ ^ 5 • 1 ∧
        D2 * H3 + H4 * D3 = μ ^ 5 • 1 ∧ D3 * H4 = μ ^ 5 • 1 := by
  obtain ⟨H4, e4⟩ : ∃ H4 : Matrix γ3 γ4 R, D3 * H4 = μ • (1 : Matrix γ4 γ4 R) := by
    refine exists_mul_eq_of_cols D3 _ fun j => ?_
    obtain ⟨y, hy⟩ := hK.k4 (Pi.single j 1)
    refine ⟨y, hy.trans ?_⟩
    funext i
    simp [Matrix.smul_apply, Matrix.one_apply, Pi.single_apply]
  obtain ⟨H3, e3⟩ := exists_mul_eq_smul D2 D3 μ hK.k3 (μ • (1 : Matrix γ3 γ3 R) - H4 * D3) (by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, e4,
      Matrix.smul_mul, Matrix.one_mul, sub_self])
  obtain ⟨H2, e2⟩ := exists_mul_eq_smul D1 D2 μ hK.k2
    (μ ^ 2 • (1 : Matrix γ2 γ2 R) - H3 * D2) (by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, e3,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, h32,
      Matrix.mul_zero, sub_zero, smul_smul, ← pow_two, sub_self])
  obtain ⟨H1, e1⟩ := exists_mul_eq_smul D0 D1 μ hK.k1
    (μ ^ 3 • (1 : Matrix γ1 γ1 R) - H2 * D1) (by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, e2,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, h21,
      Matrix.mul_zero, sub_zero, smul_smul, ← pow_succ', sub_self])
  have e0 : μ • (H1 * D0 - μ ^ 4 • (1 : Matrix γ0 γ0 R)) = 0 := by
    refine eq_zero_of_cols _ fun j => ?_
    have hz : D0 * (H1 * D0 - μ ^ 4 • (1 : Matrix γ0 γ0 R)) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, e1, Matrix.smul_mul, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, h10, Matrix.mul_zero, sub_zero,
        smul_smul, ← pow_succ', Matrix.mul_smul, Matrix.mul_one, sub_self]
    have hk := hK.k0 (fun i => (H1 * D0 - μ ^ 4 • (1 : Matrix γ0 γ0 R)) i j)
      (by rw [mulVec_col, hz]; rfl)
    funext i
    have hi := congrFun hk i
    simpa [Matrix.smul_apply] using hi
  refine ⟨μ • H1, μ ^ 2 • H2, μ ^ 3 • H3, μ ^ 4 • H4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul]
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_succ'] at e0
    exact e0
  · rw [Matrix.mul_smul, Matrix.smul_mul, e1]
    module
  · rw [Matrix.mul_smul, Matrix.smul_mul, e2]
    module
  · rw [Matrix.mul_smul, Matrix.smul_mul, e3]
    module
  · rw [Matrix.mul_smul, e4]
    module

end Homotopy

/-! ### The mapping cone of a map of four-term matrix complexes -/

section Cone

variable {α0 α1 α2 α3 β0 β1 β2 β3 : Type*} [Fintype α0] [Fintype α1] [Fintype α2]
  [Fintype α3] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]

/-- The first differential of the mapping cone of `f` (degree `-1` to `0`). Definition. -/
def coneD0 (A0 : Matrix α1 α0 R) (f0 : Matrix β0 α0 R) : Matrix (α1 ⊕ β0) α0 R :=
  Matrix.fromRows (-A0) f0

/-- The second differential of the mapping cone of `f`. Definition. -/
def coneD1 (A1 : Matrix α2 α1 R) (f1 : Matrix β1 α1 R) (T0 : Matrix β1 β0 R) :
    Matrix (α2 ⊕ β1) (α1 ⊕ β0) R :=
  Matrix.fromBlocks (-A1) 0 f1 T0

/-- The third differential of the mapping cone of `f`. Definition. -/
def coneD2 (A2 : Matrix α3 α2 R) (f2 : Matrix β2 α2 R) (T1 : Matrix β2 β1 R) :
    Matrix (α3 ⊕ β2) (α2 ⊕ β1) R :=
  Matrix.fromBlocks (-A2) 0 f2 T1

/-- The last differential of the mapping cone of `f` (degree `2` to `3`). Definition. -/
def coneD3 (f3 : Matrix β3 α3 R) (T2 : Matrix β3 β2 R) : Matrix β3 (α3 ⊕ β2) R :=
  Matrix.fromCols f3 T2

variable (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
  (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R)
  (f0 : Matrix β0 α0 R) (f1 : Matrix β1 α1 R) (f2 : Matrix β2 α2 R) (f3 : Matrix β3 α3 R)

/-- **A map of four-term matrix complexes that is invertible up to `μ` on cohomology**: on
cocycles, the kernel and the cokernel of the map on cohomology are killed by `μ`.
Definition. -/
structure LamQuasiIso (μ : R) : Prop where
  ker0 : ∀ x : α0 → R, A0 *ᵥ x = 0 → f0 *ᵥ x = 0 → μ • x = 0
  ker1 : ∀ x : α1 → R, A1 *ᵥ x = 0 → ∀ y, f1 *ᵥ x = T0 *ᵥ y → ∃ x', A0 *ᵥ x' = μ • x
  ker2 : ∀ x : α2 → R, A2 *ᵥ x = 0 → ∀ y, f2 *ᵥ x = T1 *ᵥ y → ∃ x', A1 *ᵥ x' = μ • x
  ker3 : ∀ x : α3 → R, ∀ y, f3 *ᵥ x = T2 *ᵥ y → ∃ x', A2 *ᵥ x' = μ • x
  coker0 : ∀ y : β0 → R, T0 *ᵥ y = 0 → ∃ x, A0 *ᵥ x = 0 ∧ μ • y = f0 *ᵥ x
  coker1 : ∀ y : β1 → R, T1 *ᵥ y = 0 →
    ∃ x, A1 *ᵥ x = 0 ∧ ∃ y', μ • y = f1 *ᵥ x + T0 *ᵥ y'
  coker2 : ∀ y : β2 → R, T2 *ᵥ y = 0 →
    ∃ x, A2 *ᵥ x = 0 ∧ ∃ y', μ • y = f2 *ᵥ x + T1 *ᵥ y'
  coker3 : ∀ y : β3 → R, ∃ x y', μ • y = f3 *ᵥ x + T2 *ᵥ y'

variable {A0 A1 A2 T0 T1 T2 f0 f1 f2 f3}

omit [Fintype α0] [Fintype α2] [Fintype β1] in
/-- The mapping cone is a complex: first composite. PROVED. -/
theorem coneD1_mul_coneD0 (hA : A1 * A0 = 0) (hc0 : f1 * A0 = T0 * f0) :
    coneD1 A1 f1 T0 * coneD0 A0 f0 = 0 := by
  rw [coneD1, coneD0, fromBlocks_mul_fromRows', ← Matrix.fromRows_zero]
  congr 1
  · rw [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hA]
  · rw [Matrix.mul_neg, hc0, neg_add_cancel]

omit [Fintype α1] [Fintype α3] [Fintype β0] [Fintype β2] in
/-- The mapping cone is a complex: second composite. PROVED. -/
theorem coneD2_mul_coneD1 (hA : A2 * A1 = 0) (hT : T1 * T0 = 0) (hc1 : f2 * A1 = T1 * f1) :
    coneD2 A2 f2 T1 * coneD1 A1 f1 T0 = 0 := by
  rw [coneD2, coneD1, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]
  congr 1
  · rw [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hA]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [Matrix.mul_neg, hc1, neg_add_cancel]
  · rw [Matrix.mul_zero, zero_add, hT]

omit [Fintype α2] [Fintype β1] [Fintype β3] in
/-- The mapping cone is a complex: last composite. PROVED. -/
theorem coneD3_mul_coneD2 (hT : T2 * T1 = 0) (hc2 : f3 * A2 = T2 * f2) :
    coneD3 f3 T2 * coneD2 A2 f2 T1 = 0 := by
  rw [coneD3, coneD2, fromCols_mul_fromBlocks', ← Matrix.fromCols_zero]
  congr 1
  · rw [Matrix.mul_neg, hc2, neg_add_cancel]
  · rw [Matrix.mul_zero, zero_add, hT]

omit [Fintype β3] in
/-- **The mapping cone of a map invertible up to `μ` on cohomology has cohomology killed by
`μ ^ 2`** (the long exact sequence, on cocycles). PROVED. -/
theorem coneKilled_of_lamQuasiIso (hc0 : f1 * A0 = T0 * f0) (hc1 : f2 * A1 = T1 * f1)
    (hc2 : f3 * A2 = T2 * f2) {μ : R} (hq : LamQuasiIso A0 A1 A2 T0 T1 T2 f0 f1 f2 f3 μ) :
    CohomologyKilled (coneD0 A0 f0) (coneD1 A1 f1 T0) (coneD2 A2 f2 T1) (coneD3 f3 T2)
      (μ ^ 2) where
  k0 x hx := by
    rw [coneD0, Matrix.fromRows_mulVec, sum_elim_eq_zero_iff, Matrix.neg_mulVec,
      neg_eq_zero] at hx
    rw [pow_two, mul_smul, hq.ker0 x hx.1 hx.2, smul_zero]
  k1 x hx := by
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = Sum.elim a b :=
      ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩
    rw [coneD1, Matrix.fromBlocks_mulVec, sum_elim_eq_zero_iff] at hx
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
      Matrix.neg_mulVec, neg_eq_zero] at hx
    obtain ⟨ha, hab⟩ := hx
    obtain ⟨a', ha'⟩ := hq.ker1 a ha (-b)
      (by rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero, hab])
    have hb' : T0 *ᵥ (μ • b + f0 *ᵥ a') = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hc0,
        ← Matrix.mulVec_mulVec, ha', Matrix.mulVec_smul, ← smul_add, add_comm, hab, smul_zero]
    obtain ⟨x0, hx0, hμ⟩ := hq.coker0 _ hb'
    refine ⟨-(μ • a') + x0, ?_⟩
    rw [coneD0, Matrix.fromRows_mulVec, smul_sum_elim]
    congr 1
    · rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, ha', hx0,
        add_zero, neg_neg, smul_smul, ← pow_two]
    · rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, ← hμ]
      module
  k2 x hx := by
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = Sum.elim a b :=
      ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩
    rw [coneD2, Matrix.fromBlocks_mulVec, sum_elim_eq_zero_iff] at hx
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
      Matrix.neg_mulVec, neg_eq_zero] at hx
    obtain ⟨ha, hab⟩ := hx
    obtain ⟨a', ha'⟩ := hq.ker2 a ha (-b)
      (by rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero, hab])
    have hb' : T1 *ᵥ (μ • b + f1 *ᵥ a') = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hc1,
        ← Matrix.mulVec_mulVec, ha', Matrix.mulVec_smul, ← smul_add, add_comm, hab, smul_zero]
    obtain ⟨x1, hx1, y1, hμ⟩ := hq.coker1 _ hb'
    refine ⟨Sum.elim (-(μ • a') + x1) y1, ?_⟩
    rw [coneD1, Matrix.fromBlocks_mulVec, smul_sum_elim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
    congr 1
    · rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, ha', hx1,
        add_zero, neg_neg, smul_smul, ← pow_two]
    · rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, add_assoc, ← hμ]
      module
  k3 x hx := by
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = Sum.elim a b :=
      ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩
    rw [coneD3, Matrix.fromCols_mulVec] at hx
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hx
    obtain ⟨a', ha'⟩ := hq.ker3 a (-b)
      (by rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero, hx])
    have hb' : T2 *ᵥ (μ • b + f2 *ᵥ a') = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hc2,
        ← Matrix.mulVec_mulVec, ha', Matrix.mulVec_smul, ← smul_add, add_comm, hx, smul_zero]
    obtain ⟨x2, hx2, y2, hμ⟩ := hq.coker2 _ hb'
    refine ⟨Sum.elim (-(μ • a') + x2) y2, ?_⟩
    rw [coneD2, Matrix.fromBlocks_mulVec, smul_sum_elim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
    congr 1
    · rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, ha', hx2,
        add_zero, neg_neg, smul_smul, ← pow_two]
    · rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, add_assoc, ← hμ]
      module
  k4 y := by
    obtain ⟨x, y', hμ⟩ := hq.coker3 y
    refine ⟨Sum.elim (μ • x) (μ • y'), ?_⟩
    rw [coneD3, Matrix.fromCols_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, ← hμ, smul_smul, ← pow_two]

section Inverse

variable [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]

variable (A0 A1 A2 T0 T1 T2 f0 f1 f2 f3) in
/-- **A homotopy inverse of `f` up to `λ`** (exact identities over `R`): a chain map `g` back,
and homotopies `h` on the source and `k` on the target with `g f = λ + d h + h d` and
`f g = λ + d k + k d`. Definition (data). -/
structure LamInverse (lam : R) where
  g0 : Matrix α0 β0 R
  g1 : Matrix α1 β1 R
  g2 : Matrix α2 β2 R
  g3 : Matrix α3 β3 R
  h1 : Matrix α0 α1 R
  h2 : Matrix α1 α2 R
  h3 : Matrix α2 α3 R
  k1 : Matrix β0 β1 R
  k2 : Matrix β1 β2 R
  k3 : Matrix β2 β3 R
  d0 : g1 * T0 = A0 * g0
  d1 : g2 * T1 = A1 * g1
  d2 : g3 * T2 = A2 * g2
  e0 : g0 * f0 = lam • 1 + h1 * A0
  e1 : g1 * f1 = lam • 1 + A0 * h1 + h2 * A1
  e2 : g2 * f2 = lam • 1 + A1 * h2 + h3 * A2
  e3 : g3 * f3 = lam • 1 + A2 * h3
  e0' : f0 * g0 = lam • 1 + k1 * T0
  e1' : f1 * g1 = lam • 1 + T0 * k1 + k2 * T1
  e2' : f2 * g2 = lam • 1 + T1 * k2 + k3 * T2
  e3' : f3 * g3 = lam • 1 + T2 * k3

omit [Fintype α1] [Fintype β0] [DecidableEq α0] [DecidableEq α2] [DecidableEq β1] in
/-- The blocks of the homotopy identity in degree zero of the cone. PROVED. -/
theorem cone_blocks1 {ν : R} (H1 : Matrix α0 (α1 ⊕ β0) R) (H2 : Matrix (α1 ⊕ β0) (α2 ⊕ β1) R)
    (h : coneD0 A0 f0 * H1 + H2 * coneD1 A1 f1 T0 = ν • 1) :
    -A0 * H1.toCols₁ + (H2.toBlocks₁₁ * -A1 + H2.toBlocks₁₂ * f1) = ν • 1 ∧
      -A0 * H1.toCols₂ + H2.toBlocks₁₂ * T0 = 0 ∧
      f0 * H1.toCols₂ + H2.toBlocks₂₂ * T0 = ν • 1 := by
  rw [← Matrix.fromCols_toCols H1, ← Matrix.fromBlocks_toBlocks H2, coneD0, coneD1,
    Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at h
  simp only [Matrix.mul_zero, zero_add, smul_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.2⟩

omit [Fintype α2] [Fintype β1] [DecidableEq α1] [DecidableEq α3] [DecidableEq β0]
  [DecidableEq β2] in
/-- The blocks of the homotopy identity in degree one of the cone. PROVED. -/
theorem cone_blocks2 {ν : R} (H2 : Matrix (α1 ⊕ β0) (α2 ⊕ β1) R)
    (H3 : Matrix (α2 ⊕ β1) (α3 ⊕ β2) R)
    (h : coneD1 A1 f1 T0 * H2 + H3 * coneD2 A2 f2 T1 = ν • 1) :
    -A1 * H2.toBlocks₁₁ + (H3.toBlocks₁₁ * -A2 + H3.toBlocks₁₂ * f2) = ν • 1 ∧
      -A1 * H2.toBlocks₁₂ + H3.toBlocks₁₂ * T1 = 0 ∧
      f1 * H2.toBlocks₁₂ + T0 * H2.toBlocks₂₂ + H3.toBlocks₂₂ * T1 = ν • 1 := by
  rw [← Matrix.fromBlocks_toBlocks H2, ← Matrix.fromBlocks_toBlocks H3, coneD1, coneD2,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.2⟩

omit [Fintype α3] [Fintype β2] [DecidableEq α2] [DecidableEq β1] [DecidableEq β3] in
/-- The blocks of the homotopy identity in degree two of the cone. PROVED. -/
theorem cone_blocks3 {ν : R} (H3 : Matrix (α2 ⊕ β1) (α3 ⊕ β2) R) (H4 : Matrix (α3 ⊕ β2) β3 R)
    (h : coneD2 A2 f2 T1 * H3 + H4 * coneD3 f3 T2 = ν • 1) :
    -A2 * H3.toBlocks₁₁ + H4.toRows₁ * f3 = ν • 1 ∧
      -A2 * H3.toBlocks₁₂ + H4.toRows₁ * T2 = 0 ∧
      f2 * H3.toBlocks₁₂ + T1 * H3.toBlocks₂₂ + H4.toRows₂ * T2 = ν • 1 := by
  rw [← Matrix.fromBlocks_toBlocks H3, ← Matrix.fromRows_toRows H4, coneD2, coneD3,
    Matrix.fromBlocks_multiply, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at h
  simp only [Matrix.zero_mul, add_zero, smul_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **A homotopy inverse up to `ν` read off a homotopy `H` on the mapping cone**:
`g` is the block of `H` from the target to the source, `h` its source block, and `k` minus its
target block. Definition (identities PROVED). -/
def lamInverseOfCone {ν : R} (H1 : Matrix α0 (α1 ⊕ β0) R) (H2 : Matrix (α1 ⊕ β0) (α2 ⊕ β1) R)
    (H3 : Matrix (α2 ⊕ β1) (α3 ⊕ β2) R) (H4 : Matrix (α3 ⊕ β2) β3 R)
    (h0 : H1 * coneD0 A0 f0 = ν • 1)
    (h1 : coneD0 A0 f0 * H1 + H2 * coneD1 A1 f1 T0 = ν • 1)
    (h2 : coneD1 A1 f1 T0 * H2 + H3 * coneD2 A2 f2 T1 = ν • 1)
    (h3 : coneD2 A2 f2 T1 * H3 + H4 * coneD3 f3 T2 = ν • 1)
    (h4 : coneD3 f3 T2 * H4 = ν • 1) :
    LamInverse A0 A1 A2 T0 T1 T2 f0 f1 f2 f3 ν where
  g0 := H1.toCols₂
  g1 := H2.toBlocks₁₂
  g2 := H3.toBlocks₁₂
  g3 := H4.toRows₁
  h1 := H1.toCols₁
  h2 := H2.toBlocks₁₁
  h3 := H3.toBlocks₁₁
  k1 := -H2.toBlocks₂₂
  k2 := -H3.toBlocks₂₂
  k3 := -H4.toRows₂
  d0 := by
    have e := (cone_blocks1 H1 H2 h1).2.1
    rw [Matrix.neg_mul, neg_add_eq_zero] at e
    exact e.symm
  d1 := by
    have e := (cone_blocks2 H2 H3 h2).2.1
    rw [Matrix.neg_mul, neg_add_eq_zero] at e
    exact e.symm
  d2 := by
    have e := (cone_blocks3 H3 H4 h3).2.1
    rw [Matrix.neg_mul, neg_add_eq_zero] at e
    exact e.symm
  e0 := by
    rw [← Matrix.fromCols_toCols H1, coneD0, Matrix.fromCols_mul_fromRows] at h0
    rw [← h0, Matrix.mul_neg]
    abel
  e1 := by
    have e := (cone_blocks1 H1 H2 h1).1
    rw [← e, Matrix.neg_mul, Matrix.mul_neg]
    abel
  e2 := by
    have e := (cone_blocks2 H2 H3 h2).1
    rw [← e, Matrix.neg_mul, Matrix.mul_neg]
    abel
  e3 := by
    have e := (cone_blocks3 H3 H4 h3).1
    rw [← e, Matrix.neg_mul]
    abel
  e0' := by
    have e := (cone_blocks1 H1 H2 h1).2.2
    rw [← e, Matrix.neg_mul]
    abel
  e1' := by
    have e := (cone_blocks2 H2 H3 h2).2.2
    rw [← e, Matrix.neg_mul, Matrix.mul_neg]
    abel
  e2' := by
    have e := (cone_blocks3 H3 H4 h3).2.2
    rw [← e, Matrix.neg_mul, Matrix.mul_neg]
    abel
  e3' := by
    rw [← Matrix.fromRows_toRows H4, coneD3, Matrix.fromCols_mul_fromRows] at h4
    rw [← h4, Matrix.mul_neg]
    abel

/-- **A map of four-term complexes invertible up to `μ` on cohomology has a homotopy inverse
up to `μ ^ 10`**. PROVED. -/
theorem nonempty_lamInverse_of_lamQuasiIso (hA10 : A1 * A0 = 0) (hA21 : A2 * A1 = 0)
    (hT10 : T1 * T0 = 0) (hT21 : T2 * T1 = 0) (hc0 : f1 * A0 = T0 * f0)
    (hc1 : f2 * A1 = T1 * f1) (hc2 : f3 * A2 = T2 * f2) {μ : R}
    (hq : LamQuasiIso A0 A1 A2 T0 T1 T2 f0 f1 f2 f3 μ) :
    Nonempty (LamInverse A0 A1 A2 T0 T1 T2 f0 f1 f2 f3 (μ ^ 10)) := by
  obtain ⟨H1, H2, H3, H4, h0, h1, h2, h3, h4⟩ := exists_homotopy_of_cohomologyKilled
    (coneD1_mul_coneD0 hA10 hc0) (coneD2_mul_coneD1 hA21 hT10 hc1) (coneD3_mul_coneD2 hT21 hc2)
    (coneKilled_of_lamQuasiIso hc0 hc1 hc2 hq)
  rw [← pow_mul] at h0 h1 h2 h3 h4
  exact ⟨lamInverseOfCone H1 H2 H3 H4 h0 h1 h2 h3 h4⟩

end Inverse

end Cone

end ZInQ.Contrib.OneProof.Ms3StageInverse
