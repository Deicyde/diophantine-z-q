import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeHE
import ZInQKernel.Contrib.OneProof.Ms7E3.Padding.Homotopy

/-!
# clrIn-univ, chain-built transfer (γ): two model equivalences of one complex as matrices

Two concrete model equivalences `E₁ : X ⇄ Y` and `E₂ : X ⇄ Z` of the same graded complex, with
four-term free bases on `Y` and `Z`, give a homotopy equivalence `Y ≃ Z` in matrix form:
**`heqI_of_models`** (definition). Its maps are `F = p₂ ∘ i₁` and `G = p₁ ∘ i₂`, with homotopies
`H_Y = hY₁ + p₁ hX₂ i₁` and `H_Z = hY₂ + p₂ hX₁ i₂`.

* `models_comm_F/_G` (PROVED): `F` and `G` are chain maps;
* `models_homotopy_Y/_Z` (PROVED): `1 − G F = d H_Y + H_Y d`, and the same on `Z`, between any
  adjacent degrees.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Contrib.OneProof.Ms7E3.Padding (GModelEquivalence)
open ZInQ.Manuscript.RC.Wiring (FourFree matIn matIn_comp matIn_add matIn_sub matIn_zero matIn_id)

section Lin

variable {A : Type} [CommRing A] {X Y Z : GCx A} (E₁ : GModelEquivalence X Y)
  (E₂ : GModelEquivalence X Z)

/-- The forward map `F = p₂ ∘ i₁`. Definition. -/
abbrev mF (n : ℤ) : Y.X n →ₗ[A] Z.X n := E₂.p.f n n rfl ∘ₗ E₁.i.f n n rfl

/-- The backward map `G = p₁ ∘ i₂`. Definition. -/
abbrev mG (n : ℤ) : Z.X n →ₗ[A] Y.X n := E₁.p.f n n rfl ∘ₗ E₂.i.f n n rfl

/-- The homotopy on `Y`. Definition. -/
abbrev mHY (a b : ℤ) (hab : b + 1 = a) : Y.X a →ₗ[A] Y.X b :=
  E₁.hY a b hab + E₁.p.f b b rfl ∘ₗ E₂.hX a b hab ∘ₗ E₁.i.f a a rfl

/-- The homotopy on `Z`. Definition. -/
abbrev mHZ (a b : ℤ) (hab : b + 1 = a) : Z.X a →ₗ[A] Z.X b :=
  E₂.hY a b hab + E₂.p.f b b rfl ∘ₗ E₁.hX a b hab ∘ₗ E₂.i.f a a rfl

/-- A chain map commutes with the differential. PROVED. -/
theorem ghom_comm {P Q : GCx A} (φ : GHom P Q) (a b : ℤ) (h : a + 1 = b) (x : P.X a) :
    φ.f b b rfl (P.d a b h x) = Q.d a b h (φ.f a a rfl x) :=
  φ.comm a b a b rfl h h rfl x

/-- `F` is a chain map. PROVED. -/
theorem models_comm_F (a b : ℤ) (h : a + 1 = b) (y : Y.X a) :
    mF E₁ E₂ b (Y.d a b h y) = Z.d a b h (mF E₁ E₂ a y) := by
  simp only [mF, LinearMap.comp_apply]
  rw [ghom_comm E₁.i, ghom_comm E₂.p]

/-- `G` is a chain map. PROVED. -/
theorem models_comm_G (a b : ℤ) (h : a + 1 = b) (z : Z.X a) :
    mG E₁ E₂ b (Z.d a b h z) = Y.d a b h (mG E₁ E₂ a z) := by
  simp only [mG, LinearMap.comp_apply]
  rw [ghom_comm E₂.i, ghom_comm E₁.p]

/-- The homotopy identity of a model equivalence between any adjacent degrees. PROVED. -/
theorem homotopyX_at (E : GModelEquivalence X Y) (a n b : ℤ) (ha : a + 1 = n) (hb : n + 1 = b)
    (x : X.X n) :
    x - E.i.f n n rfl (E.p.f n n rfl x) = X.d a n ha (E.hX n a ha x) + E.hX b n hb (X.d n b hb x) := by
  obtain rfl : a = n - 1 := by omega
  obtain rfl : b = n + 1 := by omega
  exact E.homotopyX n x

/-- The model-side homotopy identity between any adjacent degrees. PROVED. -/
theorem homotopyY_at (E : GModelEquivalence X Y) (a n b : ℤ) (ha : a + 1 = n) (hb : n + 1 = b)
    (y : Y.X n) :
    y - E.p.f n n rfl (E.i.f n n rfl y) = Y.d a n ha (E.hY n a ha y) + E.hY b n hb (Y.d n b hb y) := by
  obtain rfl : a = n - 1 := by omega
  obtain rfl : b = n + 1 := by omega
  exact E.homotopyY n y

/-- **`1 − G F = d H_Y + H_Y d`** on `Y`. PROVED. -/
theorem models_homotopy_Y (a n b : ℤ) (ha : a + 1 = n) (hb : n + 1 = b) (y : Y.X n) :
    y - mG E₁ E₂ n (mF E₁ E₂ n y) =
      Y.d a n ha (mHY E₁ E₂ n a ha y) + mHY E₁ E₂ b n hb (Y.d n b hb y) := by
  have h1 := homotopyY_at E₁ a n b ha hb y
  have h2 := congrArg (E₁.p.f n n rfl) (homotopyX_at E₂ a n b ha hb (E₁.i.f n n rfl y))
  rw [map_sub, map_add, ghom_comm E₁.p, ← ghom_comm E₁.i] at h2
  simp only [mG, mF, mHY, LinearMap.comp_apply, LinearMap.add_apply, map_add]
  rw [show y - E₁.p.f n n rfl (E₂.i.f n n rfl (E₂.p.f n n rfl (E₁.i.f n n rfl y))) =
      (y - E₁.p.f n n rfl (E₁.i.f n n rfl y)) + (E₁.p.f n n rfl (E₁.i.f n n rfl y) -
        E₁.p.f n n rfl (E₂.i.f n n rfl (E₂.p.f n n rfl (E₁.i.f n n rfl y)))) by abel, h1, h2]
  abel

/-- **`1 − F G = d H_Z + H_Z d`** on `Z`. PROVED. -/
theorem models_homotopy_Z (a n b : ℤ) (ha : a + 1 = n) (hb : n + 1 = b) (z : Z.X n) :
    z - mF E₁ E₂ n (mG E₁ E₂ n z) =
      Z.d a n ha (mHZ E₁ E₂ n a ha z) + mHZ E₁ E₂ b n hb (Z.d n b hb z) := by
  have h1 := homotopyY_at E₂ a n b ha hb z
  have h2 := congrArg (E₂.p.f n n rfl) (homotopyX_at E₁ a n b ha hb (E₂.i.f n n rfl z))
  rw [map_sub, map_add, ghom_comm E₂.p, ← ghom_comm E₂.i] at h2
  simp only [mG, mF, mHZ, LinearMap.comp_apply, LinearMap.add_apply, map_add]
  rw [show z - E₂.p.f n n rfl (E₁.i.f n n rfl (E₁.p.f n n rfl (E₂.i.f n n rfl z))) =
      (z - E₂.p.f n n rfl (E₂.i.f n n rfl z)) + (E₂.p.f n n rfl (E₂.i.f n n rfl z) -
        E₂.p.f n n rfl (E₁.i.f n n rfl (E₁.p.f n n rfl (E₂.i.f n n rfl z)))) by abel, h1, h2]
  abel

end Lin

section Mat

variable {A : Type} [CommRing A] {X Y Z : GCx A} (E₁ : GModelEquivalence X Y)
  (E₂ : GModelEquivalence X Z) {B0 B1 B2 B3 : Type} [Fintype B0] [Fintype B1] [Fintype B2]
  [Fintype B3] [DecidableEq B0] [DecidableEq B1] [DecidableEq B2] [DecidableEq B3]

/-- The matrix form of `G F` between adjacent degrees. PROVED. -/
theorem mat_GF {a n b : ℤ} (ha : a + 1 = n) (hb : n + 1 = b) {Ba Bn Bb : Type} [Fintype Ba]
    [Fintype Bn] [Fintype Bb] [DecidableEq Ba] [DecidableEq Bn] [DecidableEq Bb]
    (ea : Y.X a ≃ₗ[A] (Ba → A)) (en : Y.X n ≃ₗ[A] (Bn → A)) (eb : Y.X b ≃ₗ[A] (Bb → A))
    (ezn : Z.X n ≃ₗ[A] (Bn → A)) :
    matIn ezn en (mG E₁ E₂ n) * matIn en ezn (mF E₁ E₂ n) =
      1 - (matIn ea en (Y.d a n ha) * matIn en ea (mHY E₁ E₂ n a ha) +
        matIn eb en (mHY E₁ E₂ b n hb) * matIn en eb (Y.d n b hb)) := by
  rw [matIn_comp, matIn_comp, matIn_comp, matIn_add, ← matIn_id en, matIn_sub]
  congr 1
  refine LinearMap.ext fun y => ?_
  have := models_homotopy_Y E₁ E₂ a n b ha hb y
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.add_apply]
  exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp this).symm)

/-- The matrix form of `F G` between adjacent degrees. PROVED. -/
theorem mat_FG {a n b : ℤ} (ha : a + 1 = n) (hb : n + 1 = b) {Ba Bn Bb : Type} [Fintype Ba]
    [Fintype Bn] [Fintype Bb] [DecidableEq Ba] [DecidableEq Bn] [DecidableEq Bb]
    (ea : Z.X a ≃ₗ[A] (Ba → A)) (en : Z.X n ≃ₗ[A] (Bn → A)) (eb : Z.X b ≃ₗ[A] (Bb → A))
    (eyn : Y.X n ≃ₗ[A] (Bn → A)) :
    matIn eyn en (mF E₁ E₂ n) * matIn en eyn (mG E₁ E₂ n) =
      1 - (matIn ea en (Z.d a n ha) * matIn en ea (mHZ E₁ E₂ n a ha) +
        matIn eb en (mHZ E₁ E₂ b n hb) * matIn en eb (Z.d n b hb)) := by
  rw [matIn_comp, matIn_comp, matIn_comp, matIn_add, ← matIn_id en, matIn_sub]
  congr 1
  refine LinearMap.ext fun z => ?_
  have := models_homotopy_Z E₁ E₂ a n b ha hb z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.add_apply]
  exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp this).symm)

/-- The matrix differentials of a four-term free complex. Definition. -/
abbrev fd0 {Y : GCx A} (bY : FourFree Y B0 B1 B2 B3) : Matrix B1 B0 A := matIn bY.e0 bY.e1 (Y.d 0 1 rfl)

/-- Definition. -/
abbrev fd1 {Y : GCx A} (bY : FourFree Y B0 B1 B2 B3) : Matrix B2 B1 A := matIn bY.e1 bY.e2 (Y.d 1 2 rfl)

/-- Definition. -/
abbrev fd2 {Y : GCx A} (bY : FourFree Y B0 B1 B2 B3) : Matrix B3 B2 A := matIn bY.e2 bY.e3 (Y.d 2 3 rfl)

/-- **Two model equivalences of one complex, as a matrix homotopy equivalence** between the
models' four-term matrix complexes. Definition. -/
def heqI_of_models (bY : FourFree Y B0 B1 B2 B3) (bZ : FourFree Z B0 B1 B2 B3) :
    HEqI (fd0 bY) (fd1 bY) (fd2 bY) (fd0 bZ) (fd1 bZ) (fd2 bZ) where
  f0 := matIn bY.e0 bZ.e0 (mF E₁ E₂ 0)
  f1 := matIn bY.e1 bZ.e1 (mF E₁ E₂ 1)
  f2 := matIn bY.e2 bZ.e2 (mF E₁ E₂ 2)
  f3 := matIn bY.e3 bZ.e3 (mF E₁ E₂ 3)
  g0 := matIn bZ.e0 bY.e0 (mG E₁ E₂ 0)
  g1 := matIn bZ.e1 bY.e1 (mG E₁ E₂ 1)
  g2 := matIn bZ.e2 bY.e2 (mG E₁ E₂ 2)
  g3 := matIn bZ.e3 bY.e3 (mG E₁ E₂ 3)
  h1 := -matIn bY.e1 bY.e0 (mHY E₁ E₂ 1 0 rfl)
  h2 := -matIn bY.e2 bY.e1 (mHY E₁ E₂ 2 1 rfl)
  h3 := -matIn bY.e3 bY.e2 (mHY E₁ E₂ 3 2 rfl)
  k1 := -matIn bZ.e1 bZ.e0 (mHZ E₁ E₂ 1 0 rfl)
  k2 := -matIn bZ.e2 bZ.e1 (mHZ E₁ E₂ 2 1 rfl)
  k3 := -matIn bZ.e3 bZ.e2 (mHZ E₁ E₂ 3 2 rfl)
  cf0 := by
    rw [matIn_comp, matIn_comp]
    exact congrArg _ (LinearMap.ext fun y => models_comm_F E₁ E₂ 0 1 rfl y)
  cf1 := by
    rw [matIn_comp, matIn_comp]
    exact congrArg _ (LinearMap.ext fun y => models_comm_F E₁ E₂ 1 2 rfl y)
  cf2 := by
    rw [matIn_comp, matIn_comp]
    exact congrArg _ (LinearMap.ext fun y => models_comm_F E₁ E₂ 2 3 rfl y)
  cg0 := by
    rw [matIn_comp, matIn_comp]
    exact congrArg _ (LinearMap.ext fun z => models_comm_G E₁ E₂ 0 1 rfl z)
  cg1 := by
    rw [matIn_comp, matIn_comp]
    exact congrArg _ (LinearMap.ext fun z => models_comm_G E₁ E₂ 1 2 rfl z)
  cg2 := by
    rw [matIn_comp, matIn_comp]
    exact congrArg _ (LinearMap.ext fun z => models_comm_G E₁ E₂ 2 3 rfl z)
  hgf0 := by
    rw [Matrix.neg_mul, ← sub_eq_add_neg, matIn_comp, matIn_comp, ← matIn_id bY.e0, matIn_sub]
    congr 1
    refine LinearMap.ext fun y => ?_
    have := models_homotopy_Y E₁ E₂ (-1) 0 1 (by norm_num) rfl y
    rw [bY.lo (mHY E₁ E₂ 0 (-1) (by norm_num) y), map_zero, zero_add] at this
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp this).symm)
  hgf1 := by
    rw [mat_GF E₁ E₂ (a := 0) (n := 1) (b := 2) rfl rfl bY.e0 bY.e1 bY.e2 bZ.e1]
    simp only [Matrix.neg_mul, Matrix.mul_neg]
    abel
  hgf2 := by
    rw [mat_GF E₁ E₂ (a := 1) (n := 2) (b := 3) rfl rfl bY.e1 bY.e2 bY.e3 bZ.e2]
    simp only [Matrix.neg_mul, Matrix.mul_neg]
    abel
  hgf3 := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, matIn_comp, matIn_comp, ← matIn_id bY.e3, matIn_sub]
    congr 1
    refine LinearMap.ext fun y => ?_
    have := models_homotopy_Y E₁ E₂ 2 3 4 rfl rfl y
    rw [bY.hi (Y.d 3 4 rfl y), map_zero, add_zero] at this
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp this).symm)
  hfg0 := by
    rw [Matrix.neg_mul, ← sub_eq_add_neg, matIn_comp, matIn_comp, ← matIn_id bZ.e0, matIn_sub]
    congr 1
    refine LinearMap.ext fun z => ?_
    have := models_homotopy_Z E₁ E₂ (-1) 0 1 (by norm_num) rfl z
    rw [bZ.lo (mHZ E₁ E₂ 0 (-1) (by norm_num) z), map_zero, zero_add] at this
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp this).symm)
  hfg1 := by
    rw [mat_FG E₁ E₂ (a := 0) (n := 1) (b := 2) rfl rfl bZ.e0 bZ.e1 bZ.e2 bY.e1]
    simp only [Matrix.neg_mul, Matrix.mul_neg]
    abel
  hfg2 := by
    rw [mat_FG E₁ E₂ (a := 1) (n := 2) (b := 3) rfl rfl bZ.e1 bZ.e2 bZ.e3 bY.e2]
    simp only [Matrix.neg_mul, Matrix.mul_neg]
    abel
  hfg3 := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, matIn_comp, matIn_comp, ← matIn_id bZ.e3, matIn_sub]
    congr 1
    refine LinearMap.ext fun z => ?_
    have := models_homotopy_Z E₁ E₂ 2 3 4 rfl rfl z
    rw [bZ.hi (Z.d 3 4 rfl z), map_zero, add_zero] at this
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp this).symm)

end Mat

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
