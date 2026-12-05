import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeHEquiv
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.KummerModel

/-!
# Central fibre lane, D: `ConeHEquiv` from a Mathlib homotopy equivalence (interface for `clrIn`)

`clrIn` (d1) produces `HomotopyEquiv (mappingCone (GHom.toCC f)) D.toCC` for a chain map
`f : GHom Bx.toGCx By.toGCx` between block complexes (`ClearingComplex.BlockComplex`) and a disk `D`
(`Q` in degrees `1, 2`). **`ConeHEquiv.ofHomotopyEquiv`** reads off the matrix package
`ConeHEquiv R Q Bx.d0 Bx.d1 Bx.d2 By.d0 By.d1 By.d2` that the limit and budget machinery consume.

Coordinates: Mathlib's `mappingCone φ` has `X n ≅ F.X (n+1) ⊞ G.X n` through `inl/inr/fst/snd`
(`Ψ n`), and its differential is `(a, b) ↦ (-d_F a, φ a + d_G b)`, the sign convention of `coneM`.
The disk is any `GCx` `D` with `D.X 1 ≃ Q → R`, `D.X 2 ≃ Q → R`, `D.X 0`, `D.X 3` zero and
`d¹ = qd` in these coordinates.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open CategoryTheory CategoryTheory.Limits CochainComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)

section Coord

variable {R : Type} [CommRing R] {Bx By : BlockComplex R} (f : GHom Bx.toGCx By.toGCx)

/-- The chain map of `f`. -/
abbrev fCC : Bx.toGCx.toCC ⟶ By.toGCx.toCC := GHom.toCC f

/-- The mapping cone. -/
abbrev mcone : CochainComplex (ModuleCat R) ℤ := mappingCone (fCC f)

/-- The components of `f` on function spaces. -/
def fk (k : ℤ) : (Bx.idx k → R) →ₗ[R] (By.idx k → R) := f.f k k rfl

/-- The `X`-component of the cone in degree `n` (in `X (n+1)`). -/
def πX (n : ℤ) : (mcone f).X n →ₗ[R] (Bx.idx (n + 1) → R) :=
  ((mappingCone.fst (fCC f)).1.v n (n + 1) rfl).hom

/-- The `Y`-component of the cone in degree `n`. -/
def πY (n : ℤ) : (mcone f).X n →ₗ[R] (By.idx n → R) :=
  ((mappingCone.snd (fCC f)).v n n (add_zero n)).hom

/-- The `X`-inclusion. -/
def ιX (n : ℤ) : (Bx.idx (n + 1) → R) →ₗ[R] (mcone f).X n :=
  ((mappingCone.inl (fCC f)).v (n + 1) n (by omega)).hom

/-- The `Y`-inclusion. -/
def ιY (n : ℤ) : (By.idx n → R) →ₗ[R] (mcone f).X n :=
  ((mappingCone.inr (fCC f)).f n).hom

theorem πX_ιX (n : ℤ) (a : Bx.idx (n + 1) → R) : πX f n (ιX f n a) = a := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g a)
    (mappingCone.inl_v_fst_v (fCC f) (n + 1) n rfl)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id] at h
  exact h

theorem πY_ιY (n : ℤ) (b : By.idx n → R) : πY f n (ιY f n b) = b := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g b) (mappingCone.inr_f_snd_v (fCC f) n)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id] at h
  exact h

theorem πY_ιX (n : ℤ) (a : Bx.idx (n + 1) → R) : πY f n (ιX f n a) = 0 := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g a)
    (mappingCone.inl_v_snd_v (fCC f) (n + 1) n (by omega))
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
  exact h

theorem πX_ιY (n : ℤ) (b : By.idx n → R) : πX f n (ιY f n b) = 0 := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g b) (mappingCone.inr_f_fst_v (fCC f) n (n + 1) rfl)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
  exact h

theorem ι_π (n : ℤ) (c : (mcone f).X n) : ιX f n (πX f n c) + ιY f n (πY f n c) = c := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g c) (mappingCone.id_X (fCC f) n (n + 1) rfl)
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, ModuleCat.hom_id] at h
  exact h

/-- **Sum coordinates on the cone.** -/
def Ψ (n : ℤ) : (mcone f).X n ≃ₗ[R] (Bx.idx (n + 1) ⊕ By.idx n → R) where
  toFun c := Sum.elim (πX f n c) (πY f n c)
  invFun v := ιX f n (fun i => v (Sum.inl i)) + ιY f n (fun i => v (Sum.inr i))
  map_add' c c' := by
    funext x
    cases x <;> simp [map_add]
  map_smul' r c := by
    funext x
    cases x <;> simp [map_smul]
  left_inv c := by
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact ι_π f n c
  right_inv v := by
    funext x
    cases x with
    | inl i => simp [map_add, πX_ιX, πX_ιY]
    | inr i => simp [map_add, πY_ιX, πY_ιY]

/-- The `X`-part of the cone differential. -/
theorem πX_d (n : ℤ) (c : (mcone f).X n) :
    πX f (n + 1) (((mcone f).d n (n + 1)).hom c) = -(Bx.ddL (n + 1) (πX f n c)) := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g c)
    (mappingCone.d_fst_v (fCC f) n (n + 1) (n + 1 + 1) rfl rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply] at h
  exact h.trans (congrArg Neg.neg (GCx.toCC_d_hom Bx.toGCx (n + 1) (n + 1 + 1) rfl _))

/-- The `Y`-part of the cone differential. -/
theorem πY_d (n : ℤ) (c : (mcone f).X n) :
    πY f (n + 1) (((mcone f).d n (n + 1)).hom c) =
      fk f (n + 1) (πX f n c) + By.ddL n (πY f n c) := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g c) (mappingCone.d_snd_v (fCC f) n (n + 1) rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply] at h
  exact h.trans (congrArg₂ (· + ·) rfl (GCx.toCC_d_hom By.toGCx n (n + 1) rfl _))

theorem fk_comm (k : ℤ) (x : Bx.idx k → R) :
    fk f (k + 1) (Bx.ddL k x) = By.ddL k (fk f k x) :=
  f.comm k (k + 1) k (k + 1) rfl rfl rfl rfl x

end Coord

section Htpy

variable {R : Type} [CommRing R]

theorem hom_comm_apply {C D : CochainComplex (ModuleCat R) ℤ} (φ : C ⟶ D) (i j : ℤ) (x : C.X i) :
    (φ.f j).hom ((C.d i j).hom x) = (D.d i j).hom ((φ.f i).hom x) := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g x) (φ.comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

/-- A homotopy `φ ≃ 1`, elementwise, at `l → n → m`. -/
theorem htpy_apply {C : CochainComplex (ModuleCat R) ℤ} {φ : C ⟶ C} (H : Homotopy φ (𝟙 C))
    (l n m : ℤ) (hl : l + 1 = n) (hm : n + 1 = m) (c : C.X n) :
    (φ.f n).hom c = (H.hom m n).hom ((C.d n m).hom c) + (C.d l n).hom ((H.hom n l).hom c) + c := by
  have e := H.comm n
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n m from hm),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel l n from hl)] at e
  have h := congrArg (fun g => ModuleCat.Hom.hom g c) e
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at h
  exact h

end Htpy

section Main

open Matrix

variable {R : Type} [CommRing R] {Bx By : BlockComplex R} (f : GHom Bx.toGCx By.toGCx)

/-- Index types of a block complex. -/
abbrev I0 (B : BlockComplex R) : Type := Fin B.m0
abbrev I1 (B : BlockComplex R) : Type := Fin B.m0 ⊕ Unit ⊕ Fin B.m1
abbrev I2 (B : BlockComplex R) : Type := Fin B.m1 ⊕ Unit ⊕ Fin B.m2
abbrev I3 (B : BlockComplex R) : Type := Fin B.m2

/-- Concrete coordinates. -/
def fk0 : (I0 Bx → R) →ₗ[R] (I0 By → R) := fk f 0
def fk1 : (I1 Bx → R) →ₗ[R] (I1 By → R) := fk f 1
def fk2 : (I2 Bx → R) →ₗ[R] (I2 By → R) := fk f 2
def fk3 : (I3 Bx → R) →ₗ[R] (I3 By → R) := fk f 3
def Ψ0 : (mcone f).X 0 ≃ₗ[R] (I1 Bx ⊕ I0 By → R) := Ψ f 0
def Ψ1 : (mcone f).X 1 ≃ₗ[R] (I2 Bx ⊕ I1 By → R) := Ψ f 1
def Ψ2 : (mcone f).X 2 ≃ₗ[R] (I3 Bx ⊕ I2 By → R) := Ψ f 2
def pXm : (mcone f).X (-1) →ₗ[R] (I0 Bx → R) := πX f (-1)
def iXm : (I0 Bx → R) →ₗ[R] (mcone f).X (-1) :=
  ((mappingCone.inl (fCC f)).v 0 (-1) (by omega)).hom
def pY3 : (mcone f).X 3 →ₗ[R] (I3 By → R) := πY f 3
def iY3 : (I3 By → R) →ₗ[R] (mcone f).X 3 := ιY f 3

/-- The matrices of `f`. -/
def fM0 : Matrix (I0 By) (I0 Bx) R := LinearMap.toMatrix' (fk0 f)
def fM1 : Matrix (I1 By) (I1 Bx) R := LinearMap.toMatrix' (fk1 f)
def fM2 : Matrix (I2 By) (I2 Bx) R := LinearMap.toMatrix' (fk2 f)
def fM3 : Matrix (I3 By) (I3 Bx) R := LinearMap.toMatrix' (fk3 f)

theorem mat_ext {m n : Type} [Fintype n] [DecidableEq n] {A B : Matrix m n R}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact h v)

theorem cf_hf0 : By.d0 * fM0 f = fM1 f * Bx.d0 :=
  mat_ext fun v => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fM0, fM1, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact (fk_comm f 0 v).symm

theorem cf_hf1 : By.d1 * fM1 f = fM2 f * Bx.d1 :=
  mat_ext fun v => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fM1, fM2, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact (fk_comm f 1 v).symm

theorem cf_hf2 : By.d2 * fM2 f = fM3 f * Bx.d2 :=
  mat_ext fun v => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fM2, fM3, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact (fk_comm f 2 v).symm

theorem iXm_pXm (c : (mcone f).X (-1)) : iXm f (pXm f c) = c := by
  have hz : πY f (-1) c = 0 := funext fun x => (show Empty from x).elim
  have h := ι_π f (-1) c
  rw [hz, map_zero, add_zero] at h
  exact h

theorem iY3_pY3 (c : (mcone f).X 3) : iY3 f (pY3 f c) = c := by
  have hz : πX f 3 c = 0 := funext fun x => (show Empty from x).elim
  have h := ι_π f 3 c
  rw [hz, map_zero, zero_add] at h
  exact h

theorem pY3_iY3 (v : I3 By → R) : pY3 f (iY3 f v) = v := πY_ιY f 3 v

theorem mcone_X4_eq_zero (c : (mcone f).X 4) : c = 0 := by
  have hx : πX f 4 c = 0 := funext fun x => (show Empty from x).elim
  have hy : πY f 4 c = 0 := funext fun x => (show Empty from x).elim
  have h := ι_π f 4 c
  rw [hx, hy, map_zero, map_zero, add_zero] at h
  exact h.symm

/-! Cone differentials in coordinates. -/

theorem coneM1_mulVec (c : (mcone f).X (-1)) :
    coneM1 Bx.d0 (fM0 f) *ᵥ pXm f c = Ψ0 f (((mcone f).d (-1) 0).hom c) := by
  have h1 := πX_d f (-1) c
  have h2 := πY_d f (-1) c
  have hz : By.ddL (-1) (πY f (-1) c) = 0 := by
    rw [show By.ddL (-1) = 0 from rfl]
    rfl
  rw [hz, add_zero] at h2
  funext x
  rcases x with i | j
  · rw [coneM1, Matrix.fromRows_mulVec, Sum.elim_inl, Matrix.neg_mulVec, Pi.neg_apply]
    exact (congrFun h1 i).symm
  · rw [coneM1, Matrix.fromRows_mulVec, Sum.elim_inr, fM0, LinearMap.toMatrix'_mulVec]
    exact (congrFun h2 j).symm

theorem coneM0_mulVec (c : (mcone f).X 0) :
    coneM Bx.d1 By.d0 (fM1 f) *ᵥ Ψ0 f c = Ψ1 f (((mcone f).d 0 1).hom c) := by
  have h1 := πX_d f 0 c
  have h2 := πY_d f 0 c
  funext x
  rcases x with i | j
  · rw [coneM, Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.zero_mulVec, add_zero,
      Matrix.neg_mulVec, Pi.neg_apply]
    exact (congrFun h1 i).symm
  · rw [coneM, Matrix.fromBlocks_mulVec, Sum.elim_inr, fM1, LinearMap.toMatrix'_mulVec]
    exact (congrFun h2 j).symm

theorem coneM1'_mulVec (c : (mcone f).X 1) :
    coneM Bx.d2 By.d1 (fM2 f) *ᵥ Ψ1 f c = Ψ2 f (((mcone f).d 1 2).hom c) := by
  have h1 := πX_d f 1 c
  have h2 := πY_d f 1 c
  funext x
  rcases x with i | j
  · rw [coneM, Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.zero_mulVec, add_zero,
      Matrix.neg_mulVec, Pi.neg_apply]
    exact (congrFun h1 i).symm
  · rw [coneM, Matrix.fromBlocks_mulVec, Sum.elim_inr, fM2, LinearMap.toMatrix'_mulVec]
    exact (congrFun h2 j).symm

theorem coneMT_mulVec' (c : (mcone f).X 2) :
    coneMT By.d2 (fM3 f) *ᵥ Ψ2 f c = pY3 f (((mcone f).d 2 3).hom c) := by
  have h2 := πY_d f 2 c
  funext j
  rw [coneMT, Matrix.fromCols_mulVec, fM3, LinearMap.toMatrix'_mulVec]
  exact (congrFun h2 j).symm

/-! ### The matrix package of a homotopy equivalence `cone f ≃ D` -/

variable {Q : Type} [Fintype Q] [DecidableEq Q] (qd : Matrix Q Q R)
  {Dc : CochainComplex (ModuleCat R) ℤ}
  (eD1 : Dc.X 1 ≃ₗ[R] (Q → R)) (eD2 : Dc.X 2 ≃ₗ[R] (Q → R))
  (e : HomotopyEquiv (mcone f) Dc)

/-- The projection matrices `p₁, p₂`. -/
def pM1 : Matrix Q (I2 Bx ⊕ I1 By) R :=
  LinearMap.toMatrix' (eD1.toLinearMap ∘ₗ (e.hom.f 1).hom ∘ₗ (Ψ1 f).symm.toLinearMap)
def pM2 : Matrix Q (I3 Bx ⊕ I2 By) R :=
  LinearMap.toMatrix' (eD2.toLinearMap ∘ₗ (e.hom.f 2).hom ∘ₗ (Ψ2 f).symm.toLinearMap)
/-- The inclusion matrices `i₁, i₂`. -/
def iM1 : Matrix (I2 Bx ⊕ I1 By) Q R :=
  LinearMap.toMatrix' ((Ψ1 f).toLinearMap ∘ₗ (e.inv.f 1).hom ∘ₗ eD1.symm.toLinearMap)
def iM2 : Matrix (I3 Bx ⊕ I2 By) Q R :=
  LinearMap.toMatrix' ((Ψ2 f).toLinearMap ∘ₗ (e.inv.f 2).hom ∘ₗ eD2.symm.toLinearMap)
/-- The cone homotopy matrices. -/
def hM0 : Matrix (I0 Bx) (I1 Bx ⊕ I0 By) R :=
  LinearMap.toMatrix' (pXm f ∘ₗ (e.homotopyHomInvId.hom 0 (-1)).hom ∘ₗ (Ψ0 f).symm.toLinearMap)
def hM1 : Matrix (I1 Bx ⊕ I0 By) (I2 Bx ⊕ I1 By) R :=
  LinearMap.toMatrix' ((Ψ0 f).toLinearMap ∘ₗ (e.homotopyHomInvId.hom 1 0).hom ∘ₗ
    (Ψ1 f).symm.toLinearMap)
def hM2 : Matrix (I2 Bx ⊕ I1 By) (I3 Bx ⊕ I2 By) R :=
  LinearMap.toMatrix' ((Ψ1 f).toLinearMap ∘ₗ (e.homotopyHomInvId.hom 2 1).hom ∘ₗ
    (Ψ2 f).symm.toLinearMap)
def hM3 : Matrix (I3 Bx ⊕ I2 By) (I3 By) R :=
  LinearMap.toMatrix' ((Ψ2 f).toLinearMap ∘ₗ (e.homotopyHomInvId.hom 3 2).hom ∘ₗ iY3 f)
/-- The disk homotopy matrix. -/
def kM : Matrix Q Q R :=
  LinearMap.toMatrix' (eD1.toLinearMap ∘ₗ (e.homotopyInvHomId.hom 2 1).hom ∘ₗ eD2.symm.toLinearMap)

theorem cone_htpy (l n m : ℤ) (hl : l + 1 = n) (hm : n + 1 = m) (c : (mcone f).X n) :
    (e.inv.f n).hom ((e.hom.f n).hom c) =
      (e.homotopyHomInvId.hom m n).hom (((mcone f).d n m).hom c) +
      (((mcone f).d l n).hom ((e.homotopyHomInvId.hom n l).hom c)) + c := by
  have h := htpy_apply e.homotopyHomInvId l n m hl hm c
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

theorem disk_htpy (l n m : ℤ) (hl : l + 1 = n) (hm : n + 1 = m) (x : Dc.X n) :
    (e.hom.f n).hom ((e.inv.f n).hom x) =
      (e.homotopyInvHomId.hom m n).hom ((Dc.d n m).hom x) +
      ((Dc.d l n).hom ((e.homotopyInvHomId.hom n l).hom x)) + x := by
  have h := htpy_apply e.homotopyInvHomId l n m hl hm x
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

variable {qd eD1 eD2}
variable (hD0 : Subsingleton (Dc.X 0)) (hD3 : Subsingleton (Dc.X 3))
  (hqd : ∀ x, eD2 ((Dc.d 1 2).hom x) = qd *ᵥ eD1 x)

omit [DecidableEq Q] in
include hqd in
theorem qd_symm (v : Q → R) : eD2.symm (qd *ᵥ v) = (Dc.d 1 2).hom (eD1.symm v) := by
  rw [LinearEquiv.symm_apply_eq, hqd, LinearEquiv.apply_symm_apply]

include hqd in
theorem cf_hi1 : coneM Bx.d2 By.d1 (fM2 f) * iM1 f eD1 e = iM2 f eD2 e * qd :=
  mat_ext fun v => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, iM1, iM2, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [coneM1'_mulVec, ← hom_comm_apply e.inv 1 2, qd_symm hqd]

include hD3 in
theorem cf_hi2 : coneMT By.d2 (fM3 f) * iM2 f eD2 e = 0 :=
  mat_ext fun v => by
    rw [← Matrix.mulVec_mulVec, iM2, LinearMap.toMatrix'_mulVec, Matrix.zero_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [coneMT_mulVec', ← hom_comm_apply e.inv 2 3,
      show (Dc.d 2 3).hom (eD2.symm v) = 0 from @Subsingleton.elim _ hD3 _ _, map_zero, map_zero]

omit [DecidableEq Q] in
include hqd in
theorem cf_hp1 : qd * pM1 f eD1 e = pM2 f eD2 e * coneM Bx.d2 By.d1 (fM2 f) :=
  mat_ext fun v => by
    obtain ⟨c, rfl⟩ := (Ψ1 f).surjective v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, coneM1'_mulVec, pM1, pM2,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hom_comm_apply e.hom 1 2 c, hqd]

omit [Fintype Q] [DecidableEq Q] in
include hD0 in
theorem cf_hp0 : pM1 f eD1 e * coneM Bx.d1 By.d0 (fM1 f) = 0 :=
  mat_ext fun v => by
    obtain ⟨c, rfl⟩ := (Ψ0 f).surjective v
    rw [← Matrix.mulVec_mulVec, coneM0_mulVec, pM1, LinearMap.toMatrix'_mulVec, Matrix.zero_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hom_comm_apply e.hom 0 1 c,
      show (e.hom.f 0).hom c = 0 from @Subsingleton.elim _ hD0 _ _, map_zero, map_zero]

include hD0 hqd in
theorem cf_hk1 : pM1 f eD1 e * iM1 f eD1 e - 1 = kM f eD1 eD2 e * qd :=
  mat_ext fun v => by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, pM1,
      iM1, kM, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [disk_htpy f e 0 1 2 rfl rfl (eD1.symm v), qd_symm hqd]
    have h0 : (e.homotopyInvHomId.hom 1 0).hom (eD1.symm v) = 0 := @Subsingleton.elim _ hD0 _ _
    rw [h0, map_zero, add_zero, map_add, LinearEquiv.apply_symm_apply, add_sub_cancel_right]

include hD3 hqd in
theorem cf_hk2 : pM2 f eD2 e * iM2 f eD2 e - 1 = qd * kM f eD1 eD2 e :=
  mat_ext fun v => by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, pM2,
      iM2, kM, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [disk_htpy f e 1 2 3 rfl rfl (eD2.symm v)]
    have h3 : (Dc.d 2 3).hom (eD2.symm v) = 0 := @Subsingleton.elim _ hD3 _ _
    rw [h3, map_zero, zero_add, map_add, LinearEquiv.apply_symm_apply, add_sub_cancel_right, hqd]

include hD0 in
theorem cf_hh0 : coneM1 Bx.d0 (fM0 f) * hM0 f e + hM1 f e * coneM Bx.d1 By.d0 (fM1 f) = -1 :=
  mat_ext fun v => by
    obtain ⟨c, rfl⟩ := (Ψ0 f).surjective v
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, coneM0_mulVec, hM0, hM1,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [coneM1_mulVec, ← map_add, ← map_neg]
    congr 1
    have h := cone_htpy f e (-1) 0 1 rfl rfl c
    rw [show (e.hom.f 0).hom c = 0 from @Subsingleton.elim _ hD0 _ _, map_zero] at h
    rw [eq_neg_iff_add_eq_zero, h]
    abel

include hD3 in
theorem cf_hh3 : coneMT By.d2 (fM3 f) * hM3 f e = -1 :=
  mat_ext fun v => by
    rw [← Matrix.mulVec_mulVec, hM3, LinearMap.toMatrix'_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [coneMT_mulVec']
    have h := cone_htpy f e 2 3 4 rfl rfl (iY3 f v)
    rw [show (e.hom.f 3).hom (iY3 f v) = 0 from @Subsingleton.elim _ hD3 _ _, map_zero,
      mcone_X4_eq_zero f (((mcone f).d 3 4).hom (iY3 f v)), map_zero, zero_add] at h
    have h' : ((mcone f).d 2 3).hom ((e.homotopyHomInvId.hom 3 2).hom (iY3 f v)) = -(iY3 f v) := by
      rw [eq_neg_iff_add_eq_zero]
      exact h.symm
    rw [h', map_neg, pY3_iY3]

theorem cf_hh1 : iM1 f eD1 e * pM1 f eD1 e - 1 =
    coneM Bx.d1 By.d0 (fM1 f) * hM1 f e + hM2 f e * coneM Bx.d2 By.d1 (fM2 f) :=
  mat_ext fun v => by
    obtain ⟨c, rfl⟩ := (Ψ1 f).surjective v
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, coneM1'_mulVec, Matrix.one_mulVec, iM1, pM1, hM1, hM2,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [coneM0_mulVec, ← map_sub, ← map_add]
    congr 1
    rw [cone_htpy f e 0 1 2 rfl rfl c, add_sub_cancel_right, add_comm]

theorem cf_hh2 : iM2 f eD2 e * pM2 f eD2 e - 1 =
    coneM Bx.d2 By.d1 (fM2 f) * hM2 f e + hM3 f e * coneMT By.d2 (fM3 f) :=
  mat_ext fun v => by
    obtain ⟨c, rfl⟩ := (Ψ2 f).surjective v
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, coneMT_mulVec', Matrix.one_mulVec, iM2, pM2, hM2, hM3,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [coneM1'_mulVec, iY3_pY3, ← map_sub, ← map_add]
    congr 1
    rw [cone_htpy f e 1 2 3 rfl rfl c, add_sub_cancel_right, add_comm]

include hD0 hD3 hqd in
/-- **`ConeHEquiv` from a Mathlib homotopy equivalence** between the mapping cone of a chain map of
block complexes and a disk (`Dc`, e.g. `D.toCC` for a `GCx` disk). -/
def ConeHEquiv.ofHomotopyEquiv :
    ConeHEquiv R Q Bx.d0 Bx.d1 Bx.d2 By.d0 By.d1 By.d2 where
  f0 := fM0 f
  f1 := fM1 f
  f2 := fM2 f
  f3 := fM3 f
  hf0 := cf_hf0 f
  hf1 := cf_hf1 f
  hf2 := cf_hf2 f
  qd := qd
  i1 := iM1 f eD1 e
  i2 := iM2 f eD2 e
  p1 := pM1 f eD1 e
  p2 := pM2 f eD2 e
  h0 := hM0 f e
  h1 := hM1 f e
  h2 := hM2 f e
  h3 := hM3 f e
  k := kM f eD1 eD2 e
  hi1 := cf_hi1 f e hqd
  hi2 := cf_hi2 f e hD3
  hp1 := cf_hp1 f e hqd
  hp0 := cf_hp0 f e hD0
  hk1 := cf_hk1 f e hD0 hqd
  hk2 := cf_hk2 f e hD3 hqd
  hh0 := cf_hh0 f e hD0
  hh1 := cf_hh1 f e
  hh2 := cf_hh2 f e
  hh3 := cf_hh3 f e hD3

theorem ConeHEquiv.ofHomotopyEquiv_qd :
    (ConeHEquiv.ofHomotopyEquiv f e hD0 hD3 hqd).qd = qd := rfl

theorem ConeHEquiv.ofHomotopyEquiv_f1 :
    (ConeHEquiv.ofHomotopyEquiv f e hD0 hD3 hqd).f1 = fM1 f := rfl

end Main

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
