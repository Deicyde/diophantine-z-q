import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeData

/-!
# Central fibre lane, D: the `ℤ_[2]` cone package gives the (5.7) sequence

For `D : ConeRetract ℤ_[2] Q xd0 xd1 xd2 yd0 yd1 yd2` with injective disk differential:

* the cone has no `H⁰`, no `H¹`, no `H³` (`cone_H0`, `cone_H1`, `cone_H3`);
* its `H²` is the disk cokernel `J` (`coneH2Equiv`);
* hence (`cone_budget_shape`): `H¹(X) ≃ H¹(Y)` and the exact sequence
  `0 → H²(X) → H²(Y) → J' → H³(X) → H³(Y) → 0` with `J' ≃ coker qd`.

Matrices act through `Matrix.mulVec`; the cone on sum-indexed coordinates is matched with the
product-form cone of `ConeLES` by `LinearEquiv.sumArrowLequivProdArrow` (`eS_coneM` etc.).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Matrix Module Submodule

section Glue

variable {A A' B B' : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Sum coordinates to product coordinates. -/
abbrev eS (A B : Type) : (A ⊕ B → ℤ_[2]) ≃ₗ[ℤ_[2]] (A → ℤ_[2]) × (B → ℤ_[2]) :=
  LinearEquiv.sumArrowLequivProdArrow A B ℤ_[2] ℤ_[2]

theorem eS_coneM (xd : Matrix A' A ℤ_[2]) (yd : Matrix B' B ℤ_[2]) (f : Matrix B' A ℤ_[2])
    (v : A ⊕ B → ℤ_[2]) :
    eS A' B' (coneM xd yd f *ᵥ v) = cmid (lin xd) (lin yd) (lin f) (eS A B v) := by
  ext i <;> simp [coneM, cmid, lin, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
    LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]

theorem eS_coneM1 {X0 X1 Y0 : Type} [Fintype X0] [DecidableEq X0] (xd0 : Matrix X1 X0 ℤ_[2])
    (f0 : Matrix Y0 X0 ℤ_[2]) (v : X0 → ℤ_[2]) :
    eS X1 Y0 (coneM1 xd0 f0 *ᵥ v) = cm1 (lin xd0) (lin f0) v := by
  ext i <;> simp [coneM1, cm1, lin, Matrix.fromRows_mulVec, Matrix.neg_mulVec,
    LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]

theorem coneMT_mulVec {X3 Y2 Y3 : Type} [Fintype X3] [Fintype Y2] [DecidableEq X3]
    [DecidableEq Y2] (yd2 : Matrix Y3 Y2 ℤ_[2]) (f3 : Matrix Y3 X3 ℤ_[2]) (v : X3 ⊕ Y2 → ℤ_[2]) :
    coneMT yd2 f3 *ᵥ v = ctop (lin yd2) (lin f3) (eS X3 Y2 v) := by
  ext i
  simp [coneMT, ctop, lin, Matrix.fromCols_mulVec, LinearEquiv.sumArrowLequivProdArrow,
    Equiv.sumArrowEquivProdArrow]

end Glue

section Cone

variable {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 ℤ_[2]} {xd1 : Matrix X2 X1 ℤ_[2]} {xd2 : Matrix X3 X2 ℤ_[2]}
  {yd0 : Matrix Y1 Y0 ℤ_[2]} {yd1 : Matrix Y2 Y1 ℤ_[2]} {yd2 : Matrix Y3 Y2 ℤ_[2]}
  (D : ConeRetract ℤ_[2] Q xd0 xd1 xd2 yd0 yd1 yd2)

theorem mulVec_of_mul {m n o : Type*} [Fintype n] [Fintype o] {A : Matrix m n ℤ_[2]}
    {B : Matrix n o ℤ_[2]} {C : Matrix m o ℤ_[2]} (h : A * B = C) (v : o → ℤ_[2]) :
    A *ᵥ (B *ᵥ v) = C *ᵥ v := by
  rw [Matrix.mulVec_mulVec, h]

/-- **The cone has no `H⁰`.** -/
theorem cone_H0 : Subsingleton (HK (cm1 (lin xd0) (lin D.f0))
    (cmid (lin xd1) (lin yd0) (lin D.f1))) := by
  refine ⟨fun u w => ?_⟩
  have hz : ∀ z : HK (cm1 (lin xd0) (lin D.f0)) (cmid (lin xd1) (lin yd0) (lin D.f1)), z = 0 := by
    intro z
    obtain ⟨x, hx, rfl⟩ := hk_induction z
    rw [hk_mk_eq_zero]
    set v := (eS X1 Y0).symm x
    have hc : coneM xd1 yd0 D.f1 *ᵥ v = 0 := by
      apply (eS X2 Y1).injective
      rw [eS_coneM, LinearEquiv.apply_symm_apply, map_zero]
      exact LinearMap.mem_ker.mp hx
    have e := congrArg (· *ᵥ v) D.hh0
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero, add_zero,
      Matrix.neg_mulVec, Matrix.one_mulVec] at e
    refine ⟨-(D.h0 *ᵥ v), ?_⟩
    rw [map_neg, ← eS_coneM1, e, map_neg, neg_neg, LinearEquiv.apply_symm_apply]
  rw [hz u, hz w]

/-- **The cone has no `H¹`** when the disk differential is injective. -/
theorem cone_H1 (hq : LinearMap.ker (lin D.qd) = ⊥) :
    Subsingleton (HK (cmid (lin xd1) (lin yd0) (lin D.f1)) (cmid (lin xd2) (lin yd1) (lin D.f2))) := by
  refine ⟨fun u w => ?_⟩
  have hz : ∀ z : HK (cmid (lin xd1) (lin yd0) (lin D.f1)) (cmid (lin xd2) (lin yd1) (lin D.f2)),
      z = 0 := by
    intro z
    obtain ⟨x, hx, rfl⟩ := hk_induction z
    rw [hk_mk_eq_zero]
    set v := (eS X2 Y1).symm x
    have hc : coneM xd2 yd1 D.f2 *ᵥ v = 0 := by
      apply (eS X3 Y2).injective
      rw [eS_coneM, LinearEquiv.apply_symm_apply, map_zero]
      exact LinearMap.mem_ker.mp hx
    have hp : D.p1 *ᵥ v = 0 := by
      have h1 : D.qd *ᵥ (D.p1 *ᵥ v) = 0 := by
        rw [mulVec_of_mul D.hp1, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
      have : D.p1 *ᵥ v ∈ LinearMap.ker (lin D.qd) := LinearMap.mem_ker.mpr h1
      rw [hq] at this
      exact this
    have e := congrArg (· *ᵥ v) D.hh1
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hp, hc,
      Matrix.mulVec_zero, add_zero, zero_sub, Matrix.one_mulVec] at e
    refine ⟨eS X1 Y0 (-(D.h1 *ᵥ v)), ?_⟩
    rw [← eS_coneM, Matrix.mulVec_neg, ← e, neg_neg, LinearEquiv.apply_symm_apply]
  rw [hz u, hz w]

/-- **The cone has no `H³`.** -/
theorem cone_H3 {ZY : Type*} [AddCommGroup ZY] [Module ℤ_[2] ZY] :
    Subsingleton (HK (ctop (lin yd2) (lin D.f3)) (0 : (Y3 → ℤ_[2]) →ₗ[ℤ_[2]] ZY)) := by
  refine ⟨fun u w => ?_⟩
  have hz : ∀ z : HK (ctop (lin yd2) (lin D.f3)) (0 : (Y3 → ℤ_[2]) →ₗ[ℤ_[2]] ZY), z = 0 := by
    intro z
    obtain ⟨y, hy, rfl⟩ := hk_induction z
    rw [hk_mk_eq_zero]
    have e := congrArg (· *ᵥ y) D.hh3
    simp only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] at e
    refine ⟨eS X3 Y2 (-(D.h3 *ᵥ y)), ?_⟩
    rw [← coneMT_mulVec, Matrix.mulVec_neg, e, neg_neg]
  rw [hz u, hz w]

theorem lin_comp_eq {m n o p : Type} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]
    [Fintype p] [DecidableEq p] {A : Matrix m n ℤ_[2]} {B : Matrix n o ℤ_[2]}
    {C : Matrix m p ℤ_[2]} {E : Matrix p o ℤ_[2]} (h : A * B = C * E) :
    lin A ∘ₗ lin B = lin C ∘ₗ lin E := by
  rw [lin, lin, lin, lin, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, h]

/-- Disks into the cone in degree `2`, landing in the cycles. -/
def coneI2 : (Q → ℤ_[2]) →ₗ[ℤ_[2]] LinearMap.ker (ctop (lin yd2) (lin D.f3)) :=
  ((eS X3 Y2).toLinearMap ∘ₗ lin D.i2).codRestrict _ (fun q => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, lin, Matrix.toLin'_apply,
      ← coneMT_mulVec, mulVec_of_mul D.hi2, Matrix.zero_mulVec])

/-- `coker qd → H²(cone)`. -/
def coneH2Fwd : ((Q → ℤ_[2]) ⧸ LinearMap.range (lin D.qd)) →ₗ[ℤ_[2]]
    HK (cmid (lin xd2) (lin yd1) (lin D.f2)) (ctop (lin yd2) (lin D.f3)) :=
  Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ coneI2 D) (by
    rintro _ ⟨q, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨eS X2 Y1 (D.i1 *ᵥ q), ?_⟩
    show _ = eS X3 Y2 (D.i2 *ᵥ (lin D.qd q))
    rw [← eS_coneM, mulVec_of_mul D.hi1, lin, Matrix.toLin'_apply, Matrix.mulVec_mulVec])

/-- `H²(cone) → coker qd`. -/
def coneH2Bwd : HK (cmid (lin xd2) (lin yd1) (lin D.f2)) (ctop (lin yd2) (lin D.f3)) →ₗ[ℤ_[2]]
    ((Q → ℤ_[2]) ⧸ LinearMap.range (lin D.qd)) :=
  Submodule.liftQ _ ((LinearMap.range (lin D.qd)).mkQ ∘ₗ lin D.p2 ∘ₗ
      (eS X3 Y2).symm.toLinearMap ∘ₗ (LinearMap.ker (ctop (lin yd2) (lin D.f3))).subtype) (by
    rintro ⟨z, hz⟩ ⟨w, hw⟩
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hw' : z = eS X3 Y2 (coneM xd2 yd1 D.f2 *ᵥ (eS X2 Y1).symm w) := by
      rw [eS_coneM, LinearEquiv.apply_symm_apply]; exact hw.symm
    refine ⟨D.p1 *ᵥ (eS X2 Y1).symm w, ?_⟩
    rw [hw', LinearEquiv.symm_apply_apply, lin, lin, Matrix.toLin'_apply, Matrix.toLin'_apply,
      mulVec_of_mul D.hp1, Matrix.mulVec_mulVec])

/-- **`H²` of the cone is the disk cokernel.** -/
def coneH2Equiv : ((Q → ℤ_[2]) ⧸ LinearMap.range (lin D.qd)) ≃ₗ[ℤ_[2]]
    HK (cmid (lin xd2) (lin yd1) (lin D.f2)) (ctop (lin yd2) (lin D.f3)) where
  toLinearMap := coneH2Fwd D
  invFun := coneH2Bwd D
  left_inv q := by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ q
    show coneH2Bwd D (coneH2Fwd D (Submodule.Quotient.mk q)) = Submodule.Quotient.mk q
    simp only [coneH2Fwd, coneH2Bwd, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, coneI2, LinearMap.codRestrict_apply, Submodule.subtype_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [lin, lin, Matrix.toLin'_apply, Matrix.toLin'_apply, mulVec_of_mul D.hpi2,
      Matrix.one_mulVec]
  right_inv z := by
    obtain ⟨x, hx, rfl⟩ := hk_induction z
    show coneH2Fwd D (coneH2Bwd D (Submodule.Quotient.mk ⟨x, hx⟩)) = Submodule.Quotient.mk ⟨x, hx⟩
    simp only [coneH2Fwd, coneH2Bwd, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
    rw [hk_mk_eq_mk]
    set v := (eS X3 Y2).symm x
    have hc : coneMT yd2 D.f3 *ᵥ v = 0 := by
      rw [coneMT_mulVec, LinearEquiv.apply_symm_apply]; exact LinearMap.mem_ker.mp hx
    have e := congrArg (· *ᵥ v) D.hh2
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hc,
      Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at e
    refine ⟨eS X2 Y1 (D.h2 *ᵥ v), ?_⟩
    rw [← eS_coneM, ← e, map_sub, LinearEquiv.apply_symm_apply]
    rfl

/-- **The (5.7) sequence from the `ℤ_[2]` cone package.** With `X` the `C_K` model and `Y` the
central complex: `H¹(X) ≃ H¹(Y)`, and `0 → H²(X) → H²(Y) → J → H³(X) → H³(Y) → 0` is exact with
`J = H²(cone) ≃ coker qd`. Arbitrary zero targets in degree three. -/
theorem cone_budget_shape (hq : LinearMap.ker (lin D.qd) = ⊥) {ZX ZY : Type}
    [AddCommGroup ZX] [Module ℤ_[2] ZX] [AddCommGroup ZY] [Module ℤ_[2] ZY] :
    Function.Bijective (fH1 (lin_comp_eq D.hf0) (lin_comp_eq D.hf1)) ∧
      (Function.Injective (fH2 (lin_comp_eq D.hf1) (lin_comp_eq D.hf2)) ∧
        Function.Exact (fH2 (lin_comp_eq D.hf1) (lin_comp_eq D.hf2))
          (iH2 (a2 := lin xd2) (b1 := lin yd1) (b2 := lin yd2) (f2 := lin D.f2) (f3 := lin D.f3)) ∧
        Function.Exact
          (iH2 (a2 := lin xd2) (b1 := lin yd1) (b2 := lin yd2) (f2 := lin D.f2) (f3 := lin D.f3))
          (pH2 (a2 := lin xd2) (b1 := lin yd1) (b2 := lin yd2) (f2 := lin D.f2) (f3 := lin D.f3)
            (ZX := ZX)) ∧
        Function.Exact
          (pH2 (a2 := lin xd2) (b1 := lin yd1) (b2 := lin yd2) (f2 := lin D.f2) (f3 := lin D.f3)
            (ZX := ZX))
          (fH3 (ZX := ZX) (ZY := ZY) (lin_comp_eq D.hf2)) ∧
        Function.Surjective (fH3 (ZX := ZX) (ZY := ZY) (lin_comp_eq D.hf2))) :=
  ⟨fH1_bijective _ _ (cone_H0 D) (cone_H1 D hq),
    cone_five _ _ (cone_H1 D hq) (cone_H3 D)⟩

/-- **The (5.7) budget existential from the `ℤ_[2]` cone package** (the shape of
`Ms7Mx.E3.BudgetSrc` without its rank count), given the integral facts on the `C_K` side `X`. -/
theorem budget_of_cone (hq : LinearMap.ker (lin D.qd) = ⊥) {hK tK cE : ℕ}
    (hJ : Module.length ℤ_[2] ((Q → ℤ_[2]) ⧸ LinearMap.range (lin D.qd)) ≤ 2 * cE)
    (h1r : Module.finrank ℤ_[2] (HK (lin xd0) (lin xd1)) = 1)
    (h1t : Module.length ℤ_[2] (torsion ℤ_[2] (HK (lin xd0) (lin xd1))) = tK)
    (h2r : Module.finrank ℤ_[2] (HK (lin xd1) (lin xd2)) = 1)
    (h2t : Module.length ℤ_[2] (torsion ℤ_[2] (HK (lin xd1) (lin xd2))) = hK)
    (h3 : Module.length ℤ_[2] (HK (lin xd2) (0 : (X3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = tK) :
    ∃ (H1C H2C J H3C : Type) (_ : AddCommGroup H1C) (_ : Module ℤ_[2] H1C) (_ : AddCommGroup H2C)
      (_ : Module ℤ_[2] H2C) (_ : AddCommGroup J) (_ : Module ℤ_[2] J) (_ : AddCommGroup H3C)
      (_ : Module ℤ_[2] H3C)
      (_ : HK (lin yd0) (lin yd1) ≃ₗ[ℤ_[2]] H1C)
      (i : H2C →ₗ[ℤ_[2]] HK (lin yd1) (lin yd2)) (j : HK (lin yd1) (lin yd2) →ₗ[ℤ_[2]] J)
      (δ : J →ₗ[ℤ_[2]] H3C)
      (l : H3C →ₗ[ℤ_[2]] HK (lin yd2) (0 : (Y3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))),
      (Function.Injective i ∧ Function.Exact i j ∧ Function.Exact j δ ∧ Function.Exact δ l ∧
        Function.Surjective l) ∧
      Module.length ℤ_[2] (Submodule.torsion ℤ_[2] H1C) = tK ∧ Module.length ℤ_[2] H3C = tK ∧
      Module.length ℤ_[2] (Submodule.torsion ℤ_[2] H2C) = hK ∧ Module.length ℤ_[2] J ≤ 2 * cE ∧
      Module.finrank ℤ_[2] H1C = 1 ∧ Module.finrank ℤ_[2] H2C = 1 := by
  obtain ⟨hb, h5⟩ := cone_budget_shape D hq (ZX := Fin 0 → ℤ_[2]) (ZY := Fin 0 → ℤ_[2])
  refine ⟨HK (lin xd0) (lin xd1), HK (lin xd1) (lin xd2),
    HK (cmid (lin xd2) (lin yd1) (lin D.f2)) (ctop (lin yd2) (lin D.f3)),
    HK (lin xd2) (0 : (X3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (LinearEquiv.ofBijective _ hb).symm, _, _, _, _, h5, h1t, h3, h2t,
    ?_, h1r, h2r⟩
  rw [← (coneH2Equiv D).length_eq]
  exact hJ

end Cone

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
