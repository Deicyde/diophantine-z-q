import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.BudgetGlue

/-!
# Central fibre lane: non-vacuity witnesses for the third checkpoint

* `idCone`: the identity cone of any three-term matrix complex (`f = 1`, no disks, contraction
  `(a, b) ↦ (-b, 0)`) is a `ConeRetract` — all of its identities hold;
* `trivFam b`: the zero family models (`m₀ = m₁ = m₂ = 0`, `N = Empty`);
* **`nv_budgetSrc_of_cone`**: for every cofinite ultrafilter, the hypotheses of `budgetSrc_of_cone`
  are met by `trivFam b` and the identity cones, so `BudgetSrc (familyLimit (trivFam b) U hU) 0 0 0 0`
  holds through `budgetSrc_of_cone` (`H¹ = H² = ℤ₂`, `H³ = 0`);
* `nv_hyperfilter`: such an ultrafilter exists;
* `nv_phic_one`, `nv_ulim_const`: the stage central map and `ulim_eq_ulimZ` on simple inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Filter Matrix Module Submodule
open ZInQ.Contrib.OneProof.MsFamilySelmer (FamModels StageModels)
open ZInQ.Contrib.OneProof.Ms7E3 (familyLimit)
open ZInQ.Manuscript.RC.Limits (StageA)
open ZInQ.Manuscript.RC.Determinant (SignGroup)

section IdCone

variable {R : Type} [CommRing R] {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1] [Fintype X2]
  [Fintype X3] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]

/-- **The identity cone** of `d0, d1, d2`: `f = 1`, no disks, the contraction `(a, b) ↦ (-b, 0)`. -/
def idCone (d0 : Matrix X1 X0 R) (d1 : Matrix X2 X1 R) (d2 : Matrix X3 X2 R) :
    ConeRetract R (Fin 0) d0 d1 d2 d0 d1 d2 where
  f0 := 1
  f1 := 1
  f2 := 1
  f3 := 1
  hf0 := by rw [Matrix.mul_one, Matrix.one_mul]
  hf1 := by rw [Matrix.mul_one, Matrix.one_mul]
  hf2 := by rw [Matrix.mul_one, Matrix.one_mul]
  qd := 0
  i1 := 0
  i2 := 0
  p1 := 0
  p2 := 0
  h0 := Matrix.fromCols 0 (-1)
  h1 := Matrix.fromBlocks 0 (-1) 0 0
  h2 := Matrix.fromBlocks 0 (-1) 0 0
  h3 := Matrix.fromRows (-1) 0
  hi1 := by rw [Matrix.mul_zero, Matrix.zero_mul]
  hi2 := by rw [Matrix.mul_zero]
  hp1 := by rw [Matrix.mul_zero, Matrix.zero_mul]
  hp0 := by rw [Matrix.zero_mul]
  hpi1 := Subsingleton.elim _ _
  hpi2 := Subsingleton.elim _ _
  hh0 := by
    simp only [coneM1, coneM, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    congr 1 <;> simp
  hh1 := by
    simp only [coneM, Matrix.fromBlocks_multiply, Matrix.mul_zero, zero_sub]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    congr 1 <;> simp
  hh2 := by
    simp only [coneM, coneMT, Matrix.fromBlocks_multiply, Matrix.fromRows_mul_fromCols]
    rw [Matrix.mul_zero, zero_sub, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]
    congr 1 <;> simp
  hh3 := by
    simp only [coneMT, Matrix.fromCols_mul_fromRows]
    simp

end IdCone

/-- **The zero family models.** -/
def trivFam (b : ℕ) : FamModels b where
  m0 := 0
  m1 := 0
  m2 := 0
  N := Empty
  c0 := fun _ => 0
  Y := fun _ => 0
  P := fun _ => 0
  Q := fun _ => 0
  T := fun _ => 0
  B := fun _ => 0
  U := fun _ => 0
  V := fun _ => 0
  c1_c0 := fun _ => by simp [Matrix.fromBlocks_zero]
  c2_c1 := fun _ => by simp [Matrix.fromBlocks_zero]
  z := fun _ => 0
  hz := fun _ => Matrix.mulVec_zero _
  lam := fun _ => 0
  hlam := fun _ => Matrix.zero_vecMul _

section Zero

variable {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module ℤ_[2] M₁] [AddCommGroup M₂]
  [Module ℤ_[2] M₂] [AddCommGroup M₃] [Module ℤ_[2] M₃]

/-- `HK` of two zero maps is the middle term. -/
def hkZeroZero : HK (0 : M₁ →ₗ[ℤ_[2]] M₂) (0 : M₂ →ₗ[ℤ_[2]] M₃) ≃ₗ[ℤ_[2]] M₂ :=
  hkZeroEquiv 0 ≪≫ₗ (Submodule.quotEquivOfEqBot _ LinearMap.range_zero)

theorem length_torsion_pi_zero (ι : Type) :
    Module.length ℤ_[2] (torsion ℤ_[2] (ι → ℤ_[2])) = 0 := by
  rw [Module.length_eq_zero_iff]
  refine ⟨fun x y => Subtype.ext ?_⟩
  have hx : ∀ z : torsion ℤ_[2] (ι → ℤ_[2]), (z : ι → ℤ_[2]) = 0 := by
    intro z
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp z.2
    funext i
    have := congrFun ha i
    simp only [Pi.smul_apply, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (nonZeroDivisors.coe_ne_zero a)
  rw [hx x, hx y]

end Zero

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

theorem lin_zero {m n : Type} [Fintype n] [DecidableEq n] :
    lin (0 : Matrix m n ℤ_[2]) = 0 := map_zero _

theorem hk00_finrank {ι0 ι1 ι2 : Type} [Fintype ι0] [DecidableEq ι0] [Fintype ι1]
    [DecidableEq ι1] :
    Module.finrank ℤ_[2] (HK (lin (0 : Matrix ι1 ι0 ℤ_[2])) (lin (0 : Matrix ι2 ι1 ℤ_[2]))) =
      Fintype.card ι1 := by
  rw [lin_zero, lin_zero]
  exact hkZeroZero.finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℤ_[2])

theorem hk00_torsion {ι0 ι1 ι2 : Type} [Fintype ι0] [DecidableEq ι0] [Fintype ι1]
    [DecidableEq ι1] :
    Module.length ℤ_[2] (torsion ℤ_[2]
      (HK (lin (0 : Matrix ι1 ι0 ℤ_[2])) (lin (0 : Matrix ι2 ι1 ℤ_[2])))) = 0 := by
  rw [lin_zero, lin_zero]
  exact (torsionEquiv hkZeroZero).length_eq.trans (length_torsion_pi_zero ι1)

theorem length_quot_empty {ι : Type} [IsEmpty ι] (N : Submodule ℤ_[2] (ι → ℤ_[2])) :
    Module.length ℤ_[2] ((ι → ℤ_[2]) ⧸ N) = 0 := by
  have : Subsingleton ((ι → ℤ_[2]) ⧸ N) := (Submodule.mkQ_surjective N).subsingleton
  exact Module.length_eq_zero_iff.mpr this

theorem hk0_top {ι2 ι3 : Type} [Fintype ι2] [DecidableEq ι2] [IsEmpty ι3] [Fintype ι3]
    [DecidableEq ι3] :
    Module.length ℤ_[2] (HK (lin (0 : Matrix ι3 ι2 ℤ_[2]))
      (0 : (ι3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = 0 := by
  rw [lin_zero]
  exact (hkZeroEquiv _).length_eq.trans (length_quot_empty _)

theorem hk00_finrank' {ι0 ι1 ι2 : Type} [Fintype ι0] [DecidableEq ι0] [Fintype ι1]
    [DecidableEq ι1] {A : Matrix ι1 ι0 ℤ_[2]} {B : Matrix ι2 ι1 ℤ_[2]} (hA : A = 0) (hB : B = 0) :
    Module.finrank ℤ_[2] (HK (lin A) (lin B)) = Fintype.card ι1 := by
  subst hA hB
  exact hk00_finrank

theorem hk00_torsion' {ι0 ι1 ι2 : Type} [Fintype ι0] [DecidableEq ι0] [Fintype ι1]
    [DecidableEq ι1] {A : Matrix ι1 ι0 ℤ_[2]} {B : Matrix ι2 ι1 ℤ_[2]} (hA : A = 0) (hB : B = 0) :
    Module.length ℤ_[2] (torsion ℤ_[2] (HK (lin A) (lin B))) = 0 := by
  subst hA hB
  exact hk00_torsion

theorem hk0_top' {ι2 ι3 : Type} [Fintype ι2] [DecidableEq ι2] [IsEmpty ι3] [Fintype ι3]
    [DecidableEq ι3] {A : Matrix ι3 ι2 ℤ_[2]} (hA : A = 0) :
    Module.length ℤ_[2] (HK (lin A) (0 : (ι3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = 0 := by
  subst hA
  exact hk0_top

/-- **Non-vacuity of `budgetSrc_of_cone`.** -/
theorem nv_budgetSrc_of_cone (b : ℕ) : BudgetSrc (familyLimit (trivFam b) U hU) 0 0 0 0 := by
  have hz : (fun s => φcS b s 0) = (0 : ∀ s, ZMod (2 ^ s)) := funext fun s => map_zero _
  have e0 : mlim U hU (fun s => ((trivFam b).c0 s).map (φcS b s)) = 0 := by
    funext i j
    show ulimZ U hU (fun s => φcS b s 0) = 0
    rw [hz, map_zero]
  have e1 : mlim U hU (fun s => ((trivFam b).P s).map (φcS b s)) = 0 := by
    funext i j
    show ulimZ U hU (fun s => φcS b s 0) = 0
    rw [hz, map_zero]
  have e2 : mlim U hU (fun s => ((trivFam b).U s).map (φcS b s)) = 0 := by
    funext i j
    show ulimZ U hU (fun s => φcS b s 0) = 0
    rw [hz, map_zero]
  have : IsEmpty (Fin (trivFam b).m2) := (Fin.isEmpty' : IsEmpty (Fin 0))
  refine budgetSrc_of_cone U hU (trivFam b)
    (fun s => idCone (((trivFam b).c0 s).map (φcS b s)) (((trivFam b).P s).map (φcS b s))
      (((trivFam b).U s).map (φcS b s))) (Nat.zero_le _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Subsingleton.elim _ _
  · rw [length_quot_empty]
    exact zero_le
  · exact (hk00_finrank' e0 e1).trans (by show Fintype.card (Fin 0 ⊕ Unit ⊕ Fin 0) = 1; decide)
  · exact hk00_torsion' e0 e1
  · exact (hk00_finrank' e1 e2).trans (by show Fintype.card (Fin 0 ⊕ Unit ⊕ Fin 0) = 1; decide)
  · exact hk00_torsion' e1 e2
  · exact hk0_top' e2

/-- A cofinite ultrafilter exists. -/
theorem nv_hyperfilter : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite :=
  ⟨Filter.hyperfilter ℕ, Filter.hyperfilter_le_cofinite⟩

/-- The stage central map sends `1` to `1`. -/
theorem nv_phic_one (b s : ℕ) : φcS b s 1 = 1 := map_one _

/-- `ulim_eq_ulimZ` on a constant sequence. -/
theorem nv_ulim_const (a : ℤ_[2]) :
    ulimZ U hU (fun s => PadicInt.toZModPow s a) = a := ulimZ_toZModPow U hU a

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
