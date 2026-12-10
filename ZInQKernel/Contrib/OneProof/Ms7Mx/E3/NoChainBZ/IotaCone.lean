import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeHEquiv

/-!
# Rank 10 (no-chain base zero), Phase 1 (i): the comparison `ι` from a cone package

`BaseZeroSlotModel` asks for `ι : H¹(K₀) → ℚ₂^{cD1}` landing in central cycles (`hcyc`) and
injective into central cohomology (`hiota`). Given a `ConeHEquiv ℤ_[2]` package of a chain map
`f : X → Y` (`X` the Kummer model, `Y` the limit central complex) with injective disk
differential, and a `ℚ₂`-map `φ` from any space into the rational `X`-cycles that is injective into
rational `H¹(X)`, `ι := f₁ ∘ φ` has both properties (`iotaCone_cyc`, `iotaCone_inj`). The key
input is **`h1_injQ`**: the rationalised `H¹(X) → H¹(Y)` is injective (clearing denominators and
`fH1_bijective` from the integral cone).

Uses the central-fibre `ConeHEquiv`, `ConeLimit`, `ConeLES`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

/-- `ℤ₂ → ℚ₂` on matrices. -/
abbrev mq {m n : Type*} (A : Matrix m n ℤ_[2]) : Matrix m n ℚ_[2] := A.map PadicInt.Coe.ringHom

/-- `ℤ₂ → ℚ₂` on vectors. -/
abbrev vq {n : Type*} (v : n → ℤ_[2]) : n → ℚ_[2] := fun i => (v i : ℚ_[2])

theorem mq_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℤ_[2]) (v : n → ℤ_[2]) :
    mq A *ᵥ vq v = vq (A *ᵥ v) := by
  funext i
  exact (RingHom.map_mulVec PadicInt.Coe.ringHom A v i).symm

theorem norm_two_q : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  have h := Padic.norm_p (p := 2)
  simpa using h

/-- Every `2`-adic number has an integral `2`-power multiple. -/
theorem exists_scale (x : ℚ_[2]) : ∃ n : ℕ, ‖(2 : ℚ_[2]) ^ n * x‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  rw [norm_mul, norm_pow, norm_two_q, inv_pow]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [inv_mul_le_iff₀ h2, mul_one]
  exact hn.le

theorem scale_add {x : ℚ_[2]} {n : ℕ} (h : ‖(2 : ℚ_[2]) ^ n * x‖ ≤ 1) (k : ℕ) :
    ‖(2 : ℚ_[2]) ^ (n + k) * x‖ ≤ 1 := by
  rw [pow_add, mul_comm ((2 : ℚ_[2]) ^ n), mul_assoc, norm_mul, norm_pow, norm_two_q]
  calc (2⁻¹ : ℝ) ^ k * ‖(2 : ℚ_[2]) ^ n * x‖ ≤ 1 * 1 := by
        gcongr
        · exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = 1 := one_mul 1

/-- A rational vector has an integral `2`-power multiple. -/
theorem exists_scale_vec {n : Type*} [Fintype n] (v : n → ℚ_[2]) :
    ∃ N : ℕ, ∀ i, ‖(2 : ℚ_[2]) ^ N * v i‖ ≤ 1 := by
  choose e he using fun i => exists_scale (v i)
  refine ⟨Finset.univ.sup e, fun i => ?_⟩
  have hle : e i ≤ Finset.univ.sup e := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk]
  exact scale_add (he i) k

/-- The integral vector `2^N v`. -/
def intVec {n : Type*} (v : n → ℚ_[2]) (N : ℕ) (h : ∀ i, ‖(2 : ℚ_[2]) ^ N * v i‖ ≤ 1) :
    n → ℤ_[2] := fun i => ⟨(2 : ℚ_[2]) ^ N * v i, h i⟩

theorem vq_intVec {n : Type*} (v : n → ℚ_[2]) (N : ℕ) (h : ∀ i, ‖(2 : ℚ_[2]) ^ N * v i‖ ≤ 1) :
    vq (intVec v N h) = (2 : ℚ_[2]) ^ N • v := rfl

theorem vq_injective {n : Type*} : Function.Injective (vq (n := n)) := by
  intro a b h
  funext i
  exact PadicInt.ext (congrFun h i)

section Cone

variable {Q X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Type}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 ℤ_[2]} {xd1 : Matrix X2 X1 ℤ_[2]} {xd2 : Matrix X3 X2 ℤ_[2]}
  {yd0 : Matrix Y1 Y0 ℤ_[2]} {yd1 : Matrix Y2 Y1 ℤ_[2]} {yd2 : Matrix Y3 Y2 ℤ_[2]}
  (D : ConeHEquiv ℤ_[2] Q xd0 xd1 xd2 yd0 yd1 yd2) (hq : LinearMap.ker (lin D.qd) = ⊥)

include hq in
/-- **Integral `H¹` injectivity at cycle level**: an `X`-cycle whose image is a `Y`-boundary is an
`X`-boundary. -/
theorem h1_inj_int (a : X1 → ℤ_[2]) (ha : xd1 *ᵥ a = 0) (b : Y0 → ℤ_[2])
    (hab : D.f1 *ᵥ a = yd0 *ᵥ b) : ∃ c, xd0 *ᵥ c = a := by
  have hb := (fH1_bijective (lin_comp_eq D.hf0) (lin_comp_eq D.hf1) (ConeHEquiv.cone_H0 D)
    (ConeHEquiv.cone_H1 D hq)).1
  have hk : a ∈ LinearMap.ker (lin xd1) := by
    rw [LinearMap.mem_ker, lin, Matrix.toLin'_apply]; exact ha
  have hz : fH1 (lin_comp_eq D.hf0) (lin_comp_eq D.hf1)
      (Submodule.Quotient.mk ⟨a, hk⟩ : HK (lin xd0) (lin xd1)) = 0 := by
    rw [fH1, hkMap_mk, hk_mk_eq_zero]
    exact ⟨b, by rw [lin, lin, Matrix.toLin'_apply, Matrix.toLin'_apply]; exact hab.symm⟩
  rw [← map_zero (fH1 (lin_comp_eq D.hf0) (lin_comp_eq D.hf1))] at hz
  have h0 := hb hz
  rw [hk_mk_eq_zero] at h0
  obtain ⟨c, hc⟩ := h0
  exact ⟨c, by rw [lin, Matrix.toLin'_apply] at hc; exact hc⟩

include hq in
/-- **Rational `H¹` injectivity**: a rational `X`-cycle whose image under `f₁` is a rational
`Y`-boundary is a rational `X`-boundary. -/
theorem h1_injQ (v : X1 → ℚ_[2]) (hv : mq xd1 *ᵥ v = 0) (w : Y0 → ℚ_[2])
    (hw : mq D.f1 *ᵥ v = mq yd0 *ᵥ w) : ∃ u, v = mq xd0 *ᵥ u := by
  obtain ⟨Nv, hNv⟩ := exists_scale_vec v
  obtain ⟨Nw, hNw⟩ := exists_scale_vec w
  have hv' : ∀ i, ‖(2 : ℚ_[2]) ^ (Nv + Nw) * v i‖ ≤ 1 := fun i => scale_add (hNv i) Nw
  have hw' : ∀ i, ‖(2 : ℚ_[2]) ^ (Nv + Nw) * w i‖ ≤ 1 := fun i => by
    rw [add_comm]; exact scale_add (hNw i) Nv
  set N := Nv + Nw
  set a := intVec v N hv'
  set b := intVec w N hw'
  have ha : xd1 *ᵥ a = 0 := by
    apply vq_injective
    rw [← mq_mulVec, vq_intVec, Matrix.mulVec_smul, hv, smul_zero]
    rfl
  have hab : D.f1 *ᵥ a = yd0 *ᵥ b := by
    apply vq_injective
    rw [← mq_mulVec, ← mq_mulVec, vq_intVec, vq_intVec, Matrix.mulVec_smul, Matrix.mulVec_smul, hw]
  obtain ⟨c, hc⟩ := h1_inj_int D hq a ha b hab
  refine ⟨((2 : ℚ_[2]) ^ N)⁻¹ • vq c, ?_⟩
  rw [Matrix.mulVec_smul, mq_mulVec, hc, vq_intVec, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero N (by norm_num)), one_smul]

/-- **`ι` from the cone package**: `f₁ ∘ φ`. -/
def iotaCone {H : Type*} [AddCommGroup H] [Module ℚ_[2] H] (φ : H →ₗ[ℚ_[2]] (X1 → ℚ_[2])) :
    H →ₗ[ℚ_[2]] (Y1 → ℚ_[2]) :=
  (mq D.f1).mulVecLin ∘ₗ φ

/-- **`hcyc`**: `ι` lands in the central cycles. -/
theorem iotaCone_cyc {H : Type*} [AddCommGroup H] [Module ℚ_[2] H]
    (φ : H →ₗ[ℚ_[2]] (X1 → ℚ_[2])) (hφc : ∀ x, mq xd1 *ᵥ φ x = 0)
    (Cd1 : Matrix Y2 Y1 ℚ_[2]) (hC1 : Cd1 = mq yd1) (x : H) :
    Cd1 *ᵥ iotaCone D φ x = 0 := by
  rw [iotaCone, LinearMap.comp_apply, Matrix.mulVecLin_apply, hC1, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, D.hf1, Matrix.map_mul, ← Matrix.mulVec_mulVec, hφc, Matrix.mulVec_zero]

include hq in
/-- **`hiota`**: `ι` is injective into central cohomology. -/
theorem iotaCone_inj {H : Type*} [AddCommGroup H] [Module ℚ_[2] H]
    (φ : H →ₗ[ℚ_[2]] (X1 → ℚ_[2])) (hφc : ∀ x, mq xd1 *ᵥ φ x = 0)
    (hφi : ∀ x, (∃ u, φ x = mq xd0 *ᵥ u) → x = 0)
    (Cd0 : Matrix Y1 Y0 ℚ_[2]) (hC0 : Cd0 = mq yd0) (x : H)
    (hx : ∃ w, iotaCone D φ x = Cd0 *ᵥ w) : x = 0 := by
  obtain ⟨w, hw⟩ := hx
  rw [iotaCone, LinearMap.comp_apply, Matrix.mulVecLin_apply, hC0] at hw
  exact hφi x (h1_injQ D hq (φ x) (hφc x) w hw)

/-- **`hkappa` from the cone package**: if `φ x` is represented by an integral `X`-cycle `κ` (up to
a rational `X`-boundary), and `J` agrees with `f₁ κ` up to an integral `Y`-boundary, then
`J = ι x + (central boundary)` rationally. -/
theorem hkappa_of_cone {H : Type*} [AddCommGroup H] [Module ℚ_[2] H]
    (φ : H →ₗ[ℚ_[2]] (X1 → ℚ_[2])) (x : H) (κ : X1 → ℤ_[2]) (u0 : X0 → ℚ_[2])
    (hφx : φ x = vq κ + mq xd0 *ᵥ u0) (J : Y1 → ℤ_[2]) (b : Y0 → ℤ_[2])
    (hJ : J = D.f1 *ᵥ κ + yd0 *ᵥ b) (Cd0 : Matrix Y1 Y0 ℚ_[2]) (hC0 : Cd0 = mq yd0) :
    ∃ w, vq J = iotaCone D φ x + Cd0 *ᵥ w := by
  refine ⟨vq b - mq D.f0 *ᵥ u0, ?_⟩
  have hJq : vq J = vq (D.f1 *ᵥ κ) + vq (yd0 *ᵥ b) := by
    rw [hJ]; funext i; simp [vq]
  rw [hJq, iotaCone, LinearMap.comp_apply, Matrix.mulVecLin_apply, hφx, Matrix.mulVec_add,
    mq_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← D.hf0, Matrix.map_mul,
    ← Matrix.mulVec_mulVec, hC0, Matrix.mulVec_sub, ← mq_mulVec, ← mq_mulVec]
  abel

end Cone

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
