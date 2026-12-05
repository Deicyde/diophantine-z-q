import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeLimit

/-!
# Central fibre lane, D: the cone package up to homotopy on the disk side

`ConeHEquiv R Q xd0 … yd2`, the `ConeRetract` variant asked for by `clrIn` (d1): the disk `Q → Q`
(`qd`) is homotopy equivalent to the cone, i.e. instead of `p ∘ i = 1` on the disk there is a disk
homotopy `k` with `p₁i₁ − 1 = k·qd` and `p₂i₂ − 1 = qd·k`; the cone-side identities are those of
`ConeRetract`. This is what a quasi-isomorphism of bounded finite free complexes gives
(`PairedFunctional.homotopyEquiv_of_quasiIso_free`) without padding.

* `ConeRetract.toHEquiv` (`k = 0`), `ConeHEquiv.map`, `.stack`, `.ulim` (the `U`-limit of stage
  packages over `ℤ/2^s`);
* `ConeHEquiv.cone_H0`, `cone_H1`, `cone_H3`, `coneH2Equiv` (now through the homotopy `k`),
  **`ConeHEquiv.budget_of_cone`**: the same (5.7) budget existential as `budget_of_cone`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Matrix Module Submodule

/-- **The cone package up to homotopy on the disk side.** -/
structure ConeHEquiv (R : Type*) [CommRing R] (Q : Type*) {X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Type*}
    [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
    [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
    (xd0 : Matrix X1 X0 R) (xd1 : Matrix X2 X1 R) (xd2 : Matrix X3 X2 R)
    (yd0 : Matrix Y1 Y0 R) (yd1 : Matrix Y2 Y1 R) (yd2 : Matrix Y3 Y2 R) where
  f0 : Matrix Y0 X0 R
  f1 : Matrix Y1 X1 R
  f2 : Matrix Y2 X2 R
  f3 : Matrix Y3 X3 R
  hf0 : yd0 * f0 = f1 * xd0
  hf1 : yd1 * f1 = f2 * xd1
  hf2 : yd2 * f2 = f3 * xd2
  qd : Matrix Q Q R
  i1 : Matrix (X2 ⊕ Y1) Q R
  i2 : Matrix (X3 ⊕ Y2) Q R
  p1 : Matrix Q (X2 ⊕ Y1) R
  p2 : Matrix Q (X3 ⊕ Y2) R
  h0 : Matrix X0 (X1 ⊕ Y0) R
  h1 : Matrix (X1 ⊕ Y0) (X2 ⊕ Y1) R
  h2 : Matrix (X2 ⊕ Y1) (X3 ⊕ Y2) R
  h3 : Matrix (X3 ⊕ Y2) Y3 R
  /-- the disk homotopy (degree `2 → 1`) -/
  k : Matrix Q Q R
  hi1 : coneM xd2 yd1 f2 * i1 = i2 * qd
  hi2 : coneMT yd2 f3 * i2 = 0
  hp1 : qd * p1 = p2 * coneM xd2 yd1 f2
  hp0 : p1 * coneM xd1 yd0 f1 = 0
  hk1 : p1 * i1 - 1 = k * qd
  hk2 : p2 * i2 - 1 = qd * k
  hh0 : coneM1 xd0 f0 * h0 + h1 * coneM xd1 yd0 f1 = -1
  hh1 : i1 * p1 - 1 = coneM xd1 yd0 f1 * h1 + h2 * coneM xd2 yd1 f2
  hh2 : i2 * p2 - 1 = coneM xd2 yd1 f2 * h2 + h3 * coneMT yd2 f3
  hh3 : coneMT yd2 f3 * h3 = -1

section Basic

variable {R : Type*} [CommRing R] {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type*}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 R} {xd1 : Matrix X2 X1 R} {xd2 : Matrix X3 X2 R}
  {yd0 : Matrix Y1 Y0 R} {yd1 : Matrix Y2 Y1 R} {yd2 : Matrix Y3 Y2 R}

/-- A strict retract is a homotopy equivalence (`k = 0`). -/
def ConeRetract.toHEquiv (D : ConeRetract R Q xd0 xd1 xd2 yd0 yd1 yd2) :
    ConeHEquiv R Q xd0 xd1 xd2 yd0 yd1 yd2 where
  f0 := D.f0
  f1 := D.f1
  f2 := D.f2
  f3 := D.f3
  hf0 := D.hf0
  hf1 := D.hf1
  hf2 := D.hf2
  qd := D.qd
  i1 := D.i1
  i2 := D.i2
  p1 := D.p1
  p2 := D.p2
  h0 := D.h0
  h1 := D.h1
  h2 := D.h2
  h3 := D.h3
  k := 0
  hi1 := D.hi1
  hi2 := D.hi2
  hp1 := D.hp1
  hp0 := D.hp0
  hk1 := by rw [D.hpi1, sub_self, Matrix.zero_mul]
  hk2 := by rw [D.hpi2, sub_self, Matrix.mul_zero]
  hh0 := D.hh0
  hh1 := D.hh1
  hh2 := D.hh2
  hh3 := D.hh3

namespace ConeHEquiv

/-- **Transport along a ring hom.** -/
def map {S : Type*} [CommRing S] (φ : R →+* S) (D : ConeHEquiv R Q xd0 xd1 xd2 yd0 yd1 yd2) :
    ConeHEquiv S Q (xd0.map φ) (xd1.map φ) (xd2.map φ) (yd0.map φ) (yd1.map φ) (yd2.map φ) where
  f0 := D.f0.map φ
  f1 := D.f1.map φ
  f2 := D.f2.map φ
  f3 := D.f3.map φ
  hf0 := by rw [← Matrix.map_mul, ← Matrix.map_mul, D.hf0]
  hf1 := by rw [← Matrix.map_mul, ← Matrix.map_mul, D.hf1]
  hf2 := by rw [← Matrix.map_mul, ← Matrix.map_mul, D.hf2]
  qd := D.qd.map φ
  i1 := D.i1.map φ
  i2 := D.i2.map φ
  p1 := D.p1.map φ
  p2 := D.p2.map φ
  h0 := D.h0.map φ
  h1 := D.h1.map φ
  h2 := D.h2.map φ
  h3 := D.h3.map φ
  k := D.k.map φ
  hi1 := by rw [← coneM_map, ← Matrix.map_mul, ← Matrix.map_mul, D.hi1]
  hi2 := by rw [← coneMT_map, ← Matrix.map_mul, D.hi2, Matrix.map_zero _ (map_zero φ)]
  hp1 := by rw [← coneM_map, ← Matrix.map_mul, ← Matrix.map_mul, D.hp1]
  hp0 := by rw [← coneM_map, ← Matrix.map_mul, D.hp0, Matrix.map_zero _ (map_zero φ)]
  hk1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← D.hk1, Matrix.map_sub _ (map_sub φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  hk2 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← D.hk2, Matrix.map_sub _ (map_sub φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  hh0 := by
    rw [← coneM1_map, ← coneM_map, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add φ), D.hh0, Matrix.map_neg _ (map_neg φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  hh1 := by
    rw [← coneM_map, ← coneM_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add φ), ← D.hh1, Matrix.map_sub _ (map_sub φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  hh2 := by
    rw [← coneM_map, ← coneMT_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add φ), ← D.hh2, Matrix.map_sub _ (map_sub φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  hh3 := by
    rw [← coneMT_map, ← Matrix.map_mul, D.hh3, Matrix.map_neg _ (map_neg φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]

end ConeHEquiv

end Basic

namespace ConeHEquiv

variable {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type*}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {Rs : ℕ → Type*} [∀ s, CommRing (Rs s)]
  {xd0 : ∀ s, Matrix X1 X0 (Rs s)} {xd1 : ∀ s, Matrix X2 X1 (Rs s)}
  {xd2 : ∀ s, Matrix X3 X2 (Rs s)} {yd0 : ∀ s, Matrix Y1 Y0 (Rs s)}
  {yd1 : ∀ s, Matrix Y2 Y1 (Rs s)} {yd2 : ∀ s, Matrix Y3 Y2 (Rs s)}

/-- **A family of stage packages is a package over the product ring.** -/
def stack (D : ∀ s, ConeHEquiv (Rs s) Q (xd0 s) (xd1 s) (xd2 s) (yd0 s) (yd1 s) (yd2 s)) :
    ConeHEquiv (∀ s, Rs s) Q (stk xd0) (stk xd1) (stk xd2) (stk yd0) (stk yd1) (stk yd2) where
  f0 := stk fun s => (D s).f0
  f1 := stk fun s => (D s).f1
  f2 := stk fun s => (D s).f2
  f3 := stk fun s => (D s).f3
  hf0 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, stk_map_eval, stk_map_eval, stk_map_eval, stk_map_eval]
    exact (D s).hf0
  hf1 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, stk_map_eval, stk_map_eval, stk_map_eval, stk_map_eval]
    exact (D s).hf1
  hf2 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, stk_map_eval, stk_map_eval, stk_map_eval, stk_map_eval]
    exact (D s).hf2
  qd := stk fun s => (D s).qd
  i1 := stk fun s => (D s).i1
  i2 := stk fun s => (D s).i2
  p1 := stk fun s => (D s).p1
  p2 := stk fun s => (D s).p2
  h0 := stk fun s => (D s).h0
  h1 := stk fun s => (D s).h1
  h2 := stk fun s => (D s).h2
  h3 := stk fun s => (D s).h3
  k := stk fun s => (D s).k
  hi1 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, coneM_map]
    exact (D s).hi1
  hi2 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, coneMT_map, Matrix.map_zero _ (map_zero _)]
    exact (D s).hi2
  hp1 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, coneM_map]
    exact (D s).hp1
  hp0 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, coneM_map, Matrix.map_zero _ (map_zero _)]
    exact (D s).hp0
  hk1 := eq_of_map_eval fun s => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hk1
  hk2 := eq_of_map_eval fun s => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hk2
  hh0 := eq_of_map_eval fun s => by
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, coneM1_map, coneM_map,
      Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hh0
  hh1 := eq_of_map_eval fun s => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, coneM_map, coneM_map, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hh1
  hh2 := eq_of_map_eval fun s => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, coneM_map, coneMT_map, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hh2
  hh3 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, coneMT_map, Matrix.map_neg _ (map_neg _),
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hh3

end ConeHEquiv

section ULim

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
  {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type*}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]

/-- **The `U`-limit of homotopy-equivalence stage packages.** -/
def ConeHEquiv.ulim {xd0 : ∀ s, Matrix X1 X0 (ZMod (2 ^ s))} {xd1 : ∀ s, Matrix X2 X1 (ZMod (2 ^ s))}
    {xd2 : ∀ s, Matrix X3 X2 (ZMod (2 ^ s))} {yd0 : ∀ s, Matrix Y1 Y0 (ZMod (2 ^ s))}
    {yd1 : ∀ s, Matrix Y2 Y1 (ZMod (2 ^ s))} {yd2 : ∀ s, Matrix Y3 Y2 (ZMod (2 ^ s))}
    (D : ∀ s, ConeHEquiv (ZMod (2 ^ s)) Q (xd0 s) (xd1 s) (xd2 s) (yd0 s) (yd1 s) (yd2 s)) :
    ConeHEquiv ℤ_[2] Q (mlim U hU xd0) (mlim U hU xd1) (mlim U hU xd2) (mlim U hU yd0)
      (mlim U hU yd1) (mlim U hU yd2) :=
  (ConeHEquiv.stack D).map (ulimZ U hU)

theorem ConeHEquiv.ulim_qd {xd0 : ∀ s, Matrix X1 X0 (ZMod (2 ^ s))}
    {xd1 : ∀ s, Matrix X2 X1 (ZMod (2 ^ s))} {xd2 : ∀ s, Matrix X3 X2 (ZMod (2 ^ s))}
    {yd0 : ∀ s, Matrix Y1 Y0 (ZMod (2 ^ s))} {yd1 : ∀ s, Matrix Y2 Y1 (ZMod (2 ^ s))}
    {yd2 : ∀ s, Matrix Y3 Y2 (ZMod (2 ^ s))}
    (D : ∀ s, ConeHEquiv (ZMod (2 ^ s)) Q (xd0 s) (xd1 s) (xd2 s) (yd0 s) (yd1 s) (yd2 s)) :
    (ConeHEquiv.ulim U hU D).qd = mlim U hU (fun s => (D s).qd) := rfl

end ULim

section Cone

variable {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 ℤ_[2]} {xd1 : Matrix X2 X1 ℤ_[2]} {xd2 : Matrix X3 X2 ℤ_[2]}
  {yd0 : Matrix Y1 Y0 ℤ_[2]} {yd1 : Matrix Y2 Y1 ℤ_[2]} {yd2 : Matrix Y3 Y2 ℤ_[2]}
  (D : ConeHEquiv ℤ_[2] Q xd0 xd1 xd2 yd0 yd1 yd2)

namespace ConeHEquiv

/-- The cone has no `H⁰`. -/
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

/-- The cone has no `H¹` when the disk differential is injective. -/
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

/-- The cone has no `H³`. -/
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

/-- **`H²` of the cone is the disk cokernel** (through the disk homotopy `k`). -/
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
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨D.k *ᵥ q, ?_⟩
    rw [lin, lin, lin, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← D.hk2, Matrix.sub_mulVec, Matrix.one_mulVec]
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

/-- **The (5.7) budget existential from a homotopy-equivalence cone package.** -/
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
  have hb := fH1_bijective (lin_comp_eq D.hf0) (lin_comp_eq D.hf1) (cone_H0 D) (cone_H1 D hq)
  have h5 := cone_five (ZX := Fin 0 → ℤ_[2]) (ZY := Fin 0 → ℤ_[2]) (lin_comp_eq D.hf1)
    (lin_comp_eq D.hf2) (cone_H1 D hq) (cone_H3 D)
  refine ⟨HK (lin xd0) (lin xd1), HK (lin xd1) (lin xd2),
    HK (cmid (lin xd2) (lin yd1) (lin D.f2)) (ctop (lin yd2) (lin D.f3)),
    HK (lin xd2) (0 : (X3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (LinearEquiv.ofBijective _ hb).symm, _, _, _, _, h5, h1t, h3, h2t,
    ?_, h1r, h2r⟩
  rw [← (coneH2Equiv D).length_eq]
  exact hJ

end ConeHEquiv

end Cone

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
