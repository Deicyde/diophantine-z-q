import ZInQKernel.Contrib.CentralQ.RankQ
import ZInQKernel.Contrib.OneProof.GenuineSelmerB.CentralAug

/-!
# Rank 10 `central`, part (a2): `centralKummerDims_of_cone`

From an integral cone package `D : ConeHEquiv ℤ₂ Q xd yd` with injective disk differential
(the central-fibre interface `ConeHEquiv`), the integral cohomology ranks of the central side `Y`
agree with those of the Kummer side `X` in degrees `1, 2, 3`, and `H⁰(Y)` is a quotient of
`H⁰(X)` (`cone_ranks`). Over the field `ℚ₂` the rational central fibre `C` (with differentials
the images of `yd`) then has the cohomology dimensions of `X`, and given the rational dimensions
`0, 1, 1, 0` of `K₀` the four comparisons `qi0`–`qi3` of `CentralKummerDims` exist by equality of
dimensions (**`centralKummerDims_of_cone`**).

Kinds: PROVED theorems. Inputs are hypotheses (the cone package, the rational dimensions of `K₀`,
and the integral ranks of `X`), counted where the consumer discharges them.
-/

noncomputable section

namespace ZInQ.Contrib.CentralQ

open Module Matrix
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.OneProof.GenuineSelmerB (CentralKummerDims matH1 matH2 matH3)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)

section ConeRanks

variable {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 ℤ_[2]} {xd1 : Matrix X2 X1 ℤ_[2]} {xd2 : Matrix X3 X2 ℤ_[2]}
  {yd0 : Matrix Y1 Y0 ℤ_[2]} {yd1 : Matrix Y2 Y1 ℤ_[2]} {yd2 : Matrix Y3 Y2 ℤ_[2]}
  (D : ConeHEquiv ℤ_[2] Q xd0 xd1 xd2 yd0 yd1 yd2)

/-- The cone's `H²` has rank zero when the disk differential is injective. PROVED. -/
theorem finrank_coneH2 (hq : LinearMap.ker (lin D.qd) = ⊥) :
    finrank ℤ_[2] (HK (cmid (lin xd2) (lin yd1) (lin D.f2)) (ctop (lin yd2) (lin D.f3))) = 0 := by
  rw [← (ConeHEquiv.coneH2Equiv D).finrank_eq]
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (lin D.qd))
  have h2 : finrank ℤ_[2] (LinearMap.range (lin D.qd)) = finrank ℤ_[2] (Q → ℤ_[2]) :=
    LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hq)
  omega

/-- **Degree one.** PROVED. -/
theorem finrank_H1_eq (hq : LinearMap.ker (lin D.qd) = ⊥) :
    finrank ℤ_[2] (HK (lin yd0) (lin yd1)) = finrank ℤ_[2] (HK (lin xd0) (lin xd1)) :=
  (LinearEquiv.ofBijective _ (fH1_bijective (lin_comp_eq D.hf0) (lin_comp_eq D.hf1)
    (ConeHEquiv.cone_H0 D) (ConeHEquiv.cone_H1 D hq))).finrank_eq.symm

/-- **Degrees two and three**, from the five-term sequence of the cone. PROVED. -/
theorem finrank_H23_eq (hq : LinearMap.ker (lin D.qd) = ⊥) :
    finrank ℤ_[2] (HK (lin yd1) (lin yd2)) = finrank ℤ_[2] (HK (lin xd1) (lin xd2)) ∧
      finrank ℤ_[2] (HK (lin yd2) (0 : (Y3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) =
        finrank ℤ_[2] (HK (lin xd2) (0 : (X3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) := by
  obtain ⟨hinj, hex1, hex2, hex3, hsurj⟩ :=
    cone_five (ZX := Fin 0 → ℤ_[2]) (ZY := Fin 0 → ℤ_[2]) (lin_comp_eq D.hf1)
      (lin_comp_eq D.hf2) (ConeHEquiv.cone_H1 D hq) (ConeHEquiv.cone_H3 D)
  have hJ := finrank_coneH2 D hq
  refine ⟨?_, ?_⟩
  · -- `0 → H²X → H²Y → J`
    have e1 := LinearMap.finrank_range_add_finrank_ker
      (iH2 (a2 := lin xd2) (b1 := lin yd1) (b2 := lin yd2) (f2 := lin D.f2) (f3 := lin D.f3))
    rw [LinearMap.exact_iff.1 hex1, LinearMap.finrank_range_of_inj hinj] at e1
    have e2 := Submodule.finrank_le (LinearMap.range
      (iH2 (a2 := lin xd2) (b1 := lin yd1) (b2 := lin yd2) (f2 := lin D.f2) (f3 := lin D.f3)))
    omega
  · -- `J → H³X → H³Y → 0`
    have e1 := LinearMap.finrank_range_add_finrank_ker (fH3 (ZX := Fin 0 → ℤ_[2])
      (ZY := Fin 0 → ℤ_[2]) (lin_comp_eq D.hf2))
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, LinearMap.exact_iff.1 hex3] at e1
    have e2 := LinearMap.finrank_range_le (pH2 (ZX := Fin 0 → ℤ_[2]) (a2 := lin xd2)
      (b1 := lin yd1) (b2 := lin yd2) (f2 := lin D.f2) (f3 := lin D.f3))
    omega

include D in
/-- **Degree zero:** `H⁰(Y)` is a quotient of `H⁰(X)`. PROVED. -/
theorem finrank_H0_le :
    finrank ℤ_[2] (LinearMap.ker (lin yd0)) ≤ finrank ℤ_[2] (LinearMap.ker (lin xd0)) := by
  have hsq := lin_comp_eq D.hf0
  let φ : LinearMap.ker (lin xd0) →ₗ[ℤ_[2]] LinearMap.ker (lin yd0) :=
    (lin D.f0).restrict (p := LinearMap.ker (lin xd0)) (q := LinearMap.ker (lin yd0)) (fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← LinearMap.comp_apply, hsq, LinearMap.comp_apply, hx, map_zero])
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have hc : ((0 : X1 → ℤ_[2]), y) ∈ LinearMap.ker (cmid (lin xd1) (lin yd0) (lin D.f1)) := by
      rw [LinearMap.mem_ker, cmid_apply, map_zero, neg_zero, map_zero, zero_add,
        LinearMap.mem_ker.1 hy]
      rfl
    have h0 := Subsingleton.elim (h := ConeHEquiv.cone_H0 D)
      (Submodule.Quotient.mk ⟨((0 : X1 → ℤ_[2]), y), hc⟩) 0
    obtain ⟨x, hx⟩ := (hk_mk_eq_zero _ hc).1 h0
    rw [cm1_apply, Prod.mk.injEq, neg_eq_zero] at hx
    exact ⟨⟨x, LinearMap.mem_ker.2 hx.1⟩, Subtype.ext hx.2⟩
  have e := LinearMap.finrank_range_le φ
  rwa [LinearMap.range_eq_top.2 hφ, finrank_top] at e

end ConeRanks

section Assembly

variable {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 ℤ_[2]} {xd1 : Matrix X2 X1 ℤ_[2]} {xd2 : Matrix X3 X2 ℤ_[2]}
  {yd0 : Matrix Y1 Y0 ℤ_[2]} {yd1 : Matrix Y2 Y1 ℤ_[2]} {yd2 : Matrix Y3 Y2 ℤ_[2]}

theorem mq_injective {ι κ : Type} {A B : Matrix κ ι ℤ_[2]} (h : mq A = mq B) : A = B :=
  Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

/-- **`centralKummerDims_of_cone`.** PROVED. -/
theorem centralKummerDims_of_cone (D : ConeHEquiv ℤ_[2] Q xd0 xd1 xd2 yd0 yd1 yd2)
    (hq : LinearMap.ker (lin D.qd) = ⊥)
    (C : FourCx ℚ_[2] Y0 Y1 Y2 Y3)
    (hC0 : C.d0 = mq yd0) (hC1 : C.d1 = mq yd1) (hC2 : C.d2 = mq yd2)
    (K₀ : CochainComplex (ModuleCat ℚ_[2]) ℤ)
    (hfin : ∀ n, FiniteDimensional ℚ_[2] (K₀.homology n))
    (h0 : finrank ℚ_[2] (K₀.homology 0) = 0) (h1 : finrank ℚ_[2] (K₀.homology 1) = 1)
    (h2 : finrank ℚ_[2] (K₀.homology 2) = 1) (h3 : finrank ℚ_[2] (K₀.homology 3) = 0)
    (hx0 : finrank ℤ_[2] (LinearMap.ker (lin xd0)) = 0)
    (hx1 : finrank ℤ_[2] (HK (lin xd0) (lin xd1)) = 1)
    (hx2 : finrank ℤ_[2] (HK (lin xd1) (lin xd2)) = 1)
    (hx3 : finrank ℤ_[2] (HK (lin xd2) (0 : (X3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = 0) :
    CentralKummerDims C K₀ := by
  obtain ⟨d0, d1, d2, d10, d21⟩ := C
  simp only at hC0 hC1 hC2
  subst hC0 hC1 hC2
  have hy10 : yd1 * yd0 = 0 := mq_injective (by
    change (yd1 * yd0).map PadicInt.Coe.ringHom = (0 : Matrix Y2 Y0 ℤ_[2]).map PadicInt.Coe.ringHom
    rw [Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    exact d10)
  have hy21 : yd2 * yd1 = 0 := mq_injective (by
    change (yd2 * yd1).map PadicInt.Coe.ringHom = (0 : Matrix Y3 Y1 ℤ_[2]).map PadicInt.Coe.ringHom
    rw [Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    exact d21)
  obtain ⟨hr2, hr3⟩ := finrank_H23_eq D hq
  have hr1 := finrank_H1_eq D hq
  have hr0 := finrank_H0_le D
  refine ⟨h0, h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · have : FiniteDimensional ℚ_[2] (K₀.homology 0) := hfin 0
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    change finrank ℚ_[2] (K₀.homology 0) =
      finrank ℚ_[2] (LinearMap.ker (Matrix.toLin' (mq yd0)))
    rw [finrank_ker_mq, h0]
    change 0 = finrank ℤ_[2] (LinearMap.ker (lin yd0))
    omega
  · have : FiniteDimensional ℚ_[2] (K₀.homology 1) := hfin 1
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    change finrank ℚ_[2] (K₀.homology 1) =
      finrank ℚ_[2] (HK (Matrix.toLin' (mq yd0)) (Matrix.toLin' (mq yd1)))
    rw [finrank_HK_mq _ _ hy10, h1]
    change 1 = finrank ℤ_[2] (HK (lin yd0) (lin yd1))
    omega
  · have : FiniteDimensional ℚ_[2] (K₀.homology 2) := hfin 2
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    change finrank ℚ_[2] (K₀.homology 2) =
      finrank ℚ_[2] (HK (Matrix.toLin' (mq yd1)) (Matrix.toLin' (mq yd2)))
    rw [finrank_HK_mq _ _ hy21, h2]
    change 1 = finrank ℤ_[2] (HK (lin yd1) (lin yd2))
    omega
  · have : FiniteDimensional ℚ_[2] (K₀.homology 3) := hfin 3
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    change finrank ℚ_[2] (K₀.homology 3) =
      finrank ℚ_[2] ((Y3 → ℚ_[2]) ⧸ LinearMap.range (Matrix.toLin' (mq yd2)))
    rw [finrank_HK_zero_mq (Z := Fin 0 → ℤ_[2]), h3]
    change 0 = finrank ℤ_[2] (HK (lin yd2) (0 : (Y3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])))
    omega

end Assembly

end ZInQ.Contrib.CentralQ
