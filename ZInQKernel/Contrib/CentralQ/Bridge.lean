import ZInQKernel.Contrib.CentralQ.Dims
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Stagewise
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.FamilyBridge

/-!
# Rank 10 `central`, part (b): the `baseCx` bridge

* `centralD0_eq`: `ρ(d⁰)` of the step-0 model `baseCx` is the image in `ℚ₂` of the ultralimit of
  the `t = 0` stage differentials (the `d⁰` companion of main's `Ms2CentralFibre.centralD1_eq`,
  `centralD2_eq`, same proof);
* `mlim_reduce_eq`: the `U`-limit of the stage reductions of integral matrices is their
  ultralimit (from the central-fibre lane's `ulim_eq_ulimZ`);
* **`centralKummerDims_baseCx`**: the field `central` of `Ms6Final.EmptyChain.BaseZeroSlotModel`
  at the step-0 central fibre `fourMap rhoT (baseCx c hU f n hs)`, from an integral cone package
  whose central side is the ultralimit of the `t = 0` stage matrices (in either form).

Kinds: PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.CentralQ

open Matrix Filter Module
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.BaseZeroLimit
open ZInQ.Manuscript.RC.Limits (stageIdeal ulim ulimMat)
open ZInQ.Manuscript.RC.Rings (rhoT)
open ZInQ.Contrib.OneProof.GenuineSelmerB (fourMap baseCx toT CentralKummerDims)
open ZInQ.Contrib.OneProof.MsHeegnerStages (rhoT_toT)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv lin HK mlim ulim_eq_ulimZ)

section Bridge

variable {m0 m1 m2 : ℕ}

/-- **`ρ(d⁰)` of the step-0 model is the image of the ultralimit of the `t = 0` stage
differentials.** PROVED. -/
theorem centralD0_eq (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    (fourMap rhoT (baseCx c hU f n hs)).d0 =
      (ulimMat U (fun s => (c s).d0.map PowerSeries.constantCoeff)).map PadicInt.Coe.ringHom := by
  refine Matrix.ext fun a b => ?_
  have h1 : ulim U (fun s => PowerSeries.constantCoeff ((c s).d0 a b)) =
      PowerSeries.constantCoeff ((limitChain c U).d0 a b) :=
    ulim_constantCoeff U (fun s => (c s).d0 a b)
  change rhoT (toT ((limitChain c U).d0 a b)) =
    PadicInt.Coe.ringHom (ulim U (fun s => PowerSeries.constantCoeff ((c s).d0 a b)))
  rw [h1, rhoT_toT]
  rfl

/-- **The `U`-limit of the stage reductions is the ultralimit.** PROVED. -/
theorem mlim_reduce_eq {m n : Type} (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (A : ℕ → Matrix m n ℤ_[2]) :
    mlim U hU (fun s => (A s).map (PadicInt.toZModPow s)) = ulimMat U A := by
  funext i j
  exact (ulim_eq_ulimZ U hU (fun s => A s i j)).symm

end Bridge

section Central

variable {m0 m1 m2 : ℕ} {X0 X1 X2 X3 Q : Type}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Q]
  [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 ℤ_[2]} {xd1 : Matrix X2 X1 ℤ_[2]} {xd2 : Matrix X3 X2 ℤ_[2]}

/-- **The field `central` at the step-0 central fibre**, from an integral cone package whose
central side is the ultralimit of the `t = 0` stage matrices. PROVED. -/
theorem centralKummerDims_baseCx (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n)
    (D : ConeHEquiv ℤ_[2] Q xd0 xd1 xd2
      (ulimMat U (fun s => (c s).d0.map PowerSeries.constantCoeff))
      (ulimMat U (fun s => (c s).d1.map PowerSeries.constantCoeff))
      (ulimMat U (fun s => (c s).d2.map PowerSeries.constantCoeff)))
    (hq : LinearMap.ker (lin D.qd) = ⊥)
    (K₀ : CochainComplex (ModuleCat ℚ_[2]) ℤ)
    (hfin : ∀ n, FiniteDimensional ℚ_[2] (K₀.homology n))
    (h0 : finrank ℚ_[2] (K₀.homology 0) = 0) (h1 : finrank ℚ_[2] (K₀.homology 1) = 1)
    (h2 : finrank ℚ_[2] (K₀.homology 2) = 1) (h3 : finrank ℚ_[2] (K₀.homology 3) = 0)
    (hx0 : finrank ℤ_[2] (LinearMap.ker (lin xd0)) = 0)
    (hx1 : finrank ℤ_[2] (HK (lin xd0) (lin xd1)) = 1)
    (hx2 : finrank ℤ_[2] (HK (lin xd1) (lin xd2)) = 1)
    (hx3 : finrank ℤ_[2] (HK (lin xd2) (0 : (X3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = 0) :
    CentralKummerDims (fourMap rhoT (baseCx c hU f n hs)) K₀ :=
  centralKummerDims_of_cone D hq _ (centralD0_eq c hU f n hs)
    (ZInQ.Contrib.OneProof.Ms2CentralFibre.centralD1_eq c hU f n hs)
    (ZInQ.Contrib.OneProof.Ms2CentralFibre.centralD2_eq c hU f n hs)
    K₀ hfin h0 h1 h2 h3 hx0 hx1 hx2 hx3

/-- The same, with the central side in the central-fibre lane's form: the `U`-limit `mlim` of the stage
reductions of the `t = 0` stage matrices. PROVED. -/
theorem centralKummerDims_baseCx_mlim (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n)
    (D : ConeHEquiv ℤ_[2] Q xd0 xd1 xd2
      (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
    (hq : LinearMap.ker (lin D.qd) = ⊥)
    (K₀ : CochainComplex (ModuleCat ℚ_[2]) ℤ)
    (hfin : ∀ n, FiniteDimensional ℚ_[2] (K₀.homology n))
    (h0 : finrank ℚ_[2] (K₀.homology 0) = 0) (h1 : finrank ℚ_[2] (K₀.homology 1) = 1)
    (h2 : finrank ℚ_[2] (K₀.homology 2) = 1) (h3 : finrank ℚ_[2] (K₀.homology 3) = 0)
    (hx0 : finrank ℤ_[2] (LinearMap.ker (lin xd0)) = 0)
    (hx1 : finrank ℤ_[2] (HK (lin xd0) (lin xd1)) = 1)
    (hx2 : finrank ℤ_[2] (HK (lin xd1) (lin xd2)) = 1)
    (hx3 : finrank ℤ_[2] (HK (lin xd2) (0 : (X3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = 0) :
    CentralKummerDims (fourMap rhoT (baseCx c hU f n hs)) K₀ := by
  revert D
  rw [mlim_reduce_eq, mlim_reduce_eq, mlim_reduce_eq]
  intro D hq
  exact centralKummerDims_baseCx c hU f n hs D hq K₀ hfin h0 h1 h2 h3 hx0 hx1 hx2 hx3

end Central

end ZInQ.Contrib.CentralQ
