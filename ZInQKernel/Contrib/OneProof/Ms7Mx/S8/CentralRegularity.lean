import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.SwitchCoreS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV

/-!
# Central regularity for the primitive coordinate

Lemma 8.11 and Proposition 9.6 (tex 4350–4369 and 4928–4934) use the dimensions of the
central cohomology to give a `t`-expansion. The calculation takes place in `Λ_(t)` and uses
the class functional's representative there. It applies before choosing a power-series pin.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Matrix Filter
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Uniform
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt)
open ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Manuscript.RC.BaseZeroAssembly (algebraMap_lambdaT_lambda)

local notation "tP" => Ideal.span {(PowerSeries.X : Lambda)}

/-- The series of an element regular at `(t)` has constant term equal to its residue. -/
theorem isTExpansion_exists_of_lambdaT (a : LambdaT) :
    ∃ U : PowerSeries ℚ_[2], IsTExpansion (ιF a) U ∧ PowerSeries.constantCoeff U = rhoT a := by
  obtain ⟨⟨num, den⟩, rfl⟩ := IsLocalization.mk'_surjective tP.primeCompl a
  have hconst (f : Lambda) : PowerSeries.constantCoeff (lamIncl f) = lambdaEvalZero f := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  have hden := isUnit_lambdaEvalZero_of_not_mem den
  have hden0 : (den : Lambda) ≠ 0 := by
    intro hz
    exact hden.ne_zero (by rw [hz, map_zero])
  have hunit : IsUnit (lamIncl (den : Lambda)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hconst]
    exact hden
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  have hseries : (lamIncl num * v) * lamIncl (den : Lambda) = lamIncl num := by
    rw [mul_assoc, mul_comm v, hv, mul_one]
  have hspec := IsLocalization.mk'_spec LambdaT num den
  refine ⟨lamIncl num * v, ⟨num, den, hden0, ?_, hseries⟩, ?_⟩
  · have hf := congrArg (algebraMap LambdaT (FractionRing Lambda)) hspec
    rwa [map_mul, algebraMap_lambdaT_lambda, algebraMap_lambdaT_lambda] at hf
  · have h1 := congrArg PowerSeries.constantCoeff hseries
    have h2 := congrArg rhoT hspec
    rw [map_mul, hconst, hconst] at h1
    rw [map_mul, rhoT_algebraMap, rhoT_algebraMap] at h2
    exact mul_right_cancel₀ hden.ne_zero (h1.trans h2.symm)

/-- The central ranks `(0,1,1,0)` give an expansion of the coordinate of the class start
using its representative at `(t)`. -/
theorem ClassStart.exists_tExpansion_of_centralRanks
    {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    {X : FourCx Lambda ι0 ι1 ι2 ι3} (S : ClassStart X)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit)
    (hcent : CentralRanks (fourMap rhoT (fcMap X (algebraMap Lambda LambdaT)))) :
    ∃ U, IsTExpansion (S.uprim σ) U := by
  obtain ⟨lamT, hrep⟩ := S.hrep tP height_span_X span_X_ne_span_two
  obtain ⟨a, ha, _⟩ := fourTerm_baseZero_core (F := FractionRing Lambda) rhoT
    rhoT_maximalIdeal rhoT_surjective (fcMap X (algebraMap Lambda LambdaT)) hcent
    (fcMap_hz X (algebraMap Lambda LambdaT) S.hz) hrep.1 σ
  have hι : toFracAt tP = algebraMap LambdaT (FractionRing Lambda) :=
    RingHom.ext fun b => (ιF_eq_toFracAt b).symm
  have hcoord : S.uprim σ = ιF a := by
    rw [← S.uprim_eq_rep σ tP hrep, uprimAt_eq_start]
    simpa only [hι] using ha
  obtain ⟨U, hU, _⟩ := isTExpansion_exists_of_lambdaT a
  exact ⟨U, hcoord.symm ▸ hU⟩

namespace CentralRegularity

open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.S8 (noChainXS8)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

/-- Central regularity for the primitive coordinate of the chain data. -/
theorem chain (V : ChainData C F x U hU)
    (hcent : CentralRanks (fourMap rhoT (fcMap V.X (algebraMap Lambda LambdaT)))) :
    ∃ P, IsTExpansion V.uPrim P := by
  rw [V.uPrim_eq_uprim (V.start.exists_genRep tP height_span_X span_X_ne_span_two)]
  exact V.start.exists_tExpansion_of_centralRanks (σV V.m0 V.m1 V.m2) hcent

/-- Central regularity for the primitive coordinate of the no-chain core. -/
theorem noChain (N : NoChainCoreV C F x U hU)
    (hcent : CentralRanks (fourMap rhoT (fcMap (noChainXS8 N) (algebraMap Lambda LambdaT)))) :
    ∃ P, IsTExpansion N.uP P :=
  N.start.exists_tExpansion_of_centralRanks (σV N.m0 N.m1 N.m2) hcent

end CentralRegularity

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
