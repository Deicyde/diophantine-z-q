import ZInQKernel.Contrib.OneProof.R10Stages.ChainP0
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainD

/-!
# Rank 10, P₀: the start-state stage matrices and the package's stage matrices

At the chain address `0` the package's stage matrices carry chain-step data (`A.P.ps` lists `F.Q`),
so they are not the lifts of the start states; their `C_∅` blocks are. `cP0` is the lift on the good
stages (`cP0_spec`: the `hc` of the chain stage families) and the package's matrices elsewhere;
`cP0_d` (PROVED): its `C_∅` blocks are the package's; **`mlim_d_eq`** (PROVED): so are their limits.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.R10Stages.ChainP0 (goodSet)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (mlim)
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop E2ChainInputsS.neZero_d

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  (A : ZInQ.Contrib.OneProof.Ms4Final.AddrCore C D F 0 Ψ U hU h28 hI)
  (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)

open Classical in
/-- **The start-state stage matrices.** Definition. -/
def cP0 (s : ℕ) : ChainMat LamI A.pre.m0 A.pre.m1 A.pre.m2 :=
  if h : s ∈ goodSet A Pt then
    stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (A.pre.gs s h.1).st0)
  else A.pre.mats s

/-- On the good stages `cP0` is the lift of the start state. PROVED. -/
theorem cP0_spec (s : ℕ) (h : s ∈ goodSet A Pt) :
    cP0 A Pt s = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (A.pre.gs s h.1).st0) :=
  dite_eq_left h

/-- **The `C_∅` blocks of `cP0` are the package's.** PROVED. -/
theorem cP0_d (s : ℕ) : (cP0 A Pt s).d0 = (A.pre.mats s).d0 ∧
    (cP0 A Pt s).d1 = (A.pre.mats s).d1 ∧ (cP0 A Pt s).d2 = (A.pre.mats s).d2 := by
  by_cases h : s ∈ goodSet A Pt
  · rw [cP0, dite_eq_left h, StageChainsS.mats, stageMatsOn, dite_eq_left h.1]
    exact ⟨rfl, rfl, rfl⟩
  · rw [cP0, dite_eq_right h]
    exact ⟨rfl, rfl, rfl⟩

/-- **The limits of the `C_∅` blocks of `cP0` are the package's.** PROVED. -/
theorem mlim_d_eq :
    mlim U hU (fun s => ((cP0 A Pt s).d0.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)) =
      mlim U hU (fun s => ((A.pre.mats s).d0.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)) ∧
    mlim U hU (fun s => ((cP0 A Pt s).d1.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)) =
      mlim U hU (fun s => ((A.pre.mats s).d1.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)) ∧
    mlim U hU (fun s => ((cP0 A Pt s).d2.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)) =
      mlim U hU (fun s => ((A.pre.mats s).d2.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)) :=
  ⟨by simp only [(cP0_d A Pt _).1], by simp only [(cP0_d A Pt _).2.1],
    by simp only [(cP0_d A Pt _).2.2]⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ
