import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StageP
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainD
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.MovingDisk

/-!
# Rank 10, Phase 2: the no-chain `ℤ₂` cone package `D` with its disk condition

At the retained stages `s ∈ Gs` (a `U`-large set of positive stages) of a no-chain presentation
`N` with retained models `st s` lifted by the stage matrices `c s`, the stage cone packages of the
no-chain stage maps (`stageP`) assemble into the `ℤ₂` package `D` whose `Y` side is the `U`-limit of
the reductions of the constant coefficients of `c s` (`noChainD`), and the moving characters's trace
bound gives its disk condition (`noChainD_hq`, `det_twoPlaceBlock_movFr`, `not_dvd_moving_det`).
**`exists_noChainD_hq`** is the pair `D`, `hq` that `central_of_kummerPerfect` consumes.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory Filter
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock Rz fib0)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Local
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ActualConj)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv lin mlim)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0)

attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 Ψ)
  {hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K) hFull)
  [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K)]

/-- **A stage cone package at every retained stage.** -/
theorem exists_stageP {s : ℕ} (hs : 0 < s) (hS : placesTwoN C.K ℓ ⊆ N.S₀ s) {m0 m1 m2 : ℕ}
    (st : CMState m0 m1 m2 (cx0 N s) 0)
    (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K) (hSfin : (placesTwoN C.K ℓ).Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS' : (N.S₀ s).Finite)
    (w wb : Places C.K (N.S₀ s)) (hw : w.1 ∉ placesTwoN C.K ℓ) (hwb : wb.1 ∉ placesTwoN C.K ℓ)
    (hpair : ∀ q : NewPlaces C.K (placesTwoN C.K ℓ) (N.S₀ s), q.1 = w.1 ∨ q.1 = wb.1)
    (hne : w.1 ≠ wb.1) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (Cc : ActualConj C.K (placesTwoN C.K ℓ)) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hfix : FrobQFixes C r) (hpl : SplitPair Cc.κ r w.1 wb.1) :
    ∃ P : ConeHEquiv (Rz s) (Fin 2 ⊕ Fin 2)
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      (fibBlock st).d0 (fibBlock st).d1 (fibBlock st).d2,
      P.qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock
        (movFr C s (fib0 s) r) (r : Rz s) 1 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  classical
  let _ : TopologicalSpace (Rz (n + 1)) := ⊥
  have : DiscreteTopology (Rz (n + 1)) := ⟨rfl⟩
  have : Fintype (Places C.K (N.S₀ (n + 1))) := hS'.fintype
  have := ZInQ.Contrib.OneProof.Ms3StageInverse.injective_rz (n + 1)
  have : Finite (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1)) :=
    finite_levMod _ (n + 1)
  have : Module.Free (Rz (n + 1))
      (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1)) :=
    movM_free C (n + 1) (fib0 (n + 1))
  exact (stageP N hP n hS st h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc hr hr2 hfix
    hpl).imp fun _ h => h.1

/-- **The no-chain `ℤ₂` cone package with its disk condition** (the `D`, `hq` of
`central_of_kummerPerfect`). -/
theorem exists_noChainD_hq (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2) {Gs : Set ℕ} (hG : Gs ∈ U)
    (hpos : ∀ s ∈ Gs, 0 < s) (st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (cx0 N s) 0)
    (hc : ∀ s (h : s ∈ Gs), c s = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (st s h)))
    (hS : ∀ s, placesTwoN C.K ℓ ⊆ N.S₀ s)
    (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K) (hSfin : (placesTwoN C.K ℓ).Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS' : ∀ s, (N.S₀ s).Finite)
    (w wb : ∀ s, Places C.K (N.S₀ s)) (hw : ∀ s, (w s).1 ∉ placesTwoN C.K ℓ)
    (hwb : ∀ s, (wb s).1 ∉ placesTwoN C.K ℓ)
    (hpair : ∀ s (q : NewPlaces C.K (placesTwoN C.K ℓ) (N.S₀ s)), q.1 = (w s).1 ∨ q.1 = (wb s).1)
    (hne : ∀ s, (w s).1 ≠ (wb s).1) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (Cc : ActualConj C.K (placesTwoN C.K ℓ)) (r : ℕ → ℕ) (hr : ∀ s, (r s).Prime)
    (hr2 : ∀ s, r s ≠ 2) (hfix : ∀ s, FrobQFixes C (r s))
    (hpl : ∀ s, SplitPair Cc.κ (r s) (w s).1 (wb s).1)
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (hgood : ∀ s, ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (r s)) {cE : ℕ}
    (hb : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (r s)) :
    ∃ Dc : ConeHEquiv ℤ_[2] (Fin 2 ⊕ Fin 2) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d0
      (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d1
      (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d2
      (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))),
      LinearMap.ker (lin Dc.qd) = ⊥ := by
  classical
  have hex := fun s (h : s ∈ Gs) => exists_stageP N hP (hpos s h) (hS s) (st s h) h788 hcm hSfin
    habove (hS' s) (w s) (wb s) (hw s) (hwb s) (hpair s) (hne s) h28 hI Cc (hr s) (hr2 s) (hfix s)
    (hpl s)
  refine ⟨noChainD U hU _ c hG st hc (fun s h => Classical.choose (hex s h)),
    noChainD_hq U hU _ c hG st hc (fun s h => Classical.choose (hex s h))
      (fun s => ((r s : ℤ) * ((r s : ℤ) + 1 - (Ecurve ℓ).LFunction (r s))) ^ 2) (2 * cE + 1)
      (fun s h => ?_) (Filter.Eventually.of_forall fun s =>
        not_dvd_moving_det (hr s) (hr2 s) (hb s))⟩
  rw [Classical.choose_spec (hex s h)]
  exact det_twoPlaceBlock_movFr C s (fib0 s) hT (hr s) (hr2 s) (hgood s)

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
