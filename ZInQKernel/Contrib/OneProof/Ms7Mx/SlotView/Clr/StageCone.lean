import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate17Chain
import ZInQKernel.Contrib.RC53Assist.NoetherianInjective.GenuineInjective

/-!
# (R5 · A) The stage cone of the clearing: the switches of the stage complexes

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5340–5353) and Lemma 9.7 (tex 5394–5420): relaxing a
graph place `p` of the moving character changes the stage complex by two rank-two singular disks.
In the tree this is the switch `stagedSw P s T p : stagedCx P s T ↪ stagedCx P s (insert p T)`
(a degreewise split inclusion) whose quotient retracts onto `twoSingCx Fr q z zi`.

* **`stageStep_retract`** (PROVED from counted inputs only: `MilneADT_I_2_8`,
  `IwasawaGenerators`, and `GenuineCochainsInjective` = `genuineCochainsInjective_proved`; no
  `TameCochainQuasiIso`, no `NekovarProp788ii`): at a positive stage, for the `i`-th step of the
  presentation and any support `T` not containing it, the quotient of the switch is a retract
  (`GRetract`) of the two singular disks of the step, with the leaf's Frobenius data at the stage.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (GRetract SplitInclusion)
open ZInQ.Manuscript.RC.Local (twoSingCx IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]

/-- **The stage cone of one step** (tex 5340–5353, 4176–4184): the quotient of the switch at the
`i`-th graph prime retracts onto the two singular disks with the leaf's Frobenius data at the stage.
PROVED from `MilneADT_I_2_8`, `IwasawaGenerators` and the proved `GenuineCochainsInjective`. -/
theorem stageStep_retract (h28 : Limits.MilneADT_I_2_8) (hI : IwasawaGenerators) {s : ℕ}
    (hs1 : 0 < s) (T : Finset P.ι) {i : ℕ} (hi : i < P.ps.length) (hT : P.pidx i ∉ T) :
    Nonempty (GRetract (stagedSw P s T (P.pidx i)).quotientCx
      (twoSingCx (((leafFrobΛ C Fam x P.ps).map (stageMk s)).Fr i) (P.ps.getD i 1)
        (((leafFrobΛ C Fam x P.ps).map (stageMk s)).z i)
        (((leafFrobΛ C Fam x P.ps).map (stageMk s)).zi i))) :=
  exists_suppSwitchRetractS_milne C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
    (P.place s) (famX P s s) (famEU P s s) h28 hI Local.genuineCochainsInjective_proved
    (exists_two_pow_smul_inflMod (P.hS s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s))
    T (P.pidx i) hT (P.ps.getD i 1)
    (by
      obtain ⟨hqQ, -⟩ := mem_unusedAt.mp (P.mem_unused hi)
      exact (P.hprime _ hqQ).1.odd_of_ne_two (P.hprime _ hqQ).2)
    _ _ _ (stagedFrob P hs1).f (stagedFrob P hs1).hf (stagedFrob P hs1).hbij
    (fun c => by
      cases c
      · exact (P.places s i hi).card.symm
      · exact (P.places s i hi).card'.symm)
    (fun j => famEU_i P s s j) ((stagedFrob P hs1).b₁ i) ((stagedFrob P hs1).hb₁ i hi)
    ((stagedFrob P hs1).b₂ i) ((stagedFrob P hs1).hb₂ i hi)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
