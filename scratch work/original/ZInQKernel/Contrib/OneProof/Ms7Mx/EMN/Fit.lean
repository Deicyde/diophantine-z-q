import ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.Producer

/-!
# The two core families at the addresses with no unused prime

`coreMS77N iwasawa K.toN` (the core family with the empty-support models PROVED on a set in the
ultrafilter) and `CCLIQ.coreMS77 iwasawa K` (the core family with the input `K.EM`) are built by
the same producer from the same guarded data, orientation and start pins; they differ only in the
step data at the addresses with an unused prime (there the new family uses the model data
restricted to the stages of the PROVED models, `coreMDN`, the old one `coreMDK` with the models
`K.EM` on all of its stages).

* **`coreMS77N_toN_of_empty`** (PROVED): at every address with no unused prime the two families
  agree.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EMN

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CoreInputsMS77G coreMS77 coreFamily6G)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
  {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **At an address with no unused prime the two core families agree** (PROVED): both are the
no-chain core of the start pins `K.pins` over the guarded data `K.ccl`. -/
theorem coreMS77N_toN_of_empty (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    coreMS77N iwasawa K.toN ℓ h hadm hcf F hFa hc x =
      coreMS77 iwasawa K ℓ h hadm hcf F hFa hc x := by
  have hU : ¬ (unusedAt F x).Nonempty := by
    rw [h0]
    exact Finset.not_nonempty_empty
  unfold coreMS77N coreMS77 coreFamily6GN coreFamily6G
  simp only [dite_eq_right hU]
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.EMN
