import ZInQKernel.Contrib.OneProof.Ms7Mx.RepA.Narrow
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_MQ_RepP
import ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.ProducerNB

/-!
# The stage pin at the produced package

Manuscript `diophantine_zq.tex`, tex 2914–2921 (one choice of CM points and orientations: the base
conductor of the stage `t + 1` at the address `0` is the moving prime `r_{t+1}`; the
parametrization, the complex embedding and the identification of the algebraic closures are the
anchor's), tex 3912–3916.

The chain slots of the produced core `EMN.coreFamily6GNNB …` are `Ms4Repair.addrCoreOf I M cp emb κ …`
at the triple `(cp, emb, κ)` of `CCLIQ.cclAt ccl ℓ h hadm hcf` (the counted CCL data), whose stage
data are `Ms4Address.addrE2 I cp emb κ … t`: base conductor `thetaCond F x r_{t+1}` and the triple,
by `rfl`. At the address `0`, `Ms2Heegner.thetaCond_zero` gives `r_{t+1}`. Retargeting and
packaging keep the stage data.

* `CoreSlotPin`, `CoreFamilyPinNB` (definitions, `Prop`);
* **`slotPin_toSlot_retarget`** (PROVED): retargeting and packaging keep the pin;
* **`coreFamilyPin_coreMS77NNB`** (PROVED): the produced core `EMN.coreMS77NNB iwasawa K` of the
  tracked headline (edition FR) carries the pin at its address-`0` chain slots;
* **`slotPin_w6hAddrData_ofCore6RNB`**, **`packageSlotPin_ofCore6RNB`**,
  **`packageSlotPin_ofCoreMS77NNB`** (PROVED): the package of the address data built from a core
  with the pin carries it (`RepA.PackageSlotPin`), so `RepA.BaseZeroLeafE9MxPA.toMxP` applies there.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.RepA

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6NB)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam)

section Slots

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The stage pin at a core slot of the address `0`**: at a chain slot, the stage data of its
address core have base conductor `r_{t+1}` and one triple; at a no-chain slot, no condition. Kind:
definition (`Prop`). -/
def CoreSlotPin : CoreSlot C D F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∃ (cp : CSTParam (Ecurve ℓ)) (emb : PrintsArith.Qbar →ₐ[ℚ] ℂ)
      (κ : PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K),
      ∀ t (h : t + 1 ∈ A.Gs), (A.I t h).d = Ψ.r (t + 1) ∧ (A.I t h).cp = cp ∧
        (A.I t h).emb = emb ∧ (A.I t h).κ = κ
  | .noChain _ => True

/-- **Retargeting and packaging keep the pin** (`retarget` and `toPackage` keep the retained
stages and their stage data). Kind: PROVED. -/
theorem slotPin_toSlot_retarget (D' : RCData ℓ) :
    ∀ (s : CoreSlot C D F 0 Ψ U hU h28 hI), CoreSlotPin s → ∀ hp ht,
      SlotPin ((s.retarget D').toSlot hp ht)
  | .chain _ _, hs, _, _ => hs
  | .noChain _, _, _, _ => trivial

end Slots

section Produced

/-- **The stage pin at every address-`0` chain slot of a core family**. Kind: definition
(`Prop`). -/
def CoreFamilyPinNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : PrintsArith.CMjInteger}
    {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (core : CoreFamily6NB D₀ kSel serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) hcf F hFa hc,
    letI := Ms2Final.pkg2_elliptic hadm.1
    letI := Ms2Final.pkg2_full (Ms3Interface.postSupport3 D₀ kSel ℓ h 0)
      (Ms3Interface.postSupport3_six hadm.1)
    CoreSlotPin (core ℓ h hadm hcf F hFa hc 0)

/-- **The produced core of the tracked headline carries the pin** (`EMN.coreMS77NNB`): its
address-`0` chain slots come from `EMN.coreFamily6GNNB` and are `Ms4Repair.addrCoreOf I M cp emb κ …`
at the `cclAt` triple of `K.ccl`; the stage data are `addrE2 …`, with base conductor
`thetaCond F 0 r_{t+1} = r_{t+1}` (`Ms2Heegner.thetaCond_zero`). Kind: PROVED. -/
theorem coreFamilyPin_coreMS77NNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : PrintsArith.CMjInteger}
    {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
    {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreFamilyPinNB (Ms7Mx.EMN.coreMS77NNB iwasawa K) := by
  intro ℓ h hadm hcf F hFa hc
  unfold Ms7Mx.EMN.coreMS77NNB Ms7Mx.EMN.coreFamily6GNNB
  split
  · exact ⟨_, _, _, fun t _ =>
      ⟨ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero F _, rfl, rfl, rfl⟩⟩
  · trivial

section AddrLemma

open ZInQ ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain ZInQ.Contrib.OneProof.Ms7E6

/-- **The address data built from a core with the pin carry it** at the address `0` (PROVED). The
binders are those of `Ms7E6.w6hAddrData_ofCore6RNB`. -/
theorem slotPin_w6hAddrData_ofCore6RNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
    {iwasawa : IwasawaGenerators}
    (core : CoreFamily6NB D₀ kSel serre cmj milne iwasawa) (hcore : CoreFamilyPinNB core)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NB core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NB core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), CorePrimRegularAtNB core ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty → CoreUnitAtNB core ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    ∀ (Co Ce : ℤ) (F : Family)
      (hF : ((canonDataK D kSel ℓ h).withChoices h δ).FinalFamilyAt Co Ce F),
      SlotPin (w6hAddrData_ofCore6RNB core hDp hDt hadm hcf hP hε hodd hS2N companion hES
        Co Ce F hF 0) := by
  intro Co Ce F hF
  have := pkg2_elliptic hadm.1
  exact slotPin_toSlot_retarget _ _ (hcore ℓ h hadm hcf F hF.1 _) _ _

/-- **The pin at the package of the address data built from a core with the pin** (PROVED): the
families of `w6hPkgENB` carry the address data unchanged. -/
theorem packageSlotPin_ofCore6RNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
    {iwasawa : IwasawaGenerators}
    (core : CoreFamily6NB D₀ kSel serre cmj milne iwasawa) (hcore : CoreFamilyPinNB core)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NB core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NB core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), CorePrimRegularAtNB core ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty → CoreUnitAtNB core ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    PackageSlotPin (w6hPkgENB (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj
      hadm (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ)
      (w6hAddrData_ofCore6RNB core hDp hDt hadm hcf hP hε hodd hS2N companion hES)) :=
  fun Co Ce F hF =>
    slotPin_w6hAddrData_ofCore6RNB core hcore hDp hDt hadm hcf hP hε hodd hS2N companion hES
      Co Ce F hF

/-- **The pin at the produced package of the tracked headline** (PROVED): the package of the address
data built from `EMN.coreMS77NNB iwasawa K` (the binders of `MQ.packageSlotPk_ofCoreMS77NNB`). -/
theorem packageSlotPin_ofCoreMS77NNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
    {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NB (Ms7Mx.EMN.coreMS77NNB iwasawa K) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NB (Ms7Mx.EMN.coreMS77NNB iwasawa K) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), CorePrimRegularAtNB (Ms7Mx.EMN.coreMS77NNB iwasawa K) ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty →
        CoreUnitAtNB (Ms7Mx.EMN.coreMS77NNB iwasawa K) ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    PackageSlotPin (w6hPkgENB (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj
      hadm (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ)
      (w6hAddrData_ofCore6RNB (Ms7Mx.EMN.coreMS77NNB iwasawa K) hDp hDt hadm hcf hP hε hodd hS2N
        companion hES)) :=
  packageSlotPin_ofCore6RNB _ (coreFamilyPin_coreMS77NNB iwasawa K) hDp hDt hadm hcf hP hε hodd hS2N
    companion hES

end AddrLemma

end Produced

end ZInQ.Contrib.OneProof.Ms7Mx.RepA
