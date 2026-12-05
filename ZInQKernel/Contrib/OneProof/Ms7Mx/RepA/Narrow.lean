import ZInQKernel.Contrib.OneProof.Ms7Mx.RepA.Fields

/-!
# The `rep` inputs without `stagePin`, `hdiv` and `dim0`–`dim3`

Manuscript `diophantine_zq.tex`, base zero (tex 4330–4376, 3895–3986, 2914–2936, 5315–5353).

`Ms75Final.BaseZeroInputs4LAt` asks the triple `(cp, emb, κ)`, the stage pin `stagePin`, the division
towers `hdiv` and the dimensions `dim0`–`dim3` as fields. Here:

* `BaseZeroInputs4LAtP A … pin hdiv` (definition, data): the remaining fields `gross`, `kp`, `si`,
  `hjay`, at a GIVEN stage pin `pin : E2AnchorPinL A cp emb κ` and GIVEN division towers `hdiv`
  (both propositions, supplied by proofs);
* **`BaseZeroInputs4LAtP.toAt`** (definition): new ⇒ old, the dimensions from `kp`
  (`RepA.dim0_of_kp` … `dim3_of_kp`);
* **`BaseZeroInputs4LAt.toP`** (definition): old ⇒ new at every pin (the pin determines its triple,
  `RepA.E2AnchorPinL.triple_unique`), so nothing is asked beyond the old inputs;
* `BaseZeroInputs4LMxPA`, `SlotBaseZero9AtMxPA`, `BaseZeroLeafE9MxPA` (definitions, `Prop`): the
  leaf `Ms7Mx.MQ.BaseZeroLeafE9MxP` with these inputs, `hdiv` filled by `RepA.hdiv_union`, the pin
  universally quantified;
* `SlotPin`, `PackageSlotPin` (definitions, `Prop`): a stage pin exists at the address-`0` chain
  slots;
* **`BaseZeroLeafE9MxPA.toMxP`** (PROVED): new ⇒ old at a package with `PackageSlotPin`;
  **`BaseZeroLeafE9MxP.toMxPA`** (PROVED): old ⇒ new at every package.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.RepA

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.Ms2Heegner (GrossHeegnerOrbitOrientation InputsOver)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (baseZeroRealization)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect StageMapsInput StageInverseInput)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel)
open ZInQ.Contrib.OneProof.Ms7E9 (E2AnchorPinL majStagesL majPointL repPinL)
open ZInQ.Manuscript.RC.CoefModules
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The base-zero inputs at a given stage pin and given division towers** (tex 4330–4376,
3895–3986, 5315–5353): the fields `gross`, `kp`, `si`, `hjay` of `Ms75Final.BaseZeroInputs4LAt`,
with `stagePin := pin` and `hdiv := hdiv`. Kind: definition (data). -/
structure BaseZeroInputs4LAtP (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (S : Set (HeightOneSpectrum (𝓞 C.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))
    (sm : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageMapsInput A.Q C.K S hFull)
    {cp : CSTParam (Ecurve ℓ)} {emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    (pin : E2AnchorPinL A cp emb κ) (hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)) :
    Type 1 where
  /-- PRINT (UNREAD): Gross, *Heegner points on X₀(N)*, 1984, §1–§3 -/
  gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ
  /-- S1: the perfectness of `C_K` and its cohomology shape (tex 5261–5262, 5285–5312) -/
  kp : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    KummerPerfect S (curveOver ℓ C.K) hFull
  /-- S2: the homotopy inverses of the genuine composites (tex 5315–5353) -/
  si : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageInverseInput kp sm
  /-- the limit Kummer coordinates of the stages of the fixed orientation are a central cycle of
  class `e₁(c_K(P))` (tex 3961–3968) -/
  hjay : ∃ hc : toQ (ulimVec U (majStagesL hcomp hM pin gross).jay) ∈
      LinearMap.ker (centralFibreOf A.Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ : matH1 (centralFibreOf A.Q)) =
      (baseZeroRealization A.Q ‹_› C.K S hFull (repPinL A S hFull kp sm si).1).e1
        (ratKummer ‹_› C.K S hFull hdiv (majPointL hcomp pin))

variable {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
  {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}
  {sm : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageMapsInput A.Q C.K S hFull}

/-- **New ⇒ old** (definition): the triple and the pin from the parameters, `hdiv` from the
parameter, the dimensions from `kp`. -/
def BaseZeroInputs4LAtP.toAt {cp : CSTParam (Ecurve ℓ)}
    {emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    {pin : E2AnchorPinL A cp emb κ} {hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)}
    (M : BaseZeroInputs4LAtP A hcomp hM S hFull sm pin hdiv) :
    Ms75Final.BaseZeroInputs4LAt A hcomp hM S hFull sm where
  cp := cp
  emb := emb
  κ := κ
  stagePin := pin
  gross := M.gross
  hdiv := hdiv
  kp := M.kp
  si := M.si
  dim0 := dim0_of_kp _ M.kp
  dim1 := dim1_of_kp _ M.kp
  dim2 := dim2_of_kp _ M.kp
  dim3 := dim3_of_kp _ M.kp
  hjay := M.hjay

/-- **Old ⇒ new, at every pin** (definition): a pin determines its triple, so the old inputs give
the new ones at any pin and any division towers. -/
def BaseZeroInputs4LAt.toP (M : Ms75Final.BaseZeroInputs4LAt A hcomp hM S hFull sm)
    {cp : CSTParam (Ecurve ℓ)} {emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    (pin : E2AnchorPinL A cp emb κ) (hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)) :
    BaseZeroInputs4LAtP A hcomp hM S hFull sm pin hdiv := by
  obtain ⟨cp', emb', κ', pin', gross', hdiv', kp', si', -, -, -, -, hjay'⟩ := M
  obtain ⟨hcp, hemb, hκ⟩ := E2AnchorPinL.triple_unique pin' pin
  subst hcp hemb hκ
  exact ⟨gross', kp', si', hjay'⟩

end Slot

section Leaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The base-zero inputs at a chain slot without `stagePin`, `hdiv`, `dim0`–`dim3`**: as
`Ms7Mx.MQ.BaseZeroInputs4LMxP`, at every stage pin, with `hdiv := RepA.hdiv_union`. Kind:
definition (`Prop`). -/
def BaseZeroInputs4LMxPA (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) (hDT : Ms7Mx.MQ.DivTowersAll ℓ) : Prop :=
  ∀ hPk0 : Ms7Mx.E4.PkInStageSupport A.P A.Gs,
    ∀ (cp : CSTParam (Ecurve ℓ)) (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
      (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
      (pin : E2AnchorPinL A cp emb κ),
    Nonempty (BaseZeroInputs4LAtP A hcomp hM (A.P.Pk ∪ Set.range A.P.pl)
      (Ms7Mx.E4.fullTorsion_union A.P Set.subset_union_left (Ms7Mx.MQ.fullTorsion_Pk A hls hadm))
      (Ms7Mx.E4.smOfAddressUnionLS A hPk0 Set.subset_union_left (Ms7Mx.MQ.fullTorsion_Pk A hls hadm)
        (Ms7Mx.MQ.kummerUnramifiedGoodOdd_of_divTowersAll hDT
          (Ms7Mx.E4.fullTorsion_union A.P Set.subset_union_left
            (Ms7Mx.MQ.fullTorsion_Pk A hls hadm)))
        hls hadm)
      pin (hdiv_union A hls hadm))

/-- **New ⇒ old at a slot with a stage pin** (PROVED). -/
theorem BaseZeroInputs4LMxPA.toMxP {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
    {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ} {hDT : Ms7Mx.MQ.DivTowersAll ℓ}
    (hpin : ∃ (cp : CSTParam (Ecurve ℓ)) (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
      (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K),
      E2AnchorPinL A cp emb κ)
    (h : BaseZeroInputs4LMxPA A hcomp hM hls hadm hDT) :
    Ms7Mx.MQ.BaseZeroInputs4LMxP A hcomp hM hls hadm hDT := by
  intro hPk0
  obtain ⟨cp, emb, κ, pin⟩ := hpin
  obtain ⟨M⟩ := h hPk0 cp emb κ pin
  exact ⟨M.toAt⟩

/-- **Old ⇒ new** (PROVED): nothing is asked beyond the old inputs. -/
theorem BaseZeroInputs4LMxP.toMxPA {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
    {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ} {hDT : Ms7Mx.MQ.DivTowersAll ℓ}
    (h : Ms7Mx.MQ.BaseZeroInputs4LMxP A hcomp hM hls hadm hDT) :
    BaseZeroInputs4LMxPA A hcomp hM hls hadm hDT := by
  intro hPk0 cp emb κ pin
  obtain ⟨M⟩ := h hPk0
  exact ⟨BaseZeroInputs4LAt.toP M pin _⟩

end Leaf

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Base zero at a slot of the address `0`, without `stagePin`, `hdiv`, `dim0`–`dim3`**. Kind:
definition (`Prop`). -/
def SlotBaseZero9AtMxPA {C : TateCoef (Ecurve ℓ)} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (hcomp : CompanionFactSeven W.toRCData) (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ)
    (hDT : Ms7Mx.MQ.DivTowersAll ℓ) : AddrSlot C W.toRCData F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∀ hM : InputsOver W.toRCData.kfin Ψ, BaseZeroInputs4LMxPA A hcomp hM hls hadm hDT
  | .noChain N => Nonempty (BaseZeroSlotModel C N.L)

/-- **A stage pin exists at a slot of the address `0`**: at a chain slot, the stage data of its
package have base conductor `r_{t+1}` and one triple (the fields of `Ms7E9.E2AnchorPinL`); at a
no-chain slot, no condition. Stated over any `RCData`, so that retargeted slots are covered. Kind:
definition (`Prop`). -/
def SlotPin {D : RCData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} :
    AddrSlot C D F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∃ (cp : CSTParam (Ecurve ℓ)) (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
      (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K),
      ∀ t (h : t + 1 ∈ A.Gs), (A.I t h).d = Ψ.r (t + 1) ∧ (A.I t h).cp = cp ∧
        (A.I t h).emb = emb ∧ (A.I t h).κ = κ
  | .noChain _ => True

/-- **The base-zero leaf without `stagePin`, `hdiv`, `dim0`–`dim3`** (tex 4330–4376). Kind:
definition (`Prop`). -/
def BaseZeroLeafE9MxPA (pkg : GenuineSelmerPackageE W) (hcomp : CompanionFactSeven W.toRCData)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) (hDT : Ms7Mx.MQ.DivTowersAll ℓ) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9AtMxPA hcomp hls hadm hDT ((pkg.fam Co Ce F hF).addr 0)

/-- **A stage pin at the address-`0` slots of a package**. Kind: definition (`Prop`). -/
def PackageSlotPin (pkg : GenuineSelmerPackageE W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    SlotPin ((pkg.fam Co Ce F hF).addr 0)

theorem SlotBaseZero9AtMxPA.toMxP {C : TateCoef (Ecurve ℓ)} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : Ms7Mx.MQ.DivTowersAll ℓ} :
    ∀ {a : AddrSlot C W.toRCData F 0 Ψ U hU h28 hI}, SlotPin a →
      SlotBaseZero9AtMxPA hcomp hls hadm hDT a → Ms7Mx.MQ.SlotBaseZero9AtMxP hcomp hls hadm hDT a
  | .chain _ _, ⟨cp, emb, κ, hp⟩, h => fun hM => (h hM).toMxP
      ⟨cp, emb, κ, ⟨fun t ht => (hp t ht).1, fun t ht => (hp t ht).2.1,
        fun t ht => (hp t ht).2.2.1, fun t ht => (hp t ht).2.2.2⟩⟩
  | .noChain _, _, h => h

theorem SlotBaseZero9AtMxP.toMxPA {C : TateCoef (Ecurve ℓ)} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : Ms7Mx.MQ.DivTowersAll ℓ} :
    ∀ {a : AddrSlot C W.toRCData F 0 Ψ U hU h28 hI},
      Ms7Mx.MQ.SlotBaseZero9AtMxP hcomp hls hadm hDT a → SlotBaseZero9AtMxPA hcomp hls hadm hDT a
  | .chain _ _, h => fun hM => BaseZeroInputs4LMxP.toMxPA (h hM)
  | .noChain _, h => h

/-- **New ⇒ old** at a package whose address-`0` chain slots carry a stage pin (PROVED). -/
theorem BaseZeroLeafE9MxPA.toMxP {pkg : GenuineSelmerPackageE W}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : Ms7Mx.MQ.DivTowersAll ℓ} (hP : PackageSlotPin pkg)
    (h : BaseZeroLeafE9MxPA pkg hcomp hls hadm hDT) :
    Ms7Mx.MQ.BaseZeroLeafE9MxP pkg hcomp hls hadm hDT :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtMxPA.toMxP (hP Co Ce F hF) (h hSel hk Co Ce F hF)

/-- **Old ⇒ new** at every package (PROVED): the narrowed leaf asks nothing new. -/
theorem BaseZeroLeafE9MxP.toMxPA {pkg : GenuineSelmerPackageE W}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : Ms7Mx.MQ.DivTowersAll ℓ} (h : Ms7Mx.MQ.BaseZeroLeafE9MxP pkg hcomp hls hadm hDT) :
    BaseZeroLeafE9MxPA pkg hcomp hls hadm hDT :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtMxP.toMxPA (h hSel hk Co Ce F hF)

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.RepA
