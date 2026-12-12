import ZInQKernel.Contrib.OneProof.Ms75Hjay.HjayField

/-!
# The field `hjay` at the chain slot

Manuscript `diophantine_zq.tex`, tex 3895–3986, 3951–3968, 4330–4376, 5315–5353.

At the chain slot of the address `0`, the stage comparisons of `Ms75Final.BaseZeroInputs4LMx` are
`Ms7Mx.E4.smOfAddressUnionLS`, which is definitionally `genuineStageMaps` at the support
`P_K ∪ (places of the chain)`. Hence the field `hjay` holds there for every inverse datum `si` and
every value of the other fields:

* **`hjay_smOfAddressUnionLS`** (PROVED): the field `hjay` at the exact type it has in
  `BaseZeroInputs4LAt A hcomp hM (P_K ∪ places) (fullTorsion_union …) (smOfAddressUnionLS …)`;
* `baseZeroInputs4LAt_ofFields` (definition): the inputs at the chain slot from every field other
  than `hjay`;
* `baseZeroInputs4LMx_of_fields` (PROVED): `BaseZeroInputs4LMx` from the remaining fields.

Kinds: definitions and PROVED. No new hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Hjay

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
open ZInQ.Contrib.OneProof.Ms7E9 (E2AnchorPinL majStagesL majPointL repPinL)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (smOfAddressUnionLS PkInStageSupport KummerUnramifiedGoodOdd
  fullTorsion_union)
open ZInQ.Contrib.OneProof.Ms75Final (BaseZeroInputs4LAt BaseZeroInputs4LMx)
open ZInQ.Manuscript.RC.CoefModules
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The field `hjay` at the chain slot, for every inverse datum** (tex 3895–3986, 3951–3968,
5315–5353): at the exact type of the field in `BaseZeroInputs4LAt` with the stage comparisons
`smOfAddressUnionLS`. PROVED. -/
theorem hjay_smOfAddressUnionLS (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hPk0 : PkInStageSupport A.P A.Gs)
    (hleaf : KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) (fullTorsion_union A.P hS' hFull'))
    (cp : CSTParam (Ecurve ℓ)) (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
    (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (stagePin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hdiv : GlobalDivisionTowers (A.P.Pk ∪ Set.range A.P.pl) (curveOver ℓ C.K))
    (kp : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      KummerPerfect (A.P.Pk ∪ Set.range A.P.pl) (curveOver ℓ C.K) (fullTorsion_union A.P hS' hFull'))
    (si : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageInverseInput kp (smOfAddressUnionLS A hPk0 hS' hFull' hleaf hls hadm)) :
    ∃ hc : toQ (ulimVec U (majStagesL hcomp hM stagePin gross).jay) ∈
        LinearMap.ker (centralFibreOf A.Q).d1.mulVecLin,
      (Submodule.Quotient.mk ⟨_, hc⟩ : matH1 (centralFibreOf A.Q)) =
        (baseZeroRealization A.Q ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
            (fullTorsion_union A.P hS' hFull')
            (repPinL A (A.P.Pk ∪ Set.range A.P.pl) (fullTorsion_union A.P hS' hFull') kp
              (smOfAddressUnionLS A hPk0 hS' hFull' hleaf hls hadm) si).1).e1
          (ratKummer ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl) (fullTorsion_union A.P hS' hFull') hdiv
            (majPointL hcomp stagePin)) :=
  hjay_genuine A hcomp hM _ _ _ _ _ cp emb κ stagePin gross hdiv kp si

/-- **The base-zero inputs at the chain slot from every field other than `hjay`.** Definition. -/
def baseZeroInputs4LAt_ofFields (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hPk0 : PkInStageSupport A.P A.Gs)
    (hleaf : KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) (fullTorsion_union A.P hS' hFull'))
    (cp : CSTParam (Ecurve ℓ)) (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
    (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (stagePin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hdiv : GlobalDivisionTowers (A.P.Pk ∪ Set.range A.P.pl) (curveOver ℓ C.K))
    (kp : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      KummerPerfect (A.P.Pk ∪ Set.range A.P.pl) (curveOver ℓ C.K) (fullTorsion_union A.P hS' hFull'))
    (si : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageInverseInput kp (smOfAddressUnionLS A hPk0 hS' hFull' hleaf hls hadm))
    (dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
      (fullTorsion_union A.P hS' hFull')).homology 0) = 0)
    (dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
      (fullTorsion_union A.P hS' hFull')).homology 1) = 1)
    (dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
      (fullTorsion_union A.P hS' hFull')).homology 2) = 1)
    (dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
      (fullTorsion_union A.P hS' hFull')).homology 3) = 0) :
    BaseZeroInputs4LAt A hcomp hM (A.P.Pk ∪ Set.range A.P.pl) (fullTorsion_union A.P hS' hFull')
      (smOfAddressUnionLS A hPk0 hS' hFull' hleaf hls hadm) where
  cp := cp
  emb := emb
  κ := κ
  stagePin := stagePin
  gross := gross
  hdiv := hdiv
  kp := kp
  si := si
  dim0 := dim0
  dim1 := dim1
  dim2 := dim2
  dim3 := dim3
  hjay := hjay_smOfAddressUnionLS A hcomp hM hls hadm hS' hFull' hPk0 hleaf cp emb κ stagePin gross
    hdiv kp si

/-- **`BaseZeroInputs4LMx` from every field other than `hjay`.** PROVED. -/
theorem baseZeroInputs4LMx_of_fields (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hPk0 : PkInStageSupport A.P A.Gs)
    (hleaf : KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) (fullTorsion_union A.P hS' hFull'))
    (cp : CSTParam (Ecurve ℓ)) (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
    (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (stagePin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hdiv : GlobalDivisionTowers (A.P.Pk ∪ Set.range A.P.pl) (curveOver ℓ C.K))
    (kp : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      KummerPerfect (A.P.Pk ∪ Set.range A.P.pl) (curveOver ℓ C.K) (fullTorsion_union A.P hS' hFull'))
    (si : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageInverseInput kp (smOfAddressUnionLS A hPk0 hS' hFull' hleaf hls hadm))
    (dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
      (fullTorsion_union A.P hS' hFull')).homology 0) = 0)
    (dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
      (fullTorsion_union A.P hS' hFull')).homology 1) = 1)
    (dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
      (fullTorsion_union A.P hS' hFull')).homology 2) = 1)
    (dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K (A.P.Pk ∪ Set.range A.P.pl)
      (fullTorsion_union A.P hS' hFull')).homology 3) = 0) :
    BaseZeroInputs4LMx A hcomp hM hls hadm :=
  ⟨S', hS', hFull', hPk0, hleaf, ⟨baseZeroInputs4LAt_ofFields A hcomp hM hls hadm hS' hFull' hPk0
    hleaf cp emb κ stagePin gross hdiv kp si dim0 dim1 dim2 dim3⟩⟩

end ZInQ.Contrib.OneProof.Ms75Hjay
