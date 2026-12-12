import ZInQKernel.Contrib.OneProof.Ms7Mx.RepA.Produced

/-!
# Non-vacuity of the RepA types

Rule 7 (non-vacuity): every type introduced or re-typed here is inhabited exactly when the type it
replaces is, and the new pin propositions are inhabited at the produced data.

* **`nv_inputsP_iff`** (PROVED): at any stage pin, `BaseZeroInputs4LAtP` is inhabited iff
  `Ms75Final.BaseZeroInputs4LAt` is;
* **`nv_leafPA_iff`** (PROVED): at a package with `PackageSlotPin`, the narrowed leaf holds iff
  `Ms7Mx.MQ.BaseZeroLeafE9MxP` does (so the narrowing neither strengthens nor weakens `rep`);
* **`nv_hdiv`** (PROVED): the `hdiv` field type is inhabited at every address package;
* **`nv_pin_coreMS77NNB`** (PROVED): `CoreFamilyPinNB` holds at the produced core of the tracked
  headline (`coreMS77NNB`);
* **`nv_finrank_one`** (PROVED): the base-change finrank lemma at the concrete module `ℤ₂`
  (finrank one on both sides);
* **`nv_finiteDimensional_baseChange`** (PROVED): the base-change finiteness step of
  `finiteDimensional_kummerK0_of_kp` at the concrete module `ℤ₂`;
* **`nv_slotPin_noChain`**, **`nv_coreSlotPin_noChain`** (PROVED): the pin propositions are
  inhabited at the no-chain slots.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.RepA

open Filter NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver)
open ZInQ.Contrib.OneProof.Ms3StageMaps (StageMapsInput)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam)
open Classical

/-- **The base-change finrank lemma at a concrete module** (PROVED): `ℚ₂ ⊗ ℤ₂` has `ℚ₂`-finrank
one. -/
theorem nv_finrank_one :
    Module.finrank ℚ_[2] ((ModuleCat.extendScalars PadicInt.Coe.ringHom).obj
      (ModuleCat.of ℤ_[2] ℤ_[2])) = 1 :=
  (finrank_extendScalars_padicInt _).trans (Module.finrank_self ℤ_[2])

/-- **Finite dimensionality after base change, at a concrete module** (PROVED): the step used by
`finiteDimensional_kummerK0_of_kp`, at the finitely generated `ℤ₂`-module `ℤ₂`. -/
theorem nv_finiteDimensional_baseChange :
    FiniteDimensional ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] ℤ_[2]) :=
  Module.Finite.base_change ℤ_[2] ℚ_[2] ℤ_[2]

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **`hdiv` is inhabited at every address package** (PROVED). -/
theorem nv_hdiv (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) :
    Nonempty (CalPoint.GlobalDivisionTowers (A.P.Pk ∪ Set.range A.P.pl) (curveOver ℓ C.K)) :=
  ⟨hdiv_union A hls hadm⟩

/-- **The narrowed inputs are inhabited iff the old ones are** (PROVED), at any pin and any
division towers. -/
theorem nv_inputsP_iff {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
    {S : Set (HeightOneSpectrum (𝓞 C.K))}
    {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}
    {sm : haveI := BaseZeroLeaf.isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageMapsInput A.Q C.K S hFull}
    {cp : CSTParam (Ecurve ℓ)} {emb : PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ : PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    (pin : Ms7E9.E2AnchorPinL A cp emb κ) (hdiv : CalPoint.GlobalDivisionTowers S (curveOver ℓ C.K)) :
    Nonempty (BaseZeroInputs4LAtP A hcomp hM S hFull sm pin hdiv) ↔
      Nonempty (Ms75Final.BaseZeroInputs4LAt A hcomp hM S hFull sm) :=
  ⟨fun ⟨M⟩ => ⟨M.toAt⟩, fun ⟨M⟩ => ⟨BaseZeroInputs4LAt.toP M pin hdiv⟩⟩

/-- **The pin propositions at the no-chain slots** (PROVED). -/
theorem nv_slotPin_noChain {D : RCData ℓ}
    (N : ZInQ.Contrib.OneProof.Ms5Final.EmptyChain.NoChainAddress C D F 0 U hU) :
    SlotPin (AddrSlot.noChain (Ψ := Ψ) (h28 := h28) (hI := hI) N) :=
  trivial

theorem nv_coreSlotPin_noChain {D : RCData ℓ}
    (N : ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.NoChainCore C F 0 U hU) :
    CoreSlotPin (CoreSlot.noChain (D := D) (Ψ := Ψ) (h28 := h28) (hI := hI) N) :=
  trivial

end Slot

section Leaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **At a package with the pin, the narrowed leaf is equivalent to the old one** (PROVED). -/
theorem nv_leafPA_iff {pkg : GenuineSelmerPackageE W}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : Ms7Mx.MQ.DivTowersAll ℓ} (hP : PackageSlotPin pkg) :
    BaseZeroLeafE9MxPA pkg hcomp hls hadm hDT ↔ Ms7Mx.MQ.BaseZeroLeafE9MxP pkg hcomp hls hadm hDT :=
  ⟨BaseZeroLeafE9MxPA.toMxP hP, BaseZeroLeafE9MxP.toMxPA⟩

end Leaf

/-- **The pin at the produced core of the tracked headline** `EMN.coreMS77NNB` (PROVED), for every
value of the headline's core inputs; with `RepA.packageSlotPin_ofCoreMS77NNB` and `nv_leafPA_iff`,
the narrowed `rep` leaf is equivalent to the headline's `rep` at the headline's package. -/
theorem nv_pin_coreMS77NNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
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
    CoreFamilyPinNB (Ms7Mx.EMN.coreMS77NNB iwasawa K) :=
  coreFamilyPin_coreMS77NNB iwasawa K

end ZInQ.Contrib.OneProof.Ms7Mx.RepA
