import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.BaseZeroS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ChainViewModelS8
import ZInQKernel.Contrib.OneProof.R10Stages.ChainP0

/-!
# Base zero over the S8 package: the counted base-zero input from view models

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with (4.5)
(tex 3895–3968); no chain when `U_x = ∅` (tex 4150).

The counted base-zero input of the S8 package (`BaseZeroLeafS8`, and the headline's `rep` leaf
`BaseZeroLeafE9MxPS8`) from view models: at a chain slot of the address `0`, a base-zero model at
the slot's own chain view (`S8.BaseZeroChainViewModel`, on the view's stage matrices); at the
no-chain slot, the view's model (`SlotView.BaseZeroViewModel`).

At a chain slot the base-zero text at the conductor-one anchor base point `anchorBasePoint hA`
(`BaseZeroTextAnchorS8` at the package's anchor data `pkg.anc`; `anchorBasePoint hA` is the trace to
`K` of the conductor-one Heegner point, `MsHeegnerStages.anchorBasePoint_spec`) is read from the
chain-view model through `S8.textAnchor_of_chainViewModel`. That text fills the core with the
one-dimensional model: `z` is the regular limit coordinate of the model
(`BaseZeroChainViewModel.exists_regular`), and **`ψ = 𝟙` and `cz = 1` are the trivial choices**
(the identity class map and the multiplication pairing), not the manuscript's orthogonal lift and
conjugate transport; they enter only the formal `m = 0` field `hu`. The text's `hprimId` is at
`W.toRCData`'s own coordinate `u_{prim,0}` (the chain view's own `hprim`), so no coordinate
transport is needed. The multiplier `L` of the retained boundaries (4.5) is the model's own field
`stages.L` (free, `L ≠ 0`).

* `text_of_viewModel`, `text_at_of_viewModel` (PROVED): the base-zero text from a view model;
* `ChainViewModels`, `NoChainViewModels` (definitions, `Prop`): the two slot inputs over an S8
  package;
* **`leafS8_of_models`**, `leafInputsText_of_models` (PROVED);
* `slotBaseZero9AtMxPS8_of_model`, `leafE9MxP_of_leafS8`, **`rep_of_models`**,
  **`rep_at_w6hPkgS8`** (PROVED): the headline's `rep` leaf;
* `unusedAt_eq_empty_of_Q_empty`, `isEmpty_chainView_of_Q_empty`, `addr_noChain_of_Q_empty`,
  `chainViewModels_of_Q_empty` (PROVED): at the empty family (`F.Q = ∅`) every slot of the address
  `0` is a no-chain slot, so only the view's model is read there;
* `exists_anchor_eq_of_hPt`, `anchorText_of_chainViewModel`, `chainView_of_model` (PROVED): a
  chain-view model at an address core's base point gives the text at a conductor-one anchor base
  point (the witness anchor `ChainP0.anchorAt` at a good stage; no orientation lemma).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8.Item4

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (DivTowersAll)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.Ms7Mx.S8
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

section Text

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite}

/-- **The base-zero text from a view model** (as in `BaseZeroLeafS8.toText`). PROVED. -/
theorem text_of_viewModel {V : View C D F 0 U hU} (M : BaseZeroViewModel C V)
    (hSel : SelmerCorankOneOverK ℓ D.kfin) : Nonempty (BaseZeroLeafModelText D F) := by
  obtain ⟨T⟩ := M.nonempty_text hSel
  exact ⟨⟨‹_›, C.K, M.P, M.heegner, T⟩⟩

/-- **The base-zero text at a fixed point `P₀` over `C.K` from a view model at `P₀`.** PROVED. -/
theorem text_at_of_viewModel {V : View C D F 0 U hU} {P₀ : (curveOver ℓ C.K).toAffine.Point}
    (M : BaseZeroViewModel C V) (hP : M.P = P₀) (hSel : SelmerCorankOneOverK ℓ D.kfin) :
    HeegnerDataSqrt (Ecurve ℓ) ‹_› (D.kfin : ℚ) C.K P₀ ∧ Nonempty (BaseZeroCoreText D F P₀) := by
  subst hP
  exact ⟨M.heegner, M.nonempty_text hSel⟩

end Text

section Leaves

variable {W : WData ℓ}

/-- **The chain-slot input over an S8 package**: under the rank hypotheses, at every final family
whose slot of the address `0` is the chain view `V`, a base-zero model at `V` whose point is the
base point `anchorBasePoint hA` of a conductor-one anchor at the package's anchor data `pkg.anc`.
Definition (`Prop`). -/
def ChainViewModels (pkg : PackageS8 W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      ∀ V : ChainView pkg.C W.toRCData F 0 (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU,
        (pkg.fam Co Ce F hF).addr 0 = .chain V →
          ∃ (M : BaseZeroChainViewModel pkg.C V)
            (Dh : ZInQ.Manuscript.RC.PrintsArith.HeegnerPointData (Ecurve ℓ))
            (hA : ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) pkg.C.K pkg.anc.1
              pkg.anc.2.1 pkg.anc.2.2 Dh),
            M.P = ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint hA

/-- **The no-chain input over an S8 package**: under the rank hypotheses, at every final family
whose slot of the address `0` is the no-chain view `V`, the view's model. Definition (`Prop`). -/
def NoChainViewModels (pkg : PackageS8 W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      ∀ V : View pkg.C W.toRCData F 0 (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU,
        (pkg.fam Co Ce F hF).addr 0 = .noChain V → Nonempty (BaseZeroViewModel pkg.C V)

/-- **The counted base-zero input from the slot inputs** (tex 4330–4376). PROVED. -/
theorem leafS8_of_models {pkg : PackageS8 W} (hch : ChainViewModels pkg)
    (hnc : NoChainViewModels pkg) : BaseZeroLeafS8 pkg := by
  intro hSel hk Co Ce F hF
  match h : (pkg.fam Co Ce F hF).addr 0 with
  | .chain V =>
    obtain ⟨M, _, hA, hP⟩ := hch hSel hk Co Ce F hF V h
    exact textAnchor_of_chainViewModel M hSel hA hP
  | .noChain V => exact hnc hSel hk Co Ce F hF V h

/-- **The current leaf from the slot inputs.** PROVED. -/
theorem leafInputsText_of_models {pkg : PackageS8 W} (hch : ChainViewModels pkg)
    (hnc : NoChainViewModels pkg) : BaseZeroLeafInputsText W.toRCData :=
  (leafS8_of_models hch hnc).toText

/-- The base-zero model at a phase-2 slot of the address `0` gives the slot leaf with the witnesses
fixed. PROVED. -/
theorem slotBaseZero9AtMxPS8_of_model {C : TateCoef (Ecurve ℓ)} {F : Family} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {hcomp : CompanionFactSeven W.toRCData}
    {hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3} {hadm : Adm ℓ} {hDT : DivTowersAll ℓ}
    {an : AncS8 C} :
    ∀ {a : AddrSlotV2 C W.toRCData F 0 U hU}, BaseZeroModelAtS8 an a →
      SlotBaseZero9AtMxPS8 hcomp hls hadm hDT an a
  | .chain _, h => h
  | .noChain _, h => h

/-- **The counted base-zero input gives the `rep` leaf.** PROVED. -/
theorem leafE9MxP_of_leafS8 {pkg : PackageS8 W} (h : BaseZeroLeafS8 pkg)
    (hcomp : CompanionFactSeven W.toRCData) (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3)
    (hadm : Adm ℓ) (hDT : DivTowersAll ℓ) : BaseZeroLeafE9MxPS8 pkg hcomp hls hadm hDT :=
  fun hSel hk Co Ce F hF => slotBaseZero9AtMxPS8_of_model (h hSel hk Co Ce F hF)

/-- **The `rep` leaf from the slot inputs.** PROVED. -/
theorem rep_of_models {pkg : PackageS8 W} (hch : ChainViewModels pkg)
    (hnc : NoChainViewModels pkg) (hcomp : CompanionFactSeven W.toRCData)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) (hDT : DivTowersAll ℓ) :
    BaseZeroLeafE9MxPS8 pkg hcomp hls hadm hDT :=
  leafE9MxP_of_leafS8 (leafS8_of_models hch hnc) hcomp hls hadm hDT

end Leaves

section Empty

/-- At a family with no primes, no address has an unused prime. PROVED. -/
theorem unusedAt_eq_empty_of_Q_empty {F : Family} (hQ : F.Q = ∅) (x : Addr F.b) :
    unusedAt F x = ∅ := by
  simp [unusedAt, hQ]

/-- At a family with no primes, there is no chain view. PROVED. -/
theorem isEmpty_chainView_of_Q_empty {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
    {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (hQ : F.Q = ∅) :
    IsEmpty (ChainView C D F x U hU) :=
  ⟨fun V => by
    have h := V.hne
    rw [unusedAt_eq_empty_of_Q_empty hQ x] at h
    exact Finset.not_nonempty_empty h⟩

/-- **At the empty family, every phase-2 slot is a no-chain slot.** PROVED. -/
theorem addr_noChain_of_Q_empty {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
    {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (hQ : F.Q = ∅)
    (a : AddrSlotV2 C D F x U hU) : ∃ V, a = .noChain V := by
  cases a with
  | chain V => exact ((isEmpty_chainView_of_Q_empty hQ).false V).elim
  | noChain V => exact ⟨V, rfl⟩

/-- **The chain-slot input holds vacuously when every final family is empty**: at the empty family
only the view's model is read. PROVED. -/
theorem chainViewModels_of_Q_empty {W : WData ℓ} (pkg : PackageS8 W)
    (hQ : ∀ Co Ce : ℤ, ∀ F : Family, W.toRCData.FinalFamilyAt Co Ce F → F.Q = ∅) :
    ChainViewModels pkg :=
  fun _ _ Co Ce F hF V _ => ((isEmpty_chainView_of_Q_empty (hQ Co Ce F hF)).false V).elim

end Empty

section Anchor

/-! ### The base-zero text at a conductor-one anchor point (the re-typed S8 chain binder)

The re-typed S8 chain binder asks for the text at `anchorBasePoint hA` for some conductor-one
anchor `hA : FullAnchor (Ecurve ℓ) C.K cp emb κ D` at the headline's parametrization
`(cp, emb, κ)`: the trace to `K` of the conductor-one Heegner point. A chain-view model whose point
is a rank-10 address core's base point `Pt` (a2's `hPt`) gives it, with the witness anchor
`ChainP0.anchorAt` at a good stage of `hPt` (no orientation lemma). -/

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite}

/-- **A base point of an address core along `U` is the base point of one of its anchors at the
parametrization `(cp, emb, κ)`**: at a good stage of `hPt`, the anchor `ChainP0.anchorAt` (no
orientation lemma). PROVED. -/
theorem exists_anchor_eq_of_hPt {D' : RCData ℓ} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8} {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
    (A : ZInQ.Contrib.OneProof.Ms4Final.AddrCore C D' F 0 Ψ U hU h28 hI)
    (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
    (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
    (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (hcp : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).cp = cp)
    (hemb : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).emb = emb)
    (hκ : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).κ = κ) (hpos : ∀ s ∈ A.Gs, 0 < s)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    (hPt : ∀ᶠ s in (U : Filter ℕ), ∀ t (hs : t + 1 ∈ A.Gs), t + 1 = s →
      ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint (A.I t hs).anchor = Pt) :
    ∃ (Dh : ZInQ.Manuscript.RC.PrintsArith.HeegnerPointData (Ecurve ℓ))
      (hA : ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ Dh),
      ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint hA = Pt := by
  obtain ⟨s, hsG, hsP⟩ := (A.hG.and hPt).exists
  obtain ⟨t, rfl⟩ : ∃ t, t + 1 = s := ⟨s - 1, Nat.succ_pred_eq_of_pos (hpos s hsG)⟩
  refine ⟨_, ZInQ.Contrib.OneProof.R10Stages.ChainP0.anchorAt A cp emb κ hcp hemb hκ t hsG, ?_⟩
  rw [← ZInQ.Contrib.OneProof.Ms3Coherence.anchorBasePoint_congr (hcp t hsG) (hemb t hsG)
    (hκ t hsG) (A.I t hsG).anchor
    (ZInQ.Contrib.OneProof.R10Stages.ChainP0.anchorAt A cp emb κ hcp hemb hκ t hsG)]
  exact hsP t hsG rfl

/-- **The base-zero text at a conductor-one anchor point from a chain-view model at an address
core's base point** (the re-typed S8 chain binder): `S8.textAnchor_of_chainViewModel` for the
witness anchor of `exists_anchor_eq_of_hPt` (`ψ = 𝟙`, `cz = 1`, the trivial choices). PROVED. -/
theorem anchorText_of_chainViewModel {V : ChainView C D F 0 U hU}
    (M : BaseZeroChainViewModel C V) {D' : RCData ℓ} {U' : Ultrafilter ℕ}
    {hU' : (U' : Filter ℕ) ≤ cofinite} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8} {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
    (A : ZInQ.Contrib.OneProof.Ms4Final.AddrCore C D' F 0 Ψ U' hU' h28 hI)
    (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
    (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
    (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (hcp : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).cp = cp)
    (hemb : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).emb = emb)
    (hκ : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).κ = κ) (hpos : ∀ s ∈ A.Gs, 0 < s)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    (hPt : ∀ᶠ s in (U' : Filter ℕ), ∀ t (hs : t + 1 ∈ A.Gs), t + 1 = s →
      ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint (A.I t hs).anchor = Pt)
    (hMP : M.P = Pt) (hSel : SelmerCorankOneOverK ℓ D.kfin) :
    BaseZeroTextAnchorS8 D F cp emb κ := by
  obtain ⟨Dh, hA, hAP⟩ := exists_anchor_eq_of_hPt A cp emb κ hcp hemb hκ hpos hPt
  exact textAnchor_of_chainViewModel M hSel hA (hMP.trans hAP.symm)

/-- **The chain-slot input at one chain slot from a chain-view model at an address core's base
point**: the existential of `ChainViewModels` at the package's anchor data, with the witness anchor
of `exists_anchor_eq_of_hPt`. PROVED. -/
theorem chainView_of_model {W : WData ℓ} (pkg : PackageS8 W) {F : Family}
    {V : ChainView pkg.C W.toRCData F 0 U hU} (M : BaseZeroChainViewModel pkg.C V)
    {D' : RCData ℓ} {U' : Ultrafilter ℕ} {hU' : (U' : Filter ℕ) ≤ cofinite}
    {Ψ : GenuineFamilyMovingCharacter pkg.C.K ℓ F.Q}
    {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8} {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
    (A : ZInQ.Contrib.OneProof.Ms4Final.AddrCore pkg.C D' F 0 Ψ U' hU' h28 hI)
    (hcp : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).cp = pkg.anc.1)
    (hemb : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).emb = pkg.anc.2.1)
    (hκ : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).κ = pkg.anc.2.2) (hpos : ∀ s ∈ A.Gs, 0 < s)
    {Pt : ((Ecurve ℓ).baseChange pkg.C.K).toAffine.Point}
    (hPt : ∀ᶠ s in (U' : Filter ℕ), ∀ t (hs : t + 1 ∈ A.Gs), t + 1 = s →
      ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint (A.I t hs).anchor = Pt)
    (hMP : M.P = Pt) :
    ∃ (M : BaseZeroChainViewModel pkg.C V)
      (Dh : ZInQ.Manuscript.RC.PrintsArith.HeegnerPointData (Ecurve ℓ))
      (hA : ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) pkg.C.K pkg.anc.1
        pkg.anc.2.1 pkg.anc.2.2 Dh),
      M.P = ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint hA := by
  obtain ⟨Dh, hA, hAP⟩ := exists_anchor_eq_of_hPt A _ _ _ hcp hemb hκ hpos hPt
  exact ⟨M, Dh, hA, hMP.trans hAP.symm⟩

/-- **The headline's `rep` binder at the companion package of address data** (the conclusion is
`rep`'s type at `pkg := w6hPkgS8 … addr`, the package's anchor data `addr.anc`). PROVED. -/
theorem rep_at_w6hPkgS8 {W : WData ℓ} {hcomp : CompanionFactSeven W.toRCData} {hS2N hS hcm hℓ hT}
    {h28 hI} {S : Set (HeightOneSpectrum (NumberField.RingOfIntegers
      ↥(ZInQ.Manuscript.RC.TateWiring.quadField
        (ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar W.toRCData.kfin))))}
    [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion
      ↥(ZInQ.Manuscript.RC.TateWiring.quadField
        (ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(ZInQ.Manuscript.RC.TateWiring.quadField
        (ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar W.toRCData.kfin)))]
    {addr : W6hAddrDataS8 W hcomp hS2N hS hcm hℓ hT h28 hI S}
    (hch : ChainViewModels (w6hPkgS8 hcomp hS2N hS hcm hℓ hT h28 hI S addr))
    (hnc : NoChainViewModels (w6hPkgS8 hcomp hS2N hS hcm hℓ hT h28 hI S addr))
    (hcomp' : CompanionFactSeven W.toRCData) (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3)
    (hadm : Adm ℓ) (hDT : DivTowersAll ℓ) :
    BaseZeroLeafE9MxPS8 (w6hPkgS8 hcomp hS2N hS hcm hℓ hT h28 hI S addr) hcomp' hls hadm hDT :=
  rep_of_models hch hnc hcomp' hls hadm hDT

end Anchor

end ZInQ.Contrib.OneProof.Ms7Mx.S8.Item4
