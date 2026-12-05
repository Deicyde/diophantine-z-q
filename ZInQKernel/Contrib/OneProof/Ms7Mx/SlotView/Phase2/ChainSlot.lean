import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainProducer
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagedTau

/-!
# SV2: the faithful chain slot (S8 item B4)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3837–3872, C3 tex 3843–3848), Lemma `ex:arith-common-coordinate` (tex 4142–4194).

The chain slot is built from the tied core `T.toCore` of a C3-tied start pin (its start functional is
the pin's, `ChainCoreT.toCore_start_lam`); the class carrier `ChainCoreV.ofAddrCoreZ` (zero start
functional) is never a slot.

* `chainSlotOf T`, `chainViewOf T hp ht`, `chainAddrSlotOf T hp ht` (definitions): the slot, view
  and address slot of a tied core; `chainSlotOf_lam` (PROVED, `rfl`: G-hPc-1), `chainSlotOf_uP`,
  `chainAddrSlotOf_uPrim` (`rfl`), `chainAddrSlotOf_uPrim_isTExpansion` (PROVED);
* **`TiedChainSlot`** (data): at a chain address with slot inputs `J`, the C3-tied pin for a2's
  `tauSelS` and the class `chainZ A L` of the address core `A`, a tied core with that class, bundled
  with `A` (the slot is built from `A` by construction); `TiedChainSlot.slot`,
  **`exists_tiedChainSlot`** (PROVED: `exists_chainCoreT_C3` repackaged), `TiedChainSlot.lam`
  (G-hPc-1); the class tie is the field `TiedChainSlot.hz`.

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms4Address (PresentationInputs ModelData ChainGap)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel)
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (chainTextInputsOf tauSelS cSS_closed OldPlaceS eAtS
  LocPlaceUS LocPlaceTS)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

namespace SV2Chain

/-! ### The slot of a tied core -/

section Slot

variable {I : ChainTextInputs C D F x G} {Pc : ChainStartFT I}

/-- **The faithful chain slot**: the core slot of the tied core (start functional = the pin's).
Definition. -/
def chainSlotOf (T : ChainCoreT I Pc) : CoreSlotV2 C D F x G famU famU_le :=
  .chain T.toCore

/-- **G-hPc-1**: the slot's start functional is the C3-tied pin's. PROVED (`rfl`). -/
theorem chainSlotOf_lam (T : ChainCoreT I Pc) : T.toCore.start.lam.lam = Pc.pin.lam.lam :=
  T.toCore_start_lam

/-- The slot's primitive limit coordinate is the tied core's. PROVED (`rfl`). -/
theorem chainSlotOf_uP (T : ChainCoreT I Pc) : (chainSlotOf T).uP = T.toCore.uP := rfl

/-- **The chain view of the tied core.** Definition. -/
def chainViewOf (T : ChainCoreT I Pc) (hp : IsTExpansion T.toCore.uP (D.uPrim F x))
    (ht : IsTExpansion T.toCore.uT (D.uTilde F x)) : ChainView C D F x famU famU_le :=
  T.toCore.toView hp ht

/-- **The address slot of the tied core.** Definition. -/
def chainAddrSlotOf (T : ChainCoreT I Pc) (hp : IsTExpansion T.toCore.uP (D.uPrim F x))
    (ht : IsTExpansion T.toCore.uT (D.uTilde F x)) : AddrSlotV2 C D F x famU famU_le :=
  (chainSlotOf T).toSlot hp ht

/-- Its primitive coordinate is the tied core's. PROVED (`rfl`). -/
theorem chainAddrSlotOf_uPrim (T : ChainCoreT I Pc) (hp : IsTExpansion T.toCore.uP (D.uPrim F x))
    (ht : IsTExpansion T.toCore.uT (D.uTilde F x)) :
    (chainAddrSlotOf T hp ht).uPrim = T.toCore.uP := rfl

/-- Its primitive coordinate has `t`-expansion `u_{prim,x}` (as at every address slot). PROVED. -/
theorem chainAddrSlotOf_uPrim_isTExpansion (T : ChainCoreT I Pc)
    (hp : IsTExpansion T.toCore.uP (D.uPrim F x)) (ht : IsTExpansion T.toCore.uT (D.uTilde F x)) :
    IsTExpansion (chainAddrSlotOf T hp ht).uPrim (D.uPrim F x) :=
  AddrSlotV2.uPrim_isTExpansion _

end Slot

/-! ### The slot bundled with the address core -/

section Tied

variable (J : PresentationInputs (C := C) (D := D) (x := x) G) (M : ModelData J famU)
  (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
  (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
  (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
  (print : ZInQ.Manuscript.RC.PrintsArith.CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K
    (ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ))
  (hcf : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
  (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
  (gap : ChainGap J h28 hI M cp emb κ print hcf hrk)
  (e : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit)
  (L : ∀ s, StageRing s)

/-- **The faithful chain slot bundled with its address core** (S8 D2: the slot is built from the
address core `A := coreOf J …`): the C3-tied pin for a2's `tauSelS` and the class `chainZ A L`, a
tied core whose stage classes at `T = ∅` are that class. Definition (data). -/
structure TiedChainSlot [∀ s, DecidableEq (Places C.K ((chainTextInputsOf J).textPres.S₀ s))] :
    Type 1 where
  /-- the C3-tied start pin -/
  Pc : ChainStartFT (chainTextInputsOf J)
  /-- C3 for a2's transport and the chain class -/
  hC3 : Pc.C3Tie (tauSelS (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads)
    (chainZ (coreOf J M cp emb κ print hcf hrk gap e) L)
  /-- the tied core -/
  T : ChainCoreT (chainTextInputsOf J) Pc
  /-- its stage set is the address core's -/
  hG' : T.Gs = (coreOf J M cp emb κ print hcf hrk gap e).Gs
  /-- its stage classes at `T = ∅` are the chain class -/
  hz : ∀ s (h : s ∈ (coreOf J M cp emb κ print hcf hrk gap e).Gs),
    (T.cd s (hG' ▸ h)).st0.z = chainZ (coreOf J M cp emb κ print hcf hrk gap e) L s

variable {J M cp emb κ print hcf hrk gap e L}

/-- **The slot of a tied chain slot.** Definition. -/
abbrev TiedChainSlot.slot [∀ s, DecidableEq (Places C.K ((chainTextInputsOf J).textPres.S₀ s))]
    (Ds : TiedChainSlot J M cp emb κ print hcf hrk gap e L) :
    CoreSlotV2 C D F x G famU famU_le :=
  chainSlotOf Ds.T

/-- G-hPc-1 at the bundled slot. PROVED (`rfl`). -/
theorem TiedChainSlot.lam [∀ s, DecidableEq (Places C.K ((chainTextInputsOf J).textPres.S₀ s))]
    (Ds : TiedChainSlot J M cp emb κ print hcf hrk gap e L) :
    Ds.T.toCore.start.lam.lam = Ds.Pc.pin.lam.lam :=
  chainSlotOf_lam Ds.T

variable (J M cp emb κ print hcf hrk gap e L)

/-- **A tied chain slot exists** (`exists_chainCoreT_C3` at `τ := tauSelS`, `hc := cSS_closed` of
`chainZ_closed`), from the counted inputs and the pending upstream pieces. PROVED. -/
theorem exists_tiedChainSlot [∀ s, DecidableEq (Places C.K ((chainTextInputsOf J).textPres.S₀ s))]
    [∀ s, Fintype (Places C.K ((chainTextInputsOf J).textPres.S₀ s))]
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (OP : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → OldPlaceS (chainTextInputsOf J).textPres s' v)
    (B : ℕ) (hB : ∀ s', ∑ v, eAtS (OP s') v < B)
    (hDT : ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (famU : Filter ℕ),
      Nonempty (RModel mY.1 mY.2.1 mY.2.2
        (selCx (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.selDS (chainTextInputsOf J).textPres s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS (chainTextInputsOf J).textPres s))))
    (K : ℕ) (hK : ∀ s', Fintype.card (Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))) ≤ K)
    (datU : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → LocPlaceUS (chainTextInputsOf J).textPres s' v)
    (b : ℕ)
    (datT : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → LocPlaceTS (chainTextInputsOf J).textPres b s' v) :
    Nonempty (TiedChainSlot J M cp emb κ print hcf hrk gap e L) := by
  obtain ⟨Pc, hC3, T, hG', hz⟩ := exists_chainCoreT_C3 J M cp emb κ print hcf hrk gap e L hPT hGD
    hML (tauSelS (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads)
    (cSS_closed (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads _
      (chainZ_closed (coreOf J M cp emb κ print hcf hrk gap e) L))
    OP B hB hDT K hK datU b datT
  exact ⟨⟨Pc, hC3, T, hG', hz⟩⟩

end Tied

end SV2Chain

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
