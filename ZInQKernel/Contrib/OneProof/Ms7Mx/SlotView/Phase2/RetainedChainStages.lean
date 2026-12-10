import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainProducer

/-! Preserve the stage matrices and boundary witnesses alongside the C3-tied core, as required
by the retained boundary (4.5) at a chain address. -/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open ZInQ.Contrib.OneProof.Ms4Address (PresentationInputs ModelData ChainGap)
open ZInQ.Contrib.OneProof.Ms4Repair (addrCoreOf)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel ulimOn)
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (rxOfChain limCx limitChain_stageMatsOn_d0
  limitChain_stageMatsOn_d1 limitChain_stageMatsOn_d2 chainTextInputsOf)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

namespace SV2Chain

/-- **A tied core from class-level data with the pin's ranks** (as `chainCoreT_nonempty_of_core`,
keeping the stage classes). PROVED. -/
theorem exists_chainCoreT_mk_withStages {I : ChainTextInputs C D F x G} (Pc : ChainStartFT I)
    {m0 m1 m2 : ℕ} (hm : (m0, m1, m2) = Pc.pin.mX) [dec : ∀ s, DecidableEq (Places C.K (I.P.S₀ s))]
    (hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q) (Gs : Set ℕ)
    (hG : ∀ᶠ s in (famU : Filter ℕ), s ∈ Gs)
    (cd : ∀ s, s ∈ Gs → CMChainData (stagedCx I.P s) (stagedSw I.P s) m0 m1 m2 I.P.pidx
      I.P.ps.length)
    (bw : ∀ s i, ↑((stagedCx I.P s (insert (I.P.pidx i) (chainT I.P.pidx i))).X 0))
    (hclass : ∀ᶠ s in (famU : Filter ℕ), ClassHolds (zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s))
      (stageIdeal s) (leafFrobΛ C F x I.P.ps) I.P.ps.length)
    (Xc : FourCx Lambda (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2))
    (hXc : (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d0 = Xc.d0 ∧
      (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d1 = Xc.d1 ∧
      (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d2 = Xc.d2)
    (hX : HEq Xc Pc.pin.X) (r : Fin 4 → ℕ)
    (RM : ∀ s (_ : s ∈ Gs), RetainedModel (stagedCx I.P s (chainT I.P.pidx I.P.ps.length))
      (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (σB : (Fin (r 0) ⊕ Unit) ⊕ Fin (r 2) ≃ Fin (r 1) ⊕ Fin (r 3) ⊕ Unit) :
    ∃ T : ChainCoreT I Pc, ∃ hG' : T.Gs = Gs,
      (∀ s (h : s ∈ Gs), (T.cd s (hG' ▸ h)).st0.z = (cd s h).st0.z) ∧
      (∀ s (h : s ∈ Gs), HEq (T.cd s (hG' ▸ h)) (cd s h)) ∧ T.bw = bw ∧ T.r = r ∧
      HEq T.RM RM ∧ HEq T.σB σB := by
  have h0 : m0 = Pc.pin.mX.1 := congrArg Prod.fst hm
  have h1 : m1 = Pc.pin.mX.2.1 := congrArg (fun t => t.2.1) hm
  have h2 : m2 = Pc.pin.mX.2.2 := congrArg (fun t => t.2.2) hm
  subst h0 h1 h2
  have e := eq_of_heq hX
  exact ⟨{
      dec := dec
      hgood := hgood
      Gs := Gs
      hG := hG
      cd := cd
      bw := bw
      hclass := hclass
      hX0 := hXc.1.trans (congrArg FourCx.d0 e)
      hX1 := hXc.2.1.trans (congrArg FourCx.d1 e)
      hX2 := hXc.2.2.trans (congrArg FourCx.d2 e)
      r := r
      RM := RM
      σB := σB }, rfl, fun _ _ => rfl, fun _ _ => HEq.rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

section Pin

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

/-- **Rule 7 (relative), keeping the class**: a chain pin over `chainTextInputsOf J` with the
core's ranks whose limit model of `C_∅` is that of the core's retained models gives a tied core
whose stage classes at `T = ∅` are the chain class. PROVED. -/
theorem exists_chainCoreT_of_pin_withStages (Pc : ChainStartFT (chainTextInputsOf J)) (L : ∀ s, StageRing s)
    (hm : ((coreOf J M cp emb κ print hcf hrk gap e).pre.m0,
      (coreOf J M cp emb κ print hcf hrk gap e).pre.m1,
      (coreOf J M cp emb κ print hcf hrk gap e).pre.m2) = Pc.pin.mX)
    (hX : HEq Pc.pin.X (limCx famU famU_le (coreOf J M cp emb κ print hcf hrk gap e).Gs
      (chainRX (coreOf J M cp emb κ print hcf hrk gap e)))) :
    ∃ T : ChainCoreT (chainTextInputsOf J) Pc,
      ∃ hG' : T.Gs = (coreOf J M cp emb κ print hcf hrk gap e).Gs,
      (∀ s (h : s ∈ (coreOf J M cp emb κ print hcf hrk gap e).Gs),
        (T.cd s (hG' ▸ h)).st0.z = chainZ (coreOf J M cp emb κ print hcf hrk gap e) L s) ∧
      (∀ s (h : s ∈ (coreOf J M cp emb κ print hcf hrk gap e).Gs), HEq (T.cd s (hG' ▸ h))
        (scaleCD (L s) (addrCD (coreOf J M cp emb κ print hcf hrk gap e) s h))) ∧
      T.bw = (fun s i => L s • (coreOf J M cp emb κ print hcf hrk gap e).pre.bw s i) ∧
      T.r = (coreOf J M cp emb κ print hcf hrk gap e).r ∧
      HEq T.RM (coreOf J M cp emb κ print hcf hrk gap e).RM ∧
      HEq T.σB (coreOf J M cp emb κ print hcf hrk gap e).σB := by
  set A := coreOf J M cp emb κ print hcf hrk gap e with hA
  have hd := limitChain_scale_d A L
  obtain ⟨T, hG', hz, hcd, hbw, hr, hRM, hσ⟩ :=
    exists_chainCoreT_mk_withStages (dec := A.dec) Pc hm A.hgood A.Gs A.hG
    (fun s h => scaleCD (L s) (addrCD A s h)) (fun s i => L s • A.pre.bw s i)
    ((addrCD_hclass A).mono fun _ h => classHolds_scale A.Gs (addrCD A) A.pre.bw L h)
    (limCx famU famU_le A.Gs (chainRX A))
    ⟨hd.1.trans (limitChain_stageMatsOn_d0 famU famU_le A.pre.bw _),
      hd.2.1.trans (limitChain_stageMatsOn_d1 famU famU_le A.pre.bw _),
      hd.2.2.trans (limitChain_stageMatsOn_d2 famU famU_le A.pre.bw _)⟩
    hX.symm A.r A.RM A.σB
  exact ⟨T, hG', fun s h => (hz s h).trans (chainZ_of_mem A L h).symm, hcd, hbw, hr, hRM, hσ⟩

end Pin

section C3

open ZInQ.Contrib.OneProof.Ms7Mx.SPW
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (KHat OAt2)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (PoitouTateH2Tail)
open ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel (MilneLocalDualityPrintLevelwiseSign)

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

/-- **The C3-tied pin and the tied core at a chain address, with one model and one class**
(tex 3705–3722, 3837–3872, 3843–3848, 4142–4194): for the chain class `chainZ` of the address
core, a conjugation transport `τ` with cycle transports, the counted inputs and the pending
upstream pieces (S2-OP, S2-datT, R1-chain, assembler), there is a chain pin with `C3Tie τ z`
and a tied core whose stage classes at `T = ∅` are `z`. PROVED. -/
theorem exists_chainCoreT_C3_withStages (L : ∀ s, StageRing s)
    [∀ s, Fintype (Places C.K ((chainTextInputsOf J).textPres.S₀ s))]
    (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign)
    (τ : ∀ s, GHom (selCx (selES (chainTextInputsOf J).textPres s))
      (selCx (selTS (chainTextInputsOf J).textPres s)))
    (hc : ∀ s, (selCx (selTS (chainTextInputsOf J).textPres s)).d 1 2 rfl
      ((τ s).f 1 1 rfl (chainZ (coreOf J M cp emb κ print hcf hrk gap e) L s)) = 0)
    (OP : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → OldPlaceS (chainTextInputsOf J).textPres s' v)
    (B : ℕ) (hB : ∀ s', ∑ v, eAtS (OP s') v < B)
    (hDT : ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (famU : Filter ℕ),
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS (chainTextInputsOf J).textPres s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS (chainTextInputsOf J).textPres s))))
    (K : ℕ) (hK : ∀ s', Fintype.card (Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))) ≤ K)
    (datU : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → LocPlaceUS (chainTextInputsOf J).textPres s' v)
    (b : ℕ)
    (datT : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → LocPlaceTS (chainTextInputsOf J).textPres b s' v) :
    ∃ Pc : ChainStartFT (chainTextInputsOf J),
      Pc.C3Tie τ (chainZ (coreOf J M cp emb κ print hcf hrk gap e) L) ∧
      ∃ T : ChainCoreT (chainTextInputsOf J) Pc,
        ∃ hG' : T.Gs = (coreOf J M cp emb κ print hcf hrk gap e).Gs,
        Pc.pin.mX = ((coreOf J M cp emb κ print hcf hrk gap e).pre.m0,
          (coreOf J M cp emb κ print hcf hrk gap e).pre.m1,
          (coreOf J M cp emb κ print hcf hrk gap e).pre.m2) ∧
        HEq Pc.pin.X (limCx famU famU_le (coreOf J M cp emb κ print hcf hrk gap e).Gs
          (chainRX (coreOf J M cp emb κ print hcf hrk gap e))) ∧
        (∀ s (h : s ∈ (coreOf J M cp emb κ print hcf hrk gap e).Gs),
          (T.cd s (hG' ▸ h)).st0.z = chainZ (coreOf J M cp emb κ print hcf hrk gap e) L s) ∧
        (∀ s (h : s ∈ (coreOf J M cp emb κ print hcf hrk gap e).Gs), HEq (T.cd s (hG' ▸ h))
          (scaleCD (L s) (addrCD (coreOf J M cp emb κ print hcf hrk gap e) s h))) ∧
        T.bw = (fun s i => L s • (coreOf J M cp emb κ print hcf hrk gap e).pre.bw s i) ∧
        T.r = (coreOf J M cp emb κ print hcf hrk gap e).r ∧
        HEq T.RM (coreOf J M cp emb κ print hcf hrk gap e).RM ∧
        HEq T.σB (coreOf J M cp emb κ print hcf hrk gap e).σB := by
  obtain ⟨Pc, hC3, hm, hX⟩ := exists_chainStartFT_C3_mX (chainTextInputsOf J) hPT hGD hML τ
    (chainZ (coreOf J M cp emb κ print hcf hrk gap e) L) hc OP B hB
    (mX := ((coreOf J M cp emb κ print hcf hrk gap e).pre.m0,
      (coreOf J M cp emb κ print hcf hrk gap e).pre.m1,
      (coreOf J M cp emb κ print hcf hrk gap e).pre.m2))
    (coreOf J M cp emb κ print hcf hrk gap e).Gs (coreOf J M cp emb κ print hcf hrk gap e).hG
    (chainRX (coreOf J M cp emb κ print hcf hrk gap e)) hDT K hK datU b datT
  obtain ⟨T, hG', h⟩ := exists_chainCoreT_of_pin_withStages J M cp emb κ print hcf hrk gap e Pc L hm.symm hX
  exact ⟨Pc, hC3, T, hG', hm, hX, h⟩

end C3

end SV2Chain

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
