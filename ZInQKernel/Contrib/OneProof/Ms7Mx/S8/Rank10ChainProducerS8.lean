import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ChainWitnessS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ChainVMTransportS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.BaseZeroItem4
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.KummerCycleGlueR10
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainPresStaged
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.R10HeadInputs
import ZInQKernel.Contrib.OneProof.R10Stages.ChainJBPP0
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Asm
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0HbK
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HSqP
import ZInQKernel.Contrib.OneProof.R10Stages.ChainP0Glue

/-!
# Rank 10: the base-zero model at the S8 chain view of the address `0` (chain producer)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with (4.5) (tex 3895–3968)
at a chain address (tex 4976–4993). The tied core with its retained stage comparisons has a
base-zero model at its chain view whose
point is the base point of a conductor-one anchor at `(cp, emb, κ)`: the stage data of the address core
`A = SV2Chain.coreOf …` at its base point (`ChainP0Glue.exists_basePoint_produced`, Gross orientation
`hG`), the Kummer cycles from the tower (`KummerCycleGlueR10`), the slot-model data
(`exists_chModelData`), moved to the tied core (`chainWitnessS8_mats`, `rankCast`,
`chainViewModel_of_data`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.BaseZeroLimit
open ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (chainTextInputsOf)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.GenuineSelmerB (CentralKummerDims fourMap baseCx kummerK0)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ (noChainPresOfStaged kx kx_closed exists_kx_divPoint
  exists_chModelData)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0 (bprimeP0 bprimeP0_quasiIso bprimeP0_hbG hβK_holds
  hsq_holds)
open ZInQ.Contrib.OneProof.R10Stages.ChainP0 (chainJCycleBP chainJCycleBP_triple bpkChainP0 goodSet)
open scoped Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} {h28 : Limits.MilneADT_I_2_8}
  (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (J : Ms4Address.PresentationInputs (C := C) (D := D) (x := 0) G)
  (M : Ms4Address.ModelData J famU) (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
  {emb : PrintsArith.Qbar →ₐ[ℚ] ℂ} {κ : PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
  {print : PrintsArith.CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K
    (ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ)}
  (hcf : CommonCoordinateLeaf.CompanionFact D) (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
  (gap : Ms4Address.ChainGap J h28 hI M cp emb κ print hcf hrk)
  (e : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit) (Lf : ℤ)
  [∀ s, Fintype (Places C.K ((chainTextInputsOf J).textPres.S₀ s))] (pr : E9.NoChainPrints)
  (hsplit : CommonCoordinateLeaf.StartShape.MovingPrimesSplit G.toFamily) (hPT : E6.PoitouTateH2Tail)
  (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
  (hML : MLDLevel.MilneLocalDualityPrintLevelwiseSign) (cE : ℕ)
  (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s))

/-- The central comparison at the retained chain core of address `0`, and the base-zero model
at its view after choosing the expansions. Its point belongs to the anchor at `(cp, emb, κ)`. -/
theorem chainCoreModel_produced (hG : Ms2Heegner.GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (Mh : E3.R10Inputs.R10HeadlineInputs ℓ C.K) (h3l : ∀ q, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hℓ : 0 < ℓ) (h2 : Module.finrank ℚ C.K = 2) (hD : ∀ i, (G.I i).D = (D.kfin : ℚ))
    (hsp : ∀ s, 2 ≤ (placesOf C.K (G.r s)).ncard) (hrd : ∀ s, ¬ ((G.r s : ℕ) : ℤ) ∣ discr C.K)
    (h788 : SelmerComplex.NekovarProp788ii C.K) (hT : TateWiring.FrobeniusTrace (Ecurve ℓ)) (hLf : Lf ≠ 0) :
    let T := chainWitnessS8 hI J M cp hcf hrk gap e Lf pr hsplit hPT hGD hML cE hTB
    let V := T.toCore.toData
    CentralKummerDims (fourMap Rings.rhoT (baseCx V.model famU_le V.f V.ps.length V.hs))
      (kummerK0 ‹_› C.K (placesTwoN C.K ℓ) Mh.hFull) ∧
    ∀ (D' : RCData ℓ) (hp : IsTExpansion (chainCoreRetargetS8 T.toCore D').uP (D'.uPrim F 0))
      (ht : IsTExpansion (chainCoreRetargetS8 T.toCore D').uT (D'.uTilde F 0)),
        ∃ (Mv : BaseZeroChainViewModel C ((chainCoreRetargetS8 T.toCore D').toView hp ht))
          (Dh : PrintsArith.HeegnerPointData (Ecurve ℓ))
          (hA : ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ Dh),
          Mv.P = MsHeegnerStages.anchorBasePoint hA := by
  generalize hTd : chainWitnessS8 hI J M cp hcf hrk gap e Lf pr hsplit hPT hGD hML cE hTB = T
  set A := SV2Chain.coreOf J M cp emb κ print hcf hrk gap e with hAdef
  have hh := ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero F
  have htc := J.htc
  have := E3.R10Inputs.hasFull (K := C.K) h3l hℓ
  have hS : ∀ s, placesTwoN C.K ℓ ⊆ (noChainPresOfStaged A.P (fun _ => rfl)).S₀ s :=
    fun s => Set.subset_union_left.trans Set.subset_union_left
  have h1 : (placesOf C.K 1).Finite := Set.finite_empty.subset fun v hv =>
    v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [placesOf] using hv))
  have hS' : ∀ s, (A.P.S₀ s).Finite := fun s => by
    show (placesTwoN C.K ℓ ∪ placesOf C.K (F.h 0) ∪ G.C.Sr (G.r s)).Finite
    rw [hh]; exact (Mh.hSfin.union h1).union (G.Sr_finite _)
  have : Fintype A.P.ι := @Fintype.ofFinite _ A.hpidx
  have : ∀ s, Fintype (Places C.K (A.P.S₀ s)) := fun s => ‹∀ s, Fintype (Places C.K ((chainTextInputsOf J).textPres.S₀ s))› s
  have hβ := fun t => hβK_holds A.P Mh.hFull t (hS (t + 1))
  have hsq := fun t => hsq_holds A.P Mh.hFull t (hS (t + 1))
  let bp : ∀ t, _ := fun t => bprimeP0 A.P Mh.hFull t (hS (t + 1)) (hβ t) (hsq t)
  have hbG := fun t => bprimeP0_hbG A.P Mh.hFull t (hS (t + 1)) (hβ t) (hsq t)
  have hbpt := R10Stages.ChainP0Glue.exists_basePoint_produced (hU := famU_le) J M cp emb κ print hcf
    hrk gap e hG
  obtain ⟨Pt, hPt⟩ := hbpt
  have hRt := Mh.hdiv Pt; obtain ⟨Rt, hR⟩ := hRt
  have hQx := fun t => exists_kx_divPoint (hFull := Mh.hFull) hR t; choose Q hQ hx using hQx
  have hpos' : ∀ s ∈ goodSet A Pt, 0 < s := fun s h => M.hpos s h.1
  let N' := noChainPresOfStaged A.P (fun _ => rfl)
  let Jc : ∀ t (hs : t + 1 ∈ A.Gs), R10Stages.ChainP0.ChainJ A Pt t hs := fun t hs => chainJCycleBP A N' Mh.hFull t
    (hS (t + 1)) (A.P.hS (t + 1)) (bp t) (hbG t) hs Pt (kx hR) (kx_closed (hFull := Mh.hFull) hR) (Q t) (hQ t) (hx t)
  let bpk : ∀ s (_ : s ∈ goodSet A Pt), PairedFunctional.GHom (MsHeegnerStages.bcCx (MsHeegnerStages.Rz s)
      (PairedFunctional.selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData (placesTwoN C.K ℓ)
        ((Ecurve ℓ).baseChange C.K) Mh.hFull))) (PairedFunctional.selCx (MsHeegnerStages.stageFibreData A.P s)) :=
    fun s => match s with
    | 0 => fun h => absurd (hpos' 0 h) (lt_irrefl 0)
    | t + 1 => fun _ => bpkChainP0 A.P N' Mh.hFull t (hS (t + 1)) (A.P.hS (t + 1)) (bp t)
  have hbB := E3.ChainP0BZ.bBFamP0_quasiIso A.P N' hS A.P.hS bp hpos' h788 htc E3.R10Inputs.two_mem_placesTwoN hS'
    (fun s => (hS' s).union (Set.finite_range _)) (fun t => bprimeP0_quasiIso A.P Mh.hFull t (hS (t + 1)) (hβ t) (hsq t) A.hpl)
  have hmp := E3.R10Inputs.movingPair G h2 Mh.Cc Mh.hκ hsp hrd (S₀ := A.P.S₀)
    (fun s => by rw [← J.hex]; exact Set.subset_union_right) (fun s => le_of_eq (by
      rw [show A.P.S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h 0) ∪ G.C.Sr (G.r s) from rfl, hh, J.hex]))
  choose w wb hw hwb hpair hne hfix hpl using hmp
  have hdk := R10Stages.ChainP0Glue.discr_eq_kfin J hcf
  have hadm : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).datum.Admissible 1 (A.I t hs).d := fun t hs => by
    rw [show (A.I t hs).d = G.r (t + 1) from Ms2Heegner.thetaCond_zero F (G.r (t + 1))]
    exact Ms3Coherence.admissible_of_anchor (A.I t hs).anchor (G.r_prime (t + 1))
      (R10Stages.ChainP0Glue.movingPrime_hr6 hdk hrk t)
  have hspl : ∀ t (hs : t + 1 ∈ A.Gs), jacobiSym (A.I t hs).datum.DK (A.I t hs).d = 1 := fun t hs => by
    rw [show (A.I t hs).d = G.r (t + 1) from Ms2Heegner.thetaCond_zero F (G.r (t + 1))]
    exact Ms3Coherence.split_of_anchor (A.I t hs).anchor (R10Stages.ChainP0Glue.movingPrime_hrs hdk hrk hD t)
  have hCM := exists_chModelData A hR hPt hadm hspl M.hpos Jc Mh.hP h788 htc
    Mh.hSfin E3.R10Inputs.two_mem_placesTwoN hS hS' w wb hw hwb hpair hne Mh.Cc G.r G.r_prime
    (fun s => (G.r_good s).2.1) hfix hpl hT (fun s => (G.r_good s).2.2.1) hTB _ hbB bpk
    (fun t hs => chainJCycleBP_triple A N' Mh.hFull t (hS (t + 1)) (A.P.hS (t + 1)) (bp t) (hbG t) hs.1 Pt
      (kx hR) (kx_closed (hFull := Mh.hFull) hR) (Q t) (hQ t) (hx t))
    (fun s => match s with
      | 0 => fun h => absurd (hpos' 0 h) (lt_irrefl 0)
      | t + 1 => fun _ => E3.ChainP0BZ.stageTP0_eq_bpk A.P N' hS A.P.hS bp t _)
  obtain ⟨κ', hκ', b, hb, Dc, hq, b₀, hJ'⟩ := hCM
  have hWm := chainWitnessS8_mats hI J M cp hcf hrk gap e Lf pr hsplit hPT hGD hML cE hTB
  rw [hTd] at hWm
  obtain ⟨hm, c, hc, hcd⟩ := hWm
  have h' := rankCast Mh.hP hm.symm hc.symm
    ⟨Dc, hq, R10Stages.ChainP0.stagesP0 A Pt hPt hadm hspl M.hpos Jc, b₀, hJ'⟩
  have hd := E3.R10Inputs.dims ‹_› Mh.hP
  let V₀ := T.toCore.toData
  have heq (s : ℕ) :
      (V₀.model s).d0 = (c s).d0 ∧ (V₀.model s).d1 = (c s).d1 ∧ (V₀.model s).d2 = (c s).d2 :=
    ⟨(hcd s).1, (hcd s).2.1, (hcd s).2.2.1⟩
  refine ⟨ZInQ.Contrib.CentralQ.central_of_kummerPerfect Mh.hP V₀.model famU_le V₀.f V₀.ps.length V₀.hs
    (ConeHEquiv.congrY (by simp only [(heq _).1]) (by simp only [(heq _).2.1])
      (by simp only [(heq _).2.2]) h'.choose)
    (by rw [ConeHEquiv.congrY_qd]; exact h'.choose_spec.1)
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2, ?_⟩
  intro D' hp ht
  have hAn := Item4.exists_anchor_eq_of_hPt A cp emb κ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) M.hpos hPt
  obtain ⟨Dh, hA, hAP⟩ := hAn
  have hGx := A.hG.exists; obtain ⟨s, hsG⟩ := hGx
  have hs1 : s - 1 + 1 ∈ A.Gs := by rw [Nat.sub_add_cancel (M.hpos s hsG)]; exact hsG
  have hheeg := Ms2Heegner.heegnerDataSqrt_of_staged ‹_› hA A.P.hr A.P.hgen hcf.1 hcf.2.1 hcf.2.2.2.2.2.1
    (A.I (s - 1) hs1).hk3 (fun q hq hqN => Ms2Heegner.splitsIn_of_unitSquareAt A.P.hr A.P.hgen hcf.1
      hcf.2.2.2.2.2.1 hq (hcf.2.2.2.2.2.2.1 q hq (dvd_mul_of_dvd_right hqN 2)))
    (Ms2Heegner.splitsIn_of_unitSquareAt A.P.hr A.P.hgen hcf.1 hcf.2.2.2.2.2.1 Nat.prime_two
      (hcf.2.2.2.2.2.2.1 2 Nat.prime_two (dvd_mul_right 2 _)))
  let V := (chainCoreRetargetS8 T.toCore D').toView hp ht
  have hmodel : V.model = T.model := chainView_model_retarget T D' hp ht
  have hblocks (s : ℕ) :
      (V.model s).d0 = (c s).d0 ∧ (V.model s).d1 = (c s).d1 ∧ (V.model s).d2 = (c s).d2 := by
    rw [hmodel]
    exact ⟨(hcd s).1, (hcd s).2.1, (hcd s).2.2.1⟩
  have hclasses (s : ℕ) (a : cD1 V.m0 V.m1 0) :
      PowerSeries.constantCoeff ((V.model s).zP0 a) -
        (Lf : ℤ_[2]) * PowerSeries.constantCoeff ((c s).zP0 a) ∈ twoAdicStage s := by
    rw [hmodel]
    exact (hcd s).2.2.2 a
  refine ⟨chainViewModel_of_data (V := V) Mh.hP c hblocks hLf hclasses Mh.hdiv ?_ hR
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 κ' hκ' b hb h', Dh, hA, hAP.symm⟩
  rw [← hAP]
  exact hheeg

end ZInQ.Contrib.OneProof.Ms7Mx.S8
