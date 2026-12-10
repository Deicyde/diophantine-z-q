import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaNCView
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.R10HeadInputs
import ZInQKernel.Contrib.OneProof.R10Stages.ChainP0Glue

/-!
# Rank 10: the no-chain model before choosing the expansions

`ncCoreModel_of_inputs` gives the central comparison on the retained core, then the
base-zero view model for each choice of expansions over a datum with the same `kfin`.
The stage inputs come from `R10Inputs`, the admissibility from the anchor (`Ms3Coherence`),
and the Heegner data from `heegnerDataSqrt_of_staged`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain Module
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Local
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zL zL_closed anchorU datumU StartPin0F NoChainCoreF
  BaseZeroViewModel)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf noChainE2InputsOf)
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.GenuineSelmerB (CentralKummerDims fourMap baseCx kummerK0)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU_le)
open ZInQ.Contrib.OneProof.MsHeegnerStages
open scoped Classical

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} {I : NoChainInputs (D := D) (x := (0 : Addr F.b)) G}

/-- The retained no-chain core's central comparison, and its base-zero model after choosing
expansions. -/
theorem ncCoreModel_of_inputs (P : StartPin0F I) (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (Lz : ℤ) (hL : Lz ≠ 0) (Nc : NoChainCoreF (ℓ := ℓ) C F 0)
    (M : R10Inputs.R10HeadlineInputs ℓ C.K)
    (h3l : ∀ q, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))
    (hℓ : 0 < ℓ) (h2 : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K]
    (hsplit : ∀ s, 2 ≤ (placesOf C.K (G.r s)).ncard) (hrd : ∀ s, ¬ ((G.r s : ℕ) : ℤ) ∣ discr C.K)
    (hD : ∀ i, (G.I i).D = (D.kfin : ℚ)) (h788 : NekovarProp788ii C.K) (h28 : Limits.MilneADT_I_2_8)
    (hI : IwasawaGenerators) (hT : TateWiring.FrobeniusTrace (Ecurve ℓ)) {cE : ℕ}
    (hb : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s)) :
    let N := P.toCoreVOf (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz) Nc
    CentralKummerDims (fourMap Rings.rhoT (baseCx N.model famU_le N.f 0 N.hs))
      (kummerK0 hE C.K (placesTwoN C.K ℓ) M.hFull) ∧
    ∀ {D' : RCData ℓ}, D'.kfin = D.kfin →
      ∀ (hp : IsTExpansion N.uP (D'.uPrim F 0)) (ht : IsTExpansion N.uT (D'.uTilde F 0)),
        Nonempty (BaseZeroViewModel C (N.toView hp ht)) := by
  have hh := ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero F
  have hdisc : discr C.K = D.kfin := discr_of_sqrt (noChainPresOf I).hr (noChainPresOf I).hgen
    hcomp.1 hcomp.2.1 hcomp.2.2.2.2.2.1
  have h1 : (placesOf C.K 1).Finite := Set.finite_empty.subset fun v hv =>
    v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [placesOf] using hv))
  have hS' : ∀ s, ((noChainPresOf I).S₀ s).Finite := fun s => by
    show (placesTwoN C.K ℓ ∪ placesOf C.K (F.h 0) ∪ G.C.Sr (G.r s)).Finite
    rw [hh]; exact (M.hSfin.union h1).union (G.Sr_finite _)
  have : ∀ s, Fintype (Places C.K ((noChainPresOf I).S₀ s)) := fun s => (hS' s).fintype
  have := R10Inputs.hasFull (K := C.K) h3l hℓ
  choose w wb hw hwb hpair hne hfix hpl using R10Inputs.movingPair G h2 M.Cc M.hκ hsplit hrd
    (S₀ := (noChainPresOf I).S₀) (fun s => by rw [← I.hex]; exact Set.subset_union_right)
    (fun s => le_of_eq (by rw [show (noChainPresOf I).S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h 0) ∪
      G.C.Sr (G.r s) from rfl, hh, I.hex]))
  obtain ⟨Rt, hR⟩ := M.hdiv (anchorBasePoint (anchorU (noChainE2InputsOf I cd hcomp hrk 0)))
  obtain ⟨κ, hκ, bK, hbK⟩ := exists_kappa M.hP hR
  obtain ⟨Dc, hq, b₀, hJ⟩ := exists_ncCone P cd hcomp hrk Lz hh hL Nc
    (fun t => by
      rw [show (noChainE2InputsOf I cd hcomp hrk t).d = G.r (t + 1) from Ms2Heegner.thetaCond_zero F _]
      exact Ms3Coherence.admissible_of_anchor (anchorU _) (G.r_prime _)
        (R10Stages.ChainP0Glue.movingPrime_hr6 hdisc hrk t))
    (fun t => by
      rw [show (noChainE2InputsOf I cd hcomp hrk t).d = G.r (t + 1) from Ms2Heegner.thetaCond_zero F _]
      exact Ms3Coherence.split_of_anchor (anchorU _) (R10Stages.ChainP0Glue.movingPrime_hrs hdisc hrk hD t))
    (fun s => Set.subset_union_left.trans Set.subset_union_left) M.hP h788 ‹_› M.hSfin
    R10Inputs.two_mem_placesTwoN hS' w wb hw hwb hpair hne h28 hI M.Cc G.r G.r_prime
    (fun s => (G.r_good s).2.1) hfix hpl hT (fun s => (G.r_good s).2.2.1) hb hR κ bK hbK
  have hheeg := Ms2Heegner.heegnerDataSqrt_of_staged hE (anchorU (noChainE2InputsOf I cd hcomp hrk 0))
    (noChainPresOf I).hr (noChainPresOf I).hgen hcomp.1 hcomp.2.1 hcomp.2.2.2.2.2.1
    (noChainE2InputsOf I cd hcomp hrk 0).hk3
    (fun q hq hqN => Ms2Heegner.splitsIn_of_unitSquareAt (noChainPresOf I).hr (noChainPresOf I).hgen
      hcomp.1 hcomp.2.2.2.2.2.1 hq (hcomp.2.2.2.2.2.2.1 q hq (dvd_mul_of_dvd_right hqN 2)))
    (Ms2Heegner.splitsIn_of_unitSquareAt (noChainPresOf I).hr (noChainPresOf I).hgen hcomp.1
      hcomp.2.2.2.2.2.1 Nat.prime_two (hcomp.2.2.2.2.2.2.1 2 Nat.prime_two (dvd_mul_right 2 _)))
  have hd := R10Inputs.dims hE M.hP
  let N := P.toCoreVOf (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz) Nc
  refine ⟨ZInQ.Contrib.CentralQ.central_of_kummerPerfect M.hP N.model famU_le N.f 0 N.hs
    Dc hq hd.1 hd.2.1 hd.2.2.1 hd.2.2.2, ?_⟩
  intro D' hk hp ht
  exact ⟨viewModelOfCone _ M.hP M.hdiv (by rw [hk]; exact hheeg) hR Dc hq hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    κ hκ bK hbK _ b₀ hJ⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
