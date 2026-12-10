import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaNC
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaView

/-! # Rank 10: the no-chain base-zero view model at the post-S8 core's view
**`ncViewModel`** (PROVED): `exists_ncCone` + `exists_kappa` + `viewModelOfCone` at
`(P.toCoreVOf (zL … Lz) (zL_closed …) Nc).toView hp ht`, from the counted stage inputs. -/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain Module
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Local
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ActualConj)
open ZInQ.Contrib.CloudB3E2.NormCochain (FullAnchor)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zL zL_closed anchorU datumU StartPin0F NoChainCoreF
  BaseZeroViewModel)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf noChainE2InputsOf)
open ZInQ.Contrib.OneProof.GenuineSelmerB (kummerK0)
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect)
open scoped Classical
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {I : NoChainInputs (D := D) (x := (0 : Addr F.b)) G}

/-- **The no-chain base-zero view model at the post-S8 core's view.** Kind: PROVED. -/
theorem ncViewModel (P : StartPin0F I) (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (Lz : ℤ) (hh : F.h 0 = 1) (hL : Lz ≠ 0)
    (Nc : NoChainCoreF (ℓ := ℓ) C F 0)
    (hp : IsTExpansion (P.toCoreVOf (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz) Nc).uP
      (D.uPrim F 0))
    (ht : IsTExpansion (P.toCoreVOf (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz) Nc).uT
      (D.uTilde F 0))
    (hadm : ∀ t, (datumU (noChainE2InputsOf I cd hcomp hrk 0)).Admissible 1
      (noChainE2InputsOf I cd hcomp hrk t).d)
    (hspl : ∀ t, jacobiSym (datumU (noChainE2InputsOf I cd hcomp hrk 0)).DK
      (noChainE2InputsOf I cd hcomp hrk t).d = 1)
    (hS : ∀ s, placesTwoN C.K ℓ ⊆ (noChainPresOf I).S₀ s)
    [∀ s, Fintype (Places C.K ((noChainPresOf I).S₀ s))]
    {hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n)}
    (hP : KummerPerfect (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull)
    [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
      ((Ecurve ℓ).baseChange C.K)]
    (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K)
    (hSfin : (placesTwoN C.K ℓ).Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS' : ∀ s, ((noChainPresOf I).S₀ s).Finite)
    (w wb : ∀ s, Places C.K ((noChainPresOf I).S₀ s)) (hw : ∀ s, (w s).1 ∉ placesTwoN C.K ℓ)
    (hwb : ∀ s, (wb s).1 ∉ placesTwoN C.K ℓ)
    (hpair : ∀ s (q : NewPlaces C.K (placesTwoN C.K ℓ) ((noChainPresOf I).S₀ s)),
      q.1 = (w s).1 ∨ q.1 = (wb s).1)
    (hne : ∀ s, (w s).1 ≠ (wb s).1) (h28 : Limits.MilneADT_I_2_8) (hI : IwasawaGenerators)
    (Cc : ActualConj C.K (placesTwoN C.K ℓ)) (r : ℕ → ℕ) (hr : ∀ s, (r s).Prime)
    (hr2 : ∀ s, r s ≠ 2) (hfix : ∀ s, FrobQFixes C (r s))
    (hpl : ∀ s, SplitPair Cc.κ (r s) (w s).1 (wb s).1)
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (hgood : ∀ s, ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (r s)) {cE : ℕ}
    (hb : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (r s))
    (hdiv : GlobalDivisionTowers (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K))
    (heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (D.kfin : ℚ) C.K
      (anchorBasePoint (anchorU (noChainE2InputsOf I cd hcomp hrk 0))))
    (h0 : finrank ℚ_[2] ((kummerK0 ‹_› C.K (placesTwoN C.K ℓ) hFull).homology 0) = 0)
    (h1 : finrank ℚ_[2] ((kummerK0 ‹_› C.K (placesTwoN C.K ℓ) hFull).homology 1) = 1)
    (h2 : finrank ℚ_[2] ((kummerK0 ‹_› C.K (placesTwoN C.K ℓ) hFull).homology 2) = 1)
    (h3 : finrank ℚ_[2] ((kummerK0 ‹_› C.K (placesTwoN C.K ℓ) hFull).homology 3) = 0) :
    Nonempty (BaseZeroViewModel C
      ((P.toCoreVOf (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz) Nc).toView hp ht)) := by
  obtain ⟨Rt, hR⟩ := hdiv (anchorBasePoint (anchorU (noChainE2InputsOf I cd hcomp hrk 0)))
  obtain ⟨κ, hκ, bK, hbK⟩ := exists_kappa hP hR
  obtain ⟨Dc, hq, b₀, hJ⟩ := exists_ncCone P cd hcomp hrk Lz hh hL Nc hadm hspl hS hP h788 hcm
    hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r hr hr2 hfix hpl hT hgood hb hR κ bK hbK
  exact ⟨viewModelOfCone _ hP hdiv heegner hR Dc hq h0 h1 h2 h3 κ hκ bK hbK _ b₀ hJ⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
