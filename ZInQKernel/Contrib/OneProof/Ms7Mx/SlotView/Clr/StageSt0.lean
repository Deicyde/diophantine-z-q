import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeStaged
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeStaged
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.MattuckCount

/-!
# (clrIn-univ (γ), item (b)) The C_∅ model `st0` of the base presentation `P₀`

Manuscript `diophantine_zq.tex`, tex 4391–4406 and 4519–4575: the support complex `C_∅` of a staged
presentation has, along the ultrafilter, models of one fixed shape `(m₀, m₁, m₂)`. This is main's
`exists_staged_st0_of_pinned_counts`, discharged with:

* the flatness `KummerFree.stagedCx_flat_of_pinned`;
* the Kummer residual count `EM.stagedKummerResidualCount_mattuck`;
* the zero class and the zero functional (the `(γ)` route consumes only the differentials).

Main's no-chain producer `exists_cx0_st0` is not used.

* **`exists_stageSt0`** (PROVED): `∃ m₀ m₁ m₂, ∀ᶠ s in U, s ∈ G ∧ Nonempty (CMState m₀ m₁ m₂ (stagedCx P s ∅) 0)`.

The binders are explicit and named, as the integrator ruled:

* the seven Milne glue inputs (FR binders);
* `Finite P.ι`;
* `hpl : Function.Injective P.pl`;
* `hk0 : D.kfin < 0`;
* `hpin : StagedSupportPinned P S₁`;
* `hsplit : MovingPrimesSplit Ψ` (which gives the "two full places" count);
* the retained-stage data `G`, `U`, `hpos`, `hG`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (StagedSupportPinned)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

/-- **Models of one shape for `C_∅` of a staged presentation, along the ultrafilter**
(tex 4391–4406, 4519–4575). Kind: PROVED from the named prints and the named hypotheses. -/
theorem exists_stageSt0 (h410 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_4_10_totallyComplex)
    (h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex)
    (h28 : Limits.MilneADT_I_2_8) (h23 : Limits.MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers C.K))}
    (hpin : StagedSupportPinned P S₁) (hsplit : MovingPrimesSplit Ψ)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) :
    ∃ m0 m1 m2 : ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (CMState m0 m1 m2 (stagedCx P s ∅) 0) :=
  ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.exists_staged_st0_of_pinned_counts P
    h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin
    (ZInQ.Contrib.OneProof.Ms7Mx.EM.stagedKummerResidualCount_mattuck P) hsplit G U hpos hG
    (fun s _ _ m =>
      ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree.stagedCx_flat_of_pinned P hpin s ∅ m)
    (fun _ => 0) (fun _ => map_zero _) (fun _ => 0) (fun _ => LinearMap.zero_comp _)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
