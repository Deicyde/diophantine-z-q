import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.BudgetRanks
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.Ms7Mx_SlotView_ClrInputsV

/-!
# The S8 clearing source from the fixed-field budget

The source in Proposition 9.8 uses the Smith bases obtained from the exact sequence
of Lemma 9.7. Here the budget on the conjugated limit constructs those bases in the
S8 source type. The source still carries its genuine guard and support shape. Coordinate
transport along that source is the separate conclusion of Lemma 8.10.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer (graphPlaces)
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.E3
open ZInQ.Contrib.OneProof.Ms7Mx.S8

attribute [local instance] ms3Fintype ms3DecEq

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : PackageS8 W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}

/-- Build the S8 source from its support model and the budget on its conjugated limit.
The Smith field is constructed using the ranks forced by (5.7). -/
theorem ClrSourceE3VS8.exists_of_budget {dK hK cE tK : ℕ}
    (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ))
    (x : Addr F.b)
    (S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (h6s : ∀ v : HeightOneSpectrum (𝓞 pkg.C.K), ((6 * ℓ : ℕ) : 𝓞 pkg.C.K) ∈ v.asIdeal → v ∈ S₆)
    (src : HomotopyFamilySource F.b (Fin 2 × Ms6NP pkg hF S))
    (hX : E3GuardP pkg hF src)
    (hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G)
    (bases : FullBases (MonoidAlgebra Lam (SignGroup F.b)) src.m0 src.m1 src.m2
      (Fin 2 × Ms6NP pkg hF S))
    (shape : SupportShape (conjLimR src bases (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
      (Equiv.refl _)
      (ms6BlocksAtP pkg hF S x (ms6SsupP pkg hF S₆) fun i =>
        ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) S₆ h6s))
    (budget : BudgetSrc (familyLimit (rebaseSourceR src bases).models
      (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) dK hK cE tK) :
    ∃ Z : ClrSourceE3VS8 pkg hF, ClrBudgetSrcE3VS8 Z dK hK cE tK := by
  let blocks := supportBlocks_rebaseR bases shape
  obtain ⟨smith⟩ := budget.nonempty_smithData blocks.hY0 blocks.hT0
  exact ⟨⟨S, hdisj, x, S₆, h6s, src, hX, hG, bases, shape, smith⟩, budget⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
