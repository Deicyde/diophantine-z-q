import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.BaseZeroItem4

/-!
# Rank 10: the no-chain slot input of an S8 package from no-chain slot equations

`noChainViewModels_of_slot` (PROVED): if, at every final family with no unused prime at the
address `0`, the package's slot of the address `0` is the no-chain view of a given no-chain core
`N` (`hslot`), and the base-zero view model exists at those views (`hin`), then the no-chain slot
input `Item4.NoChainViewModels` of the package holds. At the S8 headline, `hslot` is
`EMN.coreMS77NNBS8_noChain` through `retarget` and `toSlot`, and `hin` is the rank-10 view model
at the post-S8 core's view.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8.Item4

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.BaseZeroLeaf
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.Ms7Mx.S8

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The no-chain slot input from no-chain slot equations.** PROVED. -/
theorem noChainViewModels_of_slot (pkg : PackageS8 W)
    (N : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, unusedAt F 0 = ∅ →
      NoChainCoreV pkg.C F 0 (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
    (hslot : ∀ Co Ce F hF (h0 : unusedAt F 0 = ∅),
      ∃ (hp : IsTExpansion (N Co Ce F hF h0).uP (W.toRCData.uPrim F 0))
        (ht : IsTExpansion (N Co Ce F hF h0).uT (W.toRCData.uTilde F 0)),
        (pkg.fam Co Ce F hF).addr 0 = .noChain ((N Co Ce F hF h0).toView hp ht))
    (hin : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
      ∀ Co Ce F hF (h0 : unusedAt F 0 = ∅)
        (hp : IsTExpansion (N Co Ce F hF h0).uP (W.toRCData.uPrim F 0))
        (ht : IsTExpansion (N Co Ce F hF h0).uT (W.toRCData.uTilde F 0)),
        Nonempty (BaseZeroViewModel pkg.C ((N Co Ce F hF h0).toView hp ht))) :
    NoChainViewModels pkg := by
  intro hSel hk Co Ce F hF V hV
  have h0 : unusedAt F 0 = ∅ := V.hU0
  obtain ⟨hp, ht, he⟩ := hslot Co Ce F hF h0
  rw [he] at hV
  injection hV with hV'
  subst hV'
  exact hin hSel hk Co Ce F hF h0 hp ht

end ZInQ.Contrib.OneProof.Ms7Mx.S8.Item4
