import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.OfAddressE3
import ZInQKernel.Contrib.OneProof.Ms7E3.ConstructionG

/-!
# The widened coordinate source of an old package gives the one with views

At the same data (`pkgToV`), the tree's widened source-comparison leaf
`Ms7E3.E3Gap_coordinateSourceG` (guard `GuardG.stageSource`: the genuine stage source or the
universal relaxed family source of the package's character) gives `E3Gap_coordinateSourceV`, whose
guard `E3GuardV` is the same disjunction: identical at a chain slot; at a no-chain slot the old datum
and the tree's comparison are the pair `OldEndAt` against the view of the old address. So the
clearing field with views asks no more than the tree's widened field.

* **`e3Gap_coordinateSourceVW_toV`** (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (OO evK sgnChar)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (GenuineSelmerPackageE AddrSlot)
open ZInQ.Contrib.OneProof.Ms7E3

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageE W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N] (src : HomotopyFamilySource F.b N)
  (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b))

/-- **The tree's widened coordinate source gives the one with views at the same data.**
PROVED. -/
theorem e3Gap_coordinateSourceVW_toV (h : E3Gap_coordinateSourceG pkg hF src Δ) :
    E3Gap_coordinateSourceV (pkgToV pkg) hF src Δ := by
  intro hadm hh hX x hx
  have hB := h hadm hh hX x hx
  change Nonempty (HomotopySourceBasisIdentification src ((pkg.fam Co Ce F hF).addr x).toLimitSTE)
    at hB
  have e : ((pkgToV pkg).fam Co Ce F hF).addr x = slotToV ((pkg.fam Co Ce F hF).addr x) := rfl
  rw [e]
  generalize (pkg.fam Co Ce F hF).addr x = B at hB ⊢
  cases B with
  | chain A hne => exact hB
  | noChain Nd =>
    obtain ⟨B⟩ := hB
    exact ⟨⟨Nd.L, B⟩⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
