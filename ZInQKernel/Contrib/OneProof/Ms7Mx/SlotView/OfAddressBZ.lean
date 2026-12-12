import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.OfAddress
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV

/-!
# The base-zero model of an old package gives the one with views

At the same data (`pkgToV`), the tree's base-zero slot model at a no-chain address
(`Ms6Final.EmptyChain.BaseZeroSlotModel` on the old datum) gives the base-zero model at the view of
the old address (`BaseZeroViewModel`): the view's stage matrices differ from the old ones only in
the functional entry, which neither the base complex nor the retained boundaries read, and the old
datum has no step. So the base-zero leaf with views asks no more than the tree's.

* `baseZeroViewModel_ofAddress` (definition), **`baseZeroLeafV_toV`** (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter
open scoped Classical
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (NoChainAddress AddrSlot GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel BaseZeroLeafE)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

/-- **The tree's base-zero slot model at an old no-chain address gives the model at its view.**
Field by field; the retained boundaries re-typed on the view's stage matrices. Definition. -/
def baseZeroViewModel_ofAddress (N : NoChainAddress C D F 0 U hU)
    (M : BaseZeroSlotModel C N.L) : BaseZeroViewModel C (View.ofAddress N) where
  P := M.P
  heegner := M.heegner
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  stages := ⟨M.stages.L, M.stages.hL, M.stages.stage, M.stages.jay, M.stages.vv, M.stages.hstage⟩
  hkappa := M.hkappa

variable {W : WData ℓ}

/-- **Old ⇒ new for the base-zero leaf**: the tree's base-zero leaf over a package gives the leaf
with views over its package with views. PROVED. -/
theorem baseZeroLeafV_toV (pkg : GenuineSelmerPackageE W) (h : BaseZeroLeafE pkg) :
    BaseZeroLeafV (pkgToV pkg) := by
  intro hSel hk Co Ce Fm hF
  have hM := h hSel hk Co Ce Fm hF
  have e : ((pkgToV pkg).fam Co Ce Fm hF).addr 0 = slotToV ((pkg.fam Co Ce Fm hF).addr 0) := rfl
  unfold BaseZeroModelAt
  rw [e]
  generalize (pkg.fam Co Ce Fm hF).addr 0 = B at hM ⊢
  cases B with
  | chain A hne => exact hM
  | noChain N =>
    obtain ⟨M⟩ := hM
    exact ⟨baseZeroViewModel_ofAddress N M⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
