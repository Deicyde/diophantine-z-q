import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.StagedFlat
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.Flat

/-!
# (clrIn-univ) The old-full stage complex is d2's `flatD`

The two constructions of the old-full complex of a stage, this lane's `stagedFlat` (C-chain
comparison) and d2's `flatD` (the specialisation's target), are the same term.

* **`stagedFullConds_eq_flatCondsD`**, **`stagedFlat_eq_flatD`** (PROVED, `rfl`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) (s : ℕ)

/-- The old-full conditions agree with d2's. Kind: PROVED. -/
theorem stagedFullConds_eq_flatCondsD :
    stagedFullConds P s = ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.flatCondsD P s :=
  rfl

/-- **The old-full stage complex is d2's `flatD`.** Kind: PROVED. -/
theorem stagedFlat_eq_flatD :
    stagedFlat P s = ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.flatD P s :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
