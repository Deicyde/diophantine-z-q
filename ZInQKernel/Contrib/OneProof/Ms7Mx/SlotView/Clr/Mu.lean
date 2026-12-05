import ZInQKernel.Contrib.OneProof.Ms7E3.Construction

/-!
# (R2's μ) The limit functional of a homotopy family source over `𝒪[G]`

Manuscript `diophantine_zq.tex`, tex 5514–5516: the limit functional `λ_∞` of the clearing source,
read over `𝒪[G]`. It is the nonprincipal limit of the stage functionals `src.lam s`, transported
through each homotopy model (`HomotopyFamilySource.models`, whose `lam` rows are the transported
functionals), mapped by `φO b : Λ[G] → 𝒪[G]`.

* `muO` (definition): `φO b ∘ src.models.limitRow (ulimGA U hU)`;
* **`muO_hmu`** (PROVED): it is closed on the family limit read over `𝒪[G]`, in the exact form
  of the `hmu` field of `Transport.LimFunO`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3
open Matrix

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N]

/-- **The limit functional over `𝒪[G]`**: the limit of the transported stage functionals,
mapped by `φO b`. -/
def muO (src : HomotopyFamilySource b N) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    ((familyLimit src.models U hU).map (φO b)).D2 ⊕ ((familyLimit src.models U hU).map (φO b)).N →
      MonoidAlgebra OO (SignGroup b) :=
  (φO b) ∘ src.models.limitRow (ulimGA U hU)

/-- **It is closed on the family limit over `𝒪[G]`.** PROVED. -/
theorem muO_hmu (src : HomotopyFamilySource b N) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    muO src U hU ᵥ* ((familyLimit src.models U hU).map (φO b)).toFour.d1 = 0 :=
  FullPreComplex.map_hlam _ _ (src.models.limit_hlam (ulimGA U hU))

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
