import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.Bridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart

/-!
# The bridge on `Λ` and on the class start's functional

* `coe_algebraMap_OHat` (PROVED): the image of `Λ_{(2)}` in `OHat`, read in `KHat`, is the image
  through `Frac Λ`;
* **`kHatEquivFracOO_algebraMapLambda`** (PROVED): the bridge is the identity on `Λ`
  (`Λ → KHat` against `lamToO : Λ → OO`);
* **`lamO`** (definition), **`lamO_spec`** (PROVED): the class start's limit
  functional (`a = 0`, integral over `OAt2`) as an `OO`-valued functional, with the same image in
  `Frac OO` as the bridge of the functional itself.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (LambdaTwo)
open ZInQ.Manuscript.RC.Determinant (OO lamToO)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (KHat OHat OAt2 twoPlace)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

theorem coe_algebraMap_OHat (r : LambdaTwo) :
    ((algebraMap LambdaTwo OHat r : OHat) : KHat) =
      algebraMap (FractionRing Lambda) KHat (algebraMap LambdaTwo (FractionRing Lambda) r) := by
  rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
  rfl

theorem coe_algebraMap_OHat_lambda (a : Lambda) :
    ((algebraMap LambdaTwo OHat (algebraMap Lambda LambdaTwo a) : OHat) : KHat) =
      algebraMap Lambda KHat a := by
  rw [coe_algebraMap_OHat]
  exact congrArg (algebraMap (FractionRing Lambda) KHat)
    (IsScalarTower.algebraMap_apply Lambda LambdaTwo (FractionRing Lambda) a).symm

/-- **The bridge is the identity on `Λ`.** PROVED. -/
theorem kHatEquivFracOO_algebraMapLambda (a : Lambda) :
    kHatEquivFracOO (algebraMap Lambda KHat a) = algebraMap OO (FractionRing OO) (lamToO a) := by
  rw [← coe_algebraMap_OHat_lambda, kHatEquivFracOO_coe, oHatEquivOO_algebraMap,
    iotaTwo_algebraMap]

section ClassStart

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι1] [Fintype ι2] [Fintype ι3]
  {X : FourCx Lambda ι0 ι1 ι2 ι3}

theorem lam_mem_OAt2 (S : ClassStart X) (b : ι2) : S.lam.lam b ∈ OAt2 := by
  have h := S.lam.integral b
  rw [S.ha, pow_zero, one_mul] at h
  exact h

/-- **The class start's limit functional over `OO`** (`a = 0`; tex 3864–3866). Definition. -/
def lamO (S : ClassStart X) (b : ι2) : OO :=
  oAt2EquivOO ⟨S.lam.lam b, lam_mem_OAt2 S b⟩

/-- **Its image in `Frac OO` is the bridge of the functional.** PROVED. -/
theorem lamO_spec (S : ClassStart X) (b : ι2) :
    algebraMap OO (FractionRing OO) (lamO S b) = kHatEquivFracOO (S.lam.lam b) :=
  (kHatEquivFracOO_coe ⟨S.lam.lam b, lam_mem_OAt2 S b⟩).symm

end ClassStart

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
