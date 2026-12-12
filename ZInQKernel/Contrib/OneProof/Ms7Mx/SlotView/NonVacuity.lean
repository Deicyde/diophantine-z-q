import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV

/-!
# Non-vacuity witnesses for SV1's new types

* `ClassStart.trivial X` (definition): **every** limit model `X` has a class-level start (the zero
  class, the zero functional with `a = 0`, the zero representatives); so `ClassStart X` is
  inhabited at every `X`, in particular at the pin's limit model.
* `noChainCoreF_nonempty` (PROVED): the pin-free no-chain fields are inhabited at every address
  carrying no-chain inputs (`noChainCoreFOf`).
* `noChainCoreV_nonempty_of_pin` (PROVED): a no-chain core over the view exists at an address as
  soon as a faithful pin `StartPin0F I` does (`StartPin0F.toCoreV`; one model). The inhabitedness
  of `StartPin0F` itself at the headline's data is the start-pin witness of a later edition.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-- **The trivial class-level start** on any limit model: the zero class, the zero functional
(`a = 0`), and the zero representative at every height-one prime. Definition. -/
def ClassStart.trivial {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    (X : FourCx Lambda ι0 ι1 ι2 ι3) : ClassStart X where
  z := 0
  hz := Matrix.mulVec_zero _
  lam :=
    { a := 0
      lam := 0
      closed := Matrix.zero_vecMul _
      integral := fun _ => by simp }
  ha := rfl
  hrep P _ _ _ := ⟨0, Matrix.zero_vecMul _, 0, by
    funext b
    simp [toFracAt]⟩

/-- `ClassStart X` is inhabited at every limit model. PROVED. -/
theorem classStart_nonempty {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    [Fintype ι3] (X : FourCx Lambda ι0 ι1 ι2 ι3) : Nonempty (ClassStart X) :=
  ⟨ClassStart.trivial X⟩

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53 in
/-- The pin-free no-chain fields are inhabited at every address with no-chain inputs. PROVED. -/
theorem noChainCoreF_nonempty {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
    {D : RCData ℓ} {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : @ZInQ.Contrib.OneProof.Ms7Mx.E9.NoChainInputs ℓ C D F x G) :
    Nonempty (NoChainCoreF (ℓ := ℓ) C F x) :=
  ⟨noChainCoreFOf I⟩

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53 in
/-- **A no-chain core over the view exists as soon as a faithful pin does** (one model).
PROVED. -/
theorem noChainCoreV_nonempty_of_pin {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
    {D : RCData ℓ} {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : @ZInQ.Contrib.OneProof.Ms7Mx.E9.NoChainInputs ℓ C D F x G)
    (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (P : StartPin0F I) :
    Nonempty (NoChainCoreV C F x ZInQ.Contrib.OneProof.GenuineSelmerW.famU
      ZInQ.Contrib.OneProof.GenuineSelmerW.famU_le) :=
  ⟨P.toCoreV cd hcomp hrk (noChainCoreFOf I)⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
