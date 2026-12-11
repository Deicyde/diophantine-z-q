import ZInQKernel.Contrib.OneProof.Ms7Mx.Shared.GCxTools
import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilySpecIso
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate15Chain
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage

/-!
# clrIn R5-A step 5b: the stage fibre complex is quasi-isomorphic to the central old model

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451) and the central
fibre `t = 0` of the stage (tex 3912–3919, 4447–4450).

At the source's own address `x`, for the family complex `famCxG P s αG hloc ∅` with a retained
model `st0 : CMState m0 m1 m2 (famCxG …) 0` (a normalized retract onto the block complex of its
matrices), the Selmer complex of the stage fibre `t = 0` (`stageFibreData P s`, over
`Rz s = ℤ₂ / 2^s`) is quasi-isomorphic to the block complex of the matrices of `st0` read along
`fib0 s ∘ sgnEv x s : FamRing s b → Rz s`:

`selCx (stageFibreData P s) ≅ Rz ⊗ stagedCx P s ∅ ≅ Rz ⊗ (StageRing ⊗ famCxG) ≅ Rz ⊗ famCxG
  → bcBlock (fib0 ∘ sgnEv) (shapeBlock st0)`,

the last map the projection of the base-changed retract.

* `fibreRing` (definition); `sgnEv_surjective` (PROVED);
* **`stageFibreQI`** (definition), **`quasiIso_stageFibreQI`** (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open CategoryTheory TensorProduct
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.MsFamilySelmer
open ZInQ.Manuscript.RC.Limits (GRetract)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms7Mx.Shared

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- The sign evaluation is onto (it is an algebra map over `StageRing s`). PROVED. -/
theorem sgnEv_surjective (s : ℕ) : Function.Surjective (sgnEv (b := Fam.b) x s) := fun a =>
  ⟨algebraMap (StageRing s) (FamRing s Fam.b) a, (sgnEv x s).commutes a⟩

/-- **The fibre ring map** `FamRing s b → Rz s`: the sign evaluation at `x`, then the fibre
`t = 0`. Definition. -/
def fibreRing (x : Addr Fam.b) (s : ℕ) : FamRing s Fam.b →+* Rz s :=
  (fib0 s).comp (sgnEv x s).toRingHom

variable (P : StagedPresentation C D Fam x Ψ) (s : ℕ)
  (αG : SelmerComplex.GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) [CoefModules.IsOpenKer αG]
  [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]
  [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)]
  (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG)
  {m0 m1 m2 : ℕ} (st0 : CMState m0 m1 m2 (famCxG P s αG hloc ∅) 0)

/-- **The stage-fibre comparison** (R5-A step 5b): a chain map from the Selmer complex of the
stage fibre to the block complex of the retained model's matrices read along `fibreRing x s`.
Definition. -/
def stageFibreQI :
    GHom (selCx (stageFibreData P s))
      (bcBlock (fibreRing x s) (shapeBlock m0 m1 m2 0 st0.d0 st0.d1 st0.d2 st0.h10 st0.h21)).toGCx :=
  letI _aFS : Algebra (FamRing s Fam.b) (StageRing s) := (sgnEv x s).toRingHom.toAlgebra
  letI _aSR : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  letI _aFR : Algebra (FamRing s Fam.b) (Rz s) := (fibreRing x s).toAlgebra
  haveI : IsScalarTower (FamRing s Fam.b) (StageRing s) (Rz s) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F := famSpec P s αG hspec hloc ∅
  let hF := goodSpec_famSpec P s αG hspec hloc ∅
  let g1 : GHom (selCx (stageFibreData P s)) (bcCx (Rz s) (stagedCx P s ∅)) :=
    selBcInv (Rz s) (stageSelData P s)
  let e2 := specBcEquiv (B := FamRing s Fam.b) (A := StageRing s) (kerGen (x := x) s)
    (fun k => RingHom.mem_ker.mp k.2) (sgnEv_surjective (x := x) s) F hF
  let g2 : GHom (bcCx (Rz s) (stagedCx P s ∅))
      (bcCx (Rz s) (bcCx (StageRing s) (famCxG P s αG hloc ∅))) :=
    GHom.ofEquivSymm (bcEquiv (Rz s) e2)
      (bcEquiv_comm (Rz s) e2 (specBcEquiv_comm _ _ _ F hF))
  let g3 : GHom (bcCx (Rz s) (bcCx (StageRing s) (famCxG P s αG hloc ∅)))
      (bcCx (Rz s) (famCxG P s αG hloc ∅)) :=
    GHom.ofEquiv (bcTransEquiv (StageRing s) (Rz s) (famCxG P s αG hloc ∅))
      (bcTransEquiv_comm (StageRing s) (Rz s) (famCxG P s αG hloc ∅))
  let g4 := (retractBC (Rz s) st0.R).p
  Shared.ghomComp g4 (Shared.ghomComp g3 (Shared.ghomComp g2 g1))

/-- **R5-A step 5b: the stage-fibre comparison is a quasi-isomorphism.** PROVED. -/
theorem quasiIso_stageFibreQI : QuasiIso (GHom.toCC (stageFibreQI P s αG hspec hloc st0)) := by
  let _aFS : Algebra (FamRing s Fam.b) (StageRing s) := (sgnEv x s).toRingHom.toAlgebra
  let _aSR : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  let _aFR : Algebra (FamRing s Fam.b) (Rz s) := (fibreRing x s).toAlgebra
  have _ : IsScalarTower (FamRing s Fam.b) (StageRing s) (Rz s) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e2 := specBcEquiv (B := FamRing s Fam.b) (A := StageRing s) (kerGen (x := x) s)
    (fun k => RingHom.mem_ker.mp k.2) (sgnEv_surjective (x := x) s)
    (famSpec P s αG hspec hloc ∅) (goodSpec_famSpec P s αG hspec hloc ∅)
  have h1 := quasiIso_selBcInv (Rz s) (stageSelData P s)
  have h2 := quasiIso_ofEquivSymm (bcEquiv (Rz s) (specBcEquiv (B := FamRing s Fam.b)
      (A := StageRing s) (kerGen (x := x) s) (fun k => RingHom.mem_ker.mp k.2)
      (sgnEv_surjective (x := x) s) (famSpec P s αG hspec hloc ∅)
      (goodSpec_famSpec P s αG hspec hloc ∅)))
    (bcEquiv_comm (Rz s) _ (specBcEquiv_comm _ _ _ (famSpec P s αG hspec hloc ∅)
      (goodSpec_famSpec P s αG hspec hloc ∅)))
  have h3 := quasiIso_ofEquiv _ (bcTransEquiv_comm (StageRing s) (Rz s) (famCxG P s αG hloc ∅))
  have h4 := GRetract.quasiIso_p (retractBC (Rz s) st0.R)
  clear e2
  unfold stageFibreQI
  exact @quasiIso_comp' _ _ _ _ _ _ _
    (@quasiIso_comp' _ _ _ _ _ _ _ (@quasiIso_comp' _ _ _ _ _ _ _ h1 h2) h3) h4

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
