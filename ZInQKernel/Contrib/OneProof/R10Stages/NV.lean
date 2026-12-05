import ZInQKernel.Contrib.OneProof.R10Stages.Assembly
import ZInQKernel.Contrib.OneProof.R10Stages.JCycle

/-!
# The no-chain stage data from retained models, and their non-vacuity at the producer's data

Manuscript `diophantine_zq.tex`, tex 3895–3921, 4150, 4391–4451.

* **`NoChainStageData.ofModels`** (definition): the record `NoChainStageData` from the retained
  models and the anchored datum alone: the Kummer cycles are `ncJCycleOf` and their lifted model
  coordinates are chosen lifts (`Ideal.Quotient.mk_surjective`).
* **`noChainStageData_nonempty`** (PROVED, non-vacuity): at the address `0` of a family with no
  unused prime, from the inputs of the tree's no-chain producer (`Ms7Mx.E9.NoChainInputs`, the
  Cai–Chen–Liu data, the companion fact, `r_{t+1} ∤ k`, the start pins, the prints of the models,
  split moving primes, the ultrafilter) and the two facts on the moving primes the tree proves from
  `InputsOver` (`r ∤ 6 N D_K`, `(D_K / r) = 1`), for every `L`: the retained models of `C_∅` with
  the classes `zL … L` of the printed datum (`Ms7Mx.SlotView.zL`, one datum per address) give a
  `NoChainStageData` with `H` the printed datum and `Pt` its base point.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open Filter
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.CloudB3E2.NormCochain (FullAnchor)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 NoChainE2Inputs st0Mat st0Mat_holds)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zActOf zL zL_closed anchorU normRelationsU datumU)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf noChainE2InputsOf StartPin0
  NoChainPrints exists_cx0_st0 cmPatch ncLam ncLam_closed nc_fixed_finite nc_support
  nc_pos_eventually)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)
open scoped Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily} {m0 m1 m2 : ℕ}

/-- **The no-chain stage data from the retained models and the anchored datum** (definition): the
Kummer cycles are `ncJCycleOf` and their lifted model coordinates are chosen lifts. -/
def NoChainStageData.ofModels (hh : F.h x = 1) {U : Ultrafilter ℕ}
    {c : ℕ → ChainMat LamI m0 m1 m2} {H : HeegnerPointData (Ecurve ℓ)}
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} {L : ℤ} (Gs : Set ℕ)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs) (hpos : ∀ s ∈ Gs, 0 < s)
    (st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (cx0 N s) 0)
    (hc : ∀ s (h : s ∈ Gs), c s = stageLift s (st0Mat (st s h)))
    (I : ∀ t, t + 1 ∈ Gs → NoChainE2Inputs N t)
    (hA : ∀ t (h : t + 1 ∈ Gs), FullAnchor (Ecurve ℓ) C.K (I t h).cp (I t h).emb (I t h).κ H)
    (hN : H.NormRelations) (hadm : ∀ t (h : t + 1 ∈ Gs), H.Admissible 1 (I t h).d)
    (hspl : ∀ t (h : t + 1 ∈ Gs), jacobiSym H.DK (I t h).d = 1)
    (hPt : ∀ t (h : t + 1 ∈ Gs), anchorBasePoint (hA t h) = Pt)
    (hz : ∀ t (h : t + 1 ∈ Gs), (st (t + 1) h).z = L • zActOf (I t h) (hA t h)) :
    NoChainStageData N U c H Pt L where
  Gs := Gs
  hG := hG
  hpos := hpos
  st := st
  hc := hc
  I := I
  hAnc := hA
  hN := hN
  hadm := hadm
  hspl := hspl
  hPt := hPt
  hz := hz
  J := fun t h => ncJCycleOf hh (I t h) Pt
  jay := fun t h k => Classical.choose (Ideal.Quotient.mk_surjective
    ((CMState.fibre0 (st (t + 1) h)).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1).symm)
        (((ncJCycleOf hh (I t h) Pt).jG, (ncJCycleOf hh (I t h) Pt).jU,
          (ncJCycleOf hh (I t h) Pt).jL) : selT (ncFibreData N (t + 1)) 1))
      ((Fintype.equivFin (cD1 m0 m1 0)).symm k)))
  hjay := fun t h k => (Classical.choose_spec (Ideal.Quotient.mk_surjective
    ((CMState.fibre0 (st (t + 1) h)).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1).symm)
        (((ncJCycleOf hh (I t h) Pt).jG, (ncJCycleOf hh (I t h) Pt).jU,
          (ncJCycleOf hh (I t h) Pt).jL) : selT (ncFibreData N (t + 1)) 1))
      ((Fintype.equivFin (cD1 m0 m1 0)).symm k)))).symm

/-- **Non-vacuity of the no-chain stage data** (rule 7) at the address `0` with no unused prime,
from the inputs of the tree's no-chain producer and the two proved facts on the moving primes:
for every `L`, the retained models of `C_∅` carrying the classes `zL … L` of the printed datum
give stage matrices `c` and a `NoChainStageData` over the printed datum and its base point.
PROVED. -/
theorem noChainStageData_nonempty (I : NoChainInputs (D := D) (x := (0 : Addr F.b)) G)
    (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (P : ∀ s, StartPin0 (noChainPresOf I) s)
    (pr : NoChainPrints)
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit G.toFamily)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (L : ℤ)
    (hr6 : ∀ t, ¬ G.r (t + 1) ∣
      6 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) * (NumberField.discr C.K).natAbs)
    (hrs : ∀ t, jacobiSym (NumberField.discr C.K) (G.r (t + 1)) = 1) :
    ∃ (m0 m1 m2 : ℕ) (c : ℕ → ChainMat LamI m0 m1 m2),
      Nonempty (NoChainStageData (noChainPresOf I) U c
        (datumU (noChainE2InputsOf I cd hcomp hrk 0))
        (anchorBasePoint (anchorU (noChainE2InputsOf I cd hcomp hrk 0))) L) := by
  obtain ⟨m0, m1, m2, hsh⟩ := exists_cx0_st0 (noChainPresOf I) pr.h410 pr.h51 pr.h28 pr.h23
    pr.hlcd pr.hloc pr.hglob hcomp.1 (nc_fixed_finite I) (nc_support I) hsplit {s : ℕ | 0 < s} U
    (fun _ hs => hs) (nc_pos_eventually U hU) (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L)
    (ncLam I P) (ncLam_closed I P)
  let Gs : Set ℕ :=
    {s : ℕ | 0 < s ∧ Nonempty (CMState m0 m1 m2 (cx0 (noChainPresOf I) s) 0)}
  let st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (cx0 (noChainPresOf I) s) 0 := fun s h =>
    cmPatch (Classical.choice h.2) (zL I cd hcomp hrk L s) (zL_closed I cd hcomp hrk L s)
      (ncLam I P s) (ncLam_closed I P s)
  let c : ℕ → ChainMat LamI m0 m1 m2 := fun s =>
    if h : s ∈ Gs then stageLift s (st0Mat (st s h)) else ChainMat.zeroMat _ _ _ _
  refine ⟨m0, m1, m2, c, ⟨NoChainStageData.ofModels F.h_zero Gs
    (hsh.mono fun _ hs => ⟨hs.1, hs.2⟩) (fun _ h => h.1) st (fun s h => dite_eq_left h)
    (fun t _ => noChainE2InputsOf I cd hcomp hrk t)
    (fun t _ => anchorU (noChainE2InputsOf I cd hcomp hrk t))
    (normRelationsU (noChainE2InputsOf I cd hcomp hrk 0)) (fun t _ => ?_) (fun t _ => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl)⟩⟩
  · change (datumU (noChainE2InputsOf I cd hcomp hrk 0)).Admissible 1
      (ZInQ.Manuscript.RC.Wiring.thetaCond F 0 (G.r (t + 1)))
    rw [ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero]
    exact ZInQ.Contrib.OneProof.Ms3Coherence.admissible_of_anchor
      (anchorU (noChainE2InputsOf I cd hcomp hrk 0)) (G.r_prime (t + 1)) (hr6 t)
  · change jacobiSym (datumU (noChainE2InputsOf I cd hcomp hrk 0)).DK
      (ZInQ.Manuscript.RC.Wiring.thetaCond F 0 (G.r (t + 1))) = 1
    rw [ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero]
    exact ZInQ.Contrib.OneProof.Ms3Coherence.split_of_anchor
      (anchorU (noChainE2InputsOf I cd hcomp hrk 0)) (hrs t)

end ZInQ.Contrib.OneProof.R10Stages
