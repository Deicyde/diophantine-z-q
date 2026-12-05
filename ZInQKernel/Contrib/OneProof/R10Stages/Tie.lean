import ZInQKernel.Contrib.OneProof.R10Stages.NV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV

/-!
# The no-chain stages on the faithful pin's models (the post-S8 no-chain core)

Manuscript `diophantine_zq.tex`, tex 3895–3921, 4150, 4391–4451.

The post-S8 no-chain core at an address is SV1's `StartPin0F.toCoreVOf z hzc N` for the start pin
`P` at the family ultrafilter `famU` and G-E's classes `z = zL … L`; its stage matrices are the
pin's models `pinModelOf I P.pin z` (`toCoreVOf_model`, `rfl`). This file gives the stage data
`PackageStages45` on exactly those matrices.

* `sub_mem_twoAdicStage_of_stageMk` (PROVED): equal stage reductions have constant coefficients
  congruent modulo `2^s`;
* **`stagesOfCongr`** (definition, `hstage` PROVED): stage data transfer along stage matrices with
  the same reductions of `d⁰` and of the class at `U`-many stages (only the constant coefficients
  modulo `2^i` enter (4.5));
* `pinState` (definition): the retained model of the pin at a retained stage, as a state of `C_∅`
  with the class `z s` and the zero functional; `pinLift` (definition): their lifted stage
  matrices;
* `pinStageData` (definition): the record `NoChainStageData` on the pin's models with the
  printed datum (`datumU`) and its base point;
* **`pinStages`** (definition): `PackageStages45 (P.toCoreVOf (zL … L) (zL_closed …) N).model famU
  Pt` with `Pt` the printed datum's base point; **`pinStages_zero`** (definition): the same at the
  address `0`, with `hadm`/`hspl` from `r ∤ 6 N D_K` and `(D_K / r) = 1`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open Filter Matrix
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.CloudB3E2.NormCochain (FullAnchor)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 NoChainE2Inputs st0Mat)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zActOf zL zL_closed anchorU normRelationsU datumU
  StartPin0F pinModelOf NoChainCoreF)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (liftS liftMat classCoord)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf noChainE2InputsOf)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open scoped Classical
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-! ### Transfer of the stage data along congruent stage matrices -/

/-- **Equal stage reductions have constant coefficients congruent modulo `2^s`.** PROVED. -/
theorem sub_mem_twoAdicStage_of_stageMk {s : ℕ} {a b : LamI} (h : stageMk s a = stageMk s b) :
    PowerSeries.constantCoeff a - PowerSeries.constantCoeff b ∈ twoAdicStage s := by
  have h' := congrArg (fib0 s) h
  rw [fib0_stageMk, fib0_stageMk] at h'
  exact Ideal.Quotient.eq.mp h'

/-- **The stage data transfer along stage matrices with the same reductions** of `d⁰` and of the
class at `U`-many stages (tex 3912–3919: (4.5) reads only the constant coefficients modulo `2^i`).
Definition (`hstage` PROVED). -/
def stagesOfCongr {m0 m1 m2 : ℕ} {G : Type} [AddCommGroup G] {P : G}
    {cS cT : ℕ → ChainMat LamI m0 m1 m2} {U : Ultrafilter ℕ} (B : PackageStages45 cS U P)
    (hzeta : ∀ᶠ i in (U : Filter ℕ), ∀ a, stageMk i ((cT i).zP0 a) = stageMk i ((cS i).zP0 a))
    (hd0 : ∀ᶠ i in (U : Filter ℕ), ∀ a b,
      stageMk i ((cT i).d0 a b) = stageMk i ((cS i).d0 a b)) :
    PackageStages45 cT U P where
  L := B.L
  hL := B.hL
  stage := B.stage
  jay := B.jay
  vv := B.vv
  hstage := (B.hstage.and (hzeta.and hd0)).mono fun i hi a => by
    obtain ⟨h, hz, hd⟩ := hi
    have e1 : stageZeta cT i a - stageZeta cS i a ∈ twoAdicStage i :=
      sub_mem_twoAdicStage_of_stageMk (hz a)
    have e2 : (stageD0 cT i *ᵥ B.vv i) a - (stageD0 cS i *ᵥ B.vv i) a ∈ twoAdicStage i := by
      rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
      exact Ideal.sum_mem _ fun b _ =>
        Ideal.mul_mem_right _ _ (sub_mem_twoAdicStage_of_stageMk (hd a b))
    have e3 := Ideal.sub_mem _ (Ideal.add_mem _ (h a) e1) e2
    convert e3 using 1
    ring

/-! ### The pin's retained models as states of `C_∅` -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {I : NoChainInputs (D := D) (x := x) G} (P : StartPin0F I)
  (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
  (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0)

/-- **The pin's retained model at a retained stage as a state of `C_∅`**, with the class `z s` and
the zero functional (tex 4391–4406). Definition. -/
def pinState (s : ℕ) (h : s ∈ P.pin.G) :
    CMState P.pin.mX.1 P.pin.mX.2.1 P.pin.mX.2.2 (cx0 (noChainPresOf I) s) 0 where
  d0 := (P.pin.RX s h).d0
  d1 := (P.pin.RX s h).d1
  d2 := (P.pin.RX s h).d2
  h10 := (P.pin.RX s h).h10
  h21 := (P.pin.RX s h).h21
  R := (P.pin.RX s h).R
  z := z s
  hz := hzc s
  lam := 0
  hlam := LinearMap.zero_comp _

/-- **The lifted stage matrices of the pin's states** (zero off the retained stages). Definition. -/
def pinLift (s : ℕ) : ChainMat LamI P.pin.mX.1 P.pin.mX.2.1 P.pin.mX.2.2 :=
  if h : s ∈ P.pin.G then stageLift s (st0Mat (pinState P z hzc s h)) else ChainMat.zeroMat _ _ _ _

/-- **The pin's models and the lifted states have the same reductions** (class). PROVED. -/
theorem pinLift_zP0 : ∀ᶠ s in (famU : Filter ℕ), ∀ a,
    stageMk s ((pinModelOf I P.pin z s).zP0 a) = stageMk s ((pinLift P z hzc s).zP0 a) :=
  P.pin.hG.mono fun s hs a => by
    have hT : (pinModelOf I P.pin z s).zP0 a = liftS s (classCoord (P.pin.RX s hs) (z s) a) := by
      simp [pinModelOf, hs]
    have hS : pinLift P z hzc s = stageLift s (st0Mat (pinState P z hzc s hs)) := dite_eq_left hs
    rw [hT, hS, show stageMk s (liftS s (classCoord (P.pin.RX s hs) (z s) a)) =
      classCoord (P.pin.RX s hs) (z s) a from Ideal.Quotient.mk_out _]
    exact (congrFun (congrArg ChainMat.zP0
      (ChainMat.liftAlong_map (stageMk s) (Ideal.Quotient.mk_surjective (I := stageIdeal s))
        (st0Mat (pinState P z hzc s hs)))) a).symm

/-- (differential `d⁰`). PROVED. -/
theorem pinLift_d0 : ∀ᶠ s in (famU : Filter ℕ), ∀ a b,
    stageMk s ((pinModelOf I P.pin z s).d0 a b) = stageMk s ((pinLift P z hzc s).d0 a b) :=
  P.pin.hG.mono fun s hs a b => by
    have hT : (pinModelOf I P.pin z s).d0 a b = liftS s ((P.pin.RX s hs).d0 a b) := by
      simp [pinModelOf, hs, liftMat]
    have hS : pinLift P z hzc s = stageLift s (st0Mat (pinState P z hzc s hs)) := dite_eq_left hs
    rw [hT, hS, show stageMk s (liftS s ((P.pin.RX s hs).d0 a b)) =
      (P.pin.RX s hs).d0 a b from Ideal.Quotient.mk_out _]
    exact (congrFun (congrFun (congrArg ChainMat.d0
      (ChainMat.liftAlong_map (stageMk s) (Ideal.Quotient.mk_surjective (I := stageIdeal s))
        (st0Mat (pinState P z hzc s hs)))) a) b).symm

/-! ### The stage data on the post-S8 no-chain core -/

variable (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
  (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
  (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (L : ℤ)

/-- **The record `NoChainStageData` on the pin's models** with G-E's classes `zL … L`, the printed
datum `datumU` (one datum for every stage) and its base point. Definition. -/
def pinStageData (hh : F.h x = 1)
    (hadm : ∀ t, (datumU (noChainE2InputsOf I cd hcomp hrk 0)).Admissible 1
      (noChainE2InputsOf I cd hcomp hrk t).d)
    (hspl : ∀ t, jacobiSym (datumU (noChainE2InputsOf I cd hcomp hrk 0)).DK
      (noChainE2InputsOf I cd hcomp hrk t).d = 1) :
    NoChainStageData (noChainPresOf I) famU
      (pinLift P (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L))
      (datumU (noChainE2InputsOf I cd hcomp hrk 0))
      (anchorBasePoint (anchorU (noChainE2InputsOf I cd hcomp hrk 0))) L :=
  NoChainStageData.ofModels hh P.pin.G P.pin.hG P.pin.hpos
    (pinState P (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L)) (fun _ h => dite_eq_left h)
    (fun t _ => noChainE2InputsOf I cd hcomp hrk t)
    (fun t _ => anchorU (noChainE2InputsOf I cd hcomp hrk t))
    (normRelationsU (noChainE2InputsOf I cd hcomp hrk 0)) (fun t _ => hadm t) (fun t _ => hspl t)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- **The stage data on the post-S8 no-chain core from ANY stage record on the pin's lifted
models** (any datum `H`, point `Pt`, Kummer cycles `J` and lifts `jay`): the transfer of
`noChainStages B` to the core's stage matrices. Definition. -/
def pinStagesOf (hh : F.h x = 1) (hL : L ≠ 0) (N : NoChainCoreF (ℓ := ℓ) C F x)
    {H : HeegnerPointData (Ecurve ℓ)} {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    (B : NoChainStageData (noChainPresOf I) famU
      (pinLift P (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L)) H Pt L) :
    PackageStages45 (P.toCoreVOf (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L) N).model
      famU Pt :=
  stagesOfCongr (noChainStages B hh hL)
    (pinLift_zP0 P (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L))
    (pinLift_d0 P (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L))

/-- **The stage data on the post-S8 no-chain core** (tex 3895–3921, 4150, 4391–4451): on the stage
matrices of SV1's core `P.toCoreVOf (zL … L) (zL_closed …) N` (the pin's models), at the family
ultrafilter, for the base point of the printed datum. No orientation input. Definition. -/
def pinStages (hh : F.h x = 1) (hL : L ≠ 0) (N : NoChainCoreF (ℓ := ℓ) C F x)
    (hadm : ∀ t, (datumU (noChainE2InputsOf I cd hcomp hrk 0)).Admissible 1
      (noChainE2InputsOf I cd hcomp hrk t).d)
    (hspl : ∀ t, jacobiSym (datumU (noChainE2InputsOf I cd hcomp hrk 0)).DK
      (noChainE2InputsOf I cd hcomp hrk t).d = 1) :
    PackageStages45 (P.toCoreVOf (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L) N).model famU
      (anchorBasePoint (anchorU (noChainE2InputsOf I cd hcomp hrk 0))) :=
  pinStagesOf P cd hcomp hrk L hh hL N (pinStageData P cd hcomp hrk L hh hadm hspl)

/-- Its multiplier is `L`. PROVED (`rfl`). -/
theorem pinStages_L (hh : F.h x = 1) (hL : L ≠ 0) (N : NoChainCoreF (ℓ := ℓ) C F x)
    (hadm : ∀ t, (datumU (noChainE2InputsOf I cd hcomp hrk 0)).Admissible 1
      (noChainE2InputsOf I cd hcomp hrk t).d)
    (hspl : ∀ t, jacobiSym (datumU (noChainE2InputsOf I cd hcomp hrk 0)).DK
      (noChainE2InputsOf I cd hcomp hrk t).d = 1) :
    (pinStages P cd hcomp hrk L hh hL N hadm hspl).L = L :=
  rfl

/-- **The stage data on the post-S8 no-chain core at the address `0`** with no unused prime: as
`pinStages`, with `hadm`/`hspl` from `r ∤ 6 N D_K` and `(D_K / r) = 1` (the shapes of the tree's
`Ms7E9.hr6L`/`hrsL`; the conductor of the stage is `r` there, `thetaCond_zero`). Definition. -/
def pinStages_zero {I0 : NoChainInputs (D := D) (x := (0 : Addr F.b)) G} (P0 : StartPin0F I0)
    (hrk0 : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (hL : L ≠ 0)
    (N : NoChainCoreF (ℓ := ℓ) C F (0 : Addr F.b))
    (hr6 : ∀ t, ¬ G.r (t + 1) ∣
      6 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) * (NumberField.discr C.K).natAbs)
    (hrs : ∀ t, jacobiSym (NumberField.discr C.K) (G.r (t + 1)) = 1) :
    PackageStages45 (P0.toCoreVOf (zL I0 cd hcomp hrk0 L) (zL_closed I0 cd hcomp hrk0 L) N).model
      famU (anchorBasePoint (anchorU (noChainE2InputsOf I0 cd hcomp hrk0 0))) :=
  pinStages P0 cd hcomp hrk0 L F.h_zero hL N
    (fun t => by
      change (datumU (noChainE2InputsOf I0 cd hcomp hrk0 0)).Admissible 1
        (ZInQ.Manuscript.RC.Wiring.thetaCond F 0 (G.r (t + 1)))
      rw [ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero]
      exact ZInQ.Contrib.OneProof.Ms3Coherence.admissible_of_anchor
        (anchorU (noChainE2InputsOf I0 cd hcomp hrk0 0)) (G.r_prime (t + 1)) (hr6 t))
    (fun t => by
      change jacobiSym (datumU (noChainE2InputsOf I0 cd hcomp hrk0 0)).DK
        (ZInQ.Manuscript.RC.Wiring.thetaCond F 0 (G.r (t + 1))) = 1
      rw [ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero]
      exact ZInQ.Contrib.OneProof.Ms3Coherence.split_of_anchor
        (anchorU (noChainE2InputsOf I0 cd hcomp hrk0 0)) (hrs t))

end ZInQ.Contrib.OneProof.R10Stages
