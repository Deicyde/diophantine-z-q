import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainStart

/-!
# Non-vacuity of the chain data on the pin's models

* `zeroSteps` (definition), **`classHolds_zeroSteps`**, **`chainStepsF_nonempty`** (PROVED): for
  every chain start pin, the chain data on its models are inhabited (zero stage classes, the
  two-place blocks of the leaf's Frobenius data as new blocks, no off-diagonal blocks), at every
  stage;
* `condPairS_nonempty` (PROVED): the conditions at every place are inhabited.

`ChainStartF` itself is not shown inhabited here: like `StartPin0F`, that is the start-pin
witness.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (twoPlaceBlock)
open ZInQ.Manuscript.RC.Central (pointFactor)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel liftS liftMat classCoord)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun Classical

/-- The model coordinates of zero are zero. PROVED. -/
theorem classCoord_zero {A : Type} [CommRing A] {X : GCx A} {a0 a1 a2 : ℕ}
    (R : RModel a0 a1 a2 X) : classCoord R 0 = 0 :=
  map_zero _

/-- The lift of zero lies in the stage ideal. PROVED. -/
theorem liftS_zero_mem (s : ℕ) : liftS s 0 ∈ stageIdeal s := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.Quotient.mk_out _

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {P : StagedPresentation C D F x G.toFamily} (Pc : ChainStartF P)

/-- **Split step blocks**: the two-place blocks of the leaf's Frobenius data, no off-diagonal
blocks, zero classes and boundaries. Definition. -/
def zeroSteps (_s : ℕ) : ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2 where
  d0 := 0
  d1 := 0
  d2 := 0
  Q _ := 0
  V _ := 0
  B i := twoPlaceBlock ((leafFrobΛ C F x P.ps).Fr i) ((leafFrobΛ C F x P.ps).q i)
    ((leafFrobΛ C F x P.ps).z i) ((leafFrobΛ C F x P.ps).zi i)
  zP0 := 0
  lP0 := 0
  z _ := 0
  l _ := 0
  w _ := 0
  ν _ := 0

/-- The primitive classes of the split chain on the pin's models lie in the stage ideal. PROVED. -/
theorem zP_zeroSteps_mem (s : ℕ) :
    ∀ i a, (Pc.chainModelOf 0 (zeroSteps Pc) s).zP i a ∈ stageIdeal s
  | 0, a => by
    change (if h : s ∈ Pc.pin.G then
        fun a => liftS s (classCoord (Pc.pin.RX s h) 0 a) else 0) a ∈ stageIdeal s
    split
    · rw [classCoord_zero]
      exact liftS_zero_mem s
    · exact (stageIdeal s).zero_mem
  | _ + 1, _ => (stageIdeal s).zero_mem

/-- **The class part of the identities holds for the split chain on the pin's models**, at every
stage. PROVED. -/
theorem classHolds_zeroSteps (s : ℕ) :
    ClassHolds (Pc.chainModelOf 0 (zeroSteps Pc) s) (stageIdeal s) (leafFrobΛ C F x P.ps)
      P.ps.length where
  h10 := fun a b => by
    by_cases hs : s ∈ Pc.pin.G
    · simpa [ChainStartF.chainModelOf, hs] using
        liftMat_mul_mem s _ _ (Pc.pin.RX s hs).h10 a b
    · simp [ChainStartF.chainModelOf, hs]
  h21 := fun a b => by
    by_cases hs : s ∈ Pc.pin.G
    · simpa [ChainStartF.chainModelOf, hs] using
        liftMat_mul_mem s _ _ (Pc.pin.RX s hs).h21 a b
    · simp [ChainStartF.chainModelOf, hs]
  hQVB := fun i _ a b => by
    simp [ChainStartF.chainModelOf, zeroSteps]
  hB := fun i _ a b => by
    simp [ChainStartF.chainModelOf, zeroSteps]
  hzP0 := fun a => by
    by_cases hs : s ∈ Pc.pin.G
    · have h := liftMat_mulVec_mem s (Pc.pin.RX s hs).d1 (classCoord (Pc.pin.RX s hs) 0)
        (by rw [classCoord_zero, mulVec_zero]) a
      simpa [ChainStartF.chainModelOf, hs] using h
    · simp [ChainStartF.chainModelOf, hs]
  hz := fun i _ a => by
    simp [ChainStartF.chainModelOf, zeroSteps]
  hnorm := fun i _ a => by
    have h := zP_zeroSteps_mem Pc s i a
    have e : (Pc.chainModelOf 0 (zeroSteps Pc) s).z i = 0 := rfl
    have e2 : (Pc.chainModelOf 0 (zeroSteps Pc) s).w i = 0 := rfl
    rw [e, e2, mulVec_zero]
    simp only [Pi.zero_apply, add_zero, zero_sub]
    exact (stageIdeal s).neg_mem ((stageIdeal s).mul_mem_left _ h)
  hnormN := fun _ _ _ => (stageIdeal s).zero_mem

/-- **The chain data on the pin's models are inhabited** for every chain start pin. PROVED. -/
theorem chainStepsF_nonempty : Nonempty (ChainStepsF Pc) :=
  ⟨⟨0, zeroSteps Pc, Filter.Eventually.of_forall fun s => classHolds_zeroSteps Pc s⟩⟩

/-- **The conditions at every place are inhabited.** PROVED. -/
theorem condPairS_nonempty (Q : StagedPresentation C D F x G.toFamily) (s s' : ℕ)
    (v : ZInQ.Manuscript.RC.SelmerComplex.Places C.K (Q.S s)) : Nonempty (CondPairS Q s s' v) :=
  ⟨condPairS Q s s' v⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
