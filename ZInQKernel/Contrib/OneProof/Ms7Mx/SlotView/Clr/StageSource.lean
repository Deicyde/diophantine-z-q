import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.FamSource

/-!
# (R3 · step 3 / clrIn-univ) The chain-disk blocks at a stage presentation

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5424) at a coefficient stage (tex
4385–4451). The same chain-disk statements as `FamSource`, now for main's STAGE complexes
`stagedCx P s T` over `StageRing s` (for the augmented route of clrIn-univ: a genuine presentation
`P₀` whose chain runs over the graph primes):

* `stageChain` (definition): main's `CMChainData` along the stage switches `stagedSw`, with d1's
  step retracts `stageStep_retract` and the leaf's stage Frobenius data;
* `stageState` (definition): the transferred stage model at the full support `chainT P.pidx n`;
* **`stageState_d0_disk`, `stageState_d1_disk_old`, `stageState_d1_disk_disk`** (PROVED): `Y = 0`,
  `T = 0` and the disk block `diag(z • Fr − q, z⁻¹ • Fr − q)` per step;
* **`stageState_Y`, `stageState_T`, `stageState_B`** (PROVED): the same in the coordinates
  `old ⊕ (Fin 2 × N₀)` given by a place equivalence `σ : N₀ ≃ Fin n × Bool`.

The C_∅ model `st0` and the relaxed classes are parameters, as in main's `stagedSteps`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (twoPlaceBlock)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]
  (h28 : Limits.MilneADT_I_2_8) (hI : IwasawaGenerators) {s : ℕ} (hs1 : 0 < s) (m0 m1 m2 : ℕ)
  (st0 : CMState m0 m1 m2 (stagedCx P s ∅) 0)
  (zR : ∀ i, (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 1)
  (hzR : ∀ i, (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl (zR i) = 0)
  (lamR : ∀ i, (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 2 →ₗ[StageRing s]
    StageRing s)
  (hlamR : ∀ i, lamR i ∘ₗ (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl = 0)

/-- **The chain data of the stage** along main's switches `stagedSw`, with d1's step retracts
(`stageStep_retract`, PROVED from counted inputs) and the leaf's stage Frobenius data.
Kind: definition. -/
def stageChain :
    CMChainData (stagedCx P s) (stagedSw P s) m0 m1 m2 P.pidx P.ps.length where
  st0 := st0
  Fr i := ((leafFrobΛ C Fam x P.ps).map (stageMk s)).Fr i
  q i := P.ps.getD i 1
  z i := ((leafFrobΛ C Fam x P.ps).map (stageMk s)).z i
  zi i := ((leafFrobΛ C Fam x P.ps).map (stageMk s)).zi i
  RQ i hi := Classical.choice
    (stageStep_retract P h28 hI hs1 (chainT P.pidx i) hi (P.hnew i hi))
  zR := zR
  hzR := hzR
  lamR := lamR
  hlamR := hlamR

/-- **The transferred stage model** at the full support. Kind: definition. -/
@[irreducible] def stageState :
    CMState m0 m1 m2 (stagedCx P s (chainT P.pidx P.ps.length)) P.ps.length :=
  cmState (stageChain P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR) P.ps.length le_rfl

theorem stageState_eq :
    stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR =
      cmState (stageChain P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR) P.ps.length le_rfl := by
  unfold stageState
  rfl

/-- The step disk block at side `c` at the stage: `z_c • Fr − q`. Kind: definition. -/
def stageDiskBlk (s i : ℕ) (c : Bool) : Matrix (Fin 2) (Fin 2) (StageRing s) :=
  (if c then ((leafFrobΛ C Fam x P.ps).map (stageMk s)).zi i
    else ((leafFrobΛ C Fam x P.ps).map (stageMk s)).z i) •
      ((leafFrobΛ C Fam x P.ps).map (stageMk s)).Fr i -
    ((P.ps.getD i 1 : ℕ) : StageRing s) • 1

theorem stageState_d0_disk (j : Fin P.ps.length) (a : NS) (k : Fin m0) :
    (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d0
      (chainIdx1 m0 m1 P.ps.length (Sum.inr (j, a))) k = 0 := by
  rw [stageState_eq]
  exact cmState_d0_disk _ j a k

theorem stageState_d1_disk_old (j : Fin P.ps.length) (a : NS) (o : Fin m0 ⊕ Unit ⊕ Fin m1) :
    (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d1
      (chainIdx2 m1 m2 P.ps.length (Sum.inr (j, a))) (chainIdx1 m0 m1 P.ps.length (Sum.inl o)) =
      0 := by
  rw [stageState_eq]
  exact cmState_d1_disk_old _ j a o

/-- **The stage disk block** (tex 5420–5424), from the support switches' off-diagonal maps.
Kind: PROVED. -/
theorem stageState_d1_disk_disk (j j' : Fin P.ps.length) (c c' : Bool) (t t' : Fin 2) :
    (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d1
      (chainIdx2 m1 m2 P.ps.length (Sum.inr (j, sideIdx c t)))
      (chainIdx1 m0 m1 P.ps.length (Sum.inr (j', sideIdx c' t'))) =
      if j = j' ∧ c = c' then stageDiskBlk P s j c t t' else 0 := by
  rw [stageState_eq]
  refine (cmState_d1_disk_disk _ (suppChain_offDiagBase C.K (P.S₀ s) (P.S s) (StageRing s)
    (famM P s s) (famConds P s s) (P.place s) (famX P s s) (famEU P s s) P.pidx P.ps.length
    P.hnew) j j' (sideIdx c t) (sideIdx c' t')).trans ?_
  by_cases hj : j = j'
  · subst hj
    rw [ite_eq_left rfl]
    refine (twoPlaceBlock_side _ _ _ _ c c' t t').trans ?_
    by_cases hc : c = c'
    · subst hc
      rw [ite_eq_left rfl, ite_eq_left (show j = j ∧ c = c from ⟨rfl, rfl⟩)]
      rfl
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.1)]

/-! ### In the coordinates `old ⊕ (Fin 2 × N₀)` -/

variable {N0 : Type} [DecidableEq N0] (σ : N0 ≃ Fin P.ps.length × Bool)

omit [DecidableEq N0] in
/-- **`Y = 0`** for the reindexed stage model. Kind: PROVED. -/
theorem stageState_Y :
    ((stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d0.submatrix (srcIdx1 σ m0 m1)
      id).toRows₂ = 0 := by
  refine Matrix.ext fun r k => ?_
  obtain ⟨t, v⟩ := r
  change (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d0
    (srcIdx1 σ m0 m1 (Sum.inr (t, v))) k = 0
  rw [srcIdx1_inr]
  exact stageState_d0_disk P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR (σ v).1
    (sideIdx (σ v).2 t) k

omit [DecidableEq N0] in
/-- **`T = 0`** for the reindexed stage model. Kind: PROVED. -/
theorem stageState_T :
    ((stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d1.submatrix (srcIdx2 σ m1 m2)
      (srcIdx1 σ m0 m1)).toBlocks₂₁ = 0 := by
  refine Matrix.ext fun r o => ?_
  obtain ⟨t, v⟩ := r
  change (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d1
    (srcIdx2 σ m1 m2 (Sum.inr (t, v))) (srcIdx1 σ m0 m1 (Sum.inl o)) = 0
  rw [srcIdx2_inr]
  exact stageState_d1_disk_old P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR (σ v).1
    (sideIdx (σ v).2 t) o

/-- **The disk block of the reindexed stage model is block diagonal by new place.**
Kind: PROVED. -/
theorem stageState_B :
    ((stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d1.submatrix (srcIdx2 σ m1 m2)
      (srcIdx1 σ m0 m1)).toBlocks₂₂ =
      Matrix.blockDiagonal fun v => stageDiskBlk P s (σ v).1 (σ v).2 := by
  refine Matrix.ext fun r r' => ?_
  obtain ⟨t, v⟩ := r
  obtain ⟨t', v'⟩ := r'
  change (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d1
    (srcIdx2 σ m1 m2 (Sum.inr (t, v))) (srcIdx1 σ m0 m1 (Sum.inr (t', v'))) = _
  rw [srcIdx2_inr, srcIdx1_inr, stageState_d1_disk_disk, Matrix.blockDiagonal_apply]
  by_cases hv : v = v'
  · subst hv
    rw [ite_eq_left (show (σ v).1 = (σ v).1 ∧ (σ v).2 = (σ v).2 from ⟨rfl, rfl⟩),
      ite_eq_left (show v = v from rfl)]
  · have hne : ¬ ((σ v).1 = (σ v').1 ∧ (σ v).2 = (σ v').2) := fun h =>
      hv (σ.injective (Prod.ext h.1 h.2))
    rw [ite_eq_right hne, ite_eq_right hv]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
