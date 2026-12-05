import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageSource

/-!
# (clrIn-univ, (γ) interface) The old blocks of the stage chain model

Manuscript `diophantine_zq.tex`, tex 4185–4193, 5394–5424: the iterated cone model keeps the model of
`C_∅` as its old × old part in every degree. For main's chain of switches (`ChainMat`, `cmState`)
and at the stage complexes (`stageState`, in the source coordinates `old ⊕ (Fin 2 × N₀)`):

* `ChainMat.blk0_old`, `blk1_old`, `blk2_old` (PROVED): the old rows / old × old block / old columns
  of the chain model are those of the model of `C_∅`;
* `cmState_d0_old`, `cmState_d1_old`, `cmState_d2_old` (PROVED): the same for the final state;
* **`stageState_old0`, `stageState_old1`, `stageState_old2`** (PROVED): `toRows₁` of `d0`,
  `toBlocks₁₁` of `d1` and `toCols₁` of `d2` of the reindexed stage model are `st0`'s
  `d0`, `d1`, `d2` (in `st0`'s coordinates `old ≃ cD1 m0 m1 0`, `old ≃ cD2 m1 m2 0`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2)

namespace ChainMat

variable {R : Type} [CommRing R] {m0 m1 m2 : ℕ} (c : ZInQ.Manuscript.RC.Wiring.ChainMat R m0 m1 m2)

/-- The old rows of the degree-`0 → 1` chain model are those of `C_∅`'s model. Kind: PROVED. -/
theorem blk0_old : ∀ (n : ℕ) (o : Fin m0 ⊕ Unit ⊕ Fin m1) (k : Fin m0),
    c.blk0 n (chainIdx1 m0 m1 n (Sum.inl o)) k = c.d0 (chainIdx1 m0 m1 0 (Sum.inl o)) k
  | 0, _, _ => rfl
  | n + 1, o, k => by
    change fromRows (c.blk0 n) (0 : Matrix NS (Fin m0) R)
      ((chE1 m0 m1 n).symm (chainIdx1 m0 m1 (n + 1) (Sum.inl o))) k = _
    rw [chE1_symm_old]
    exact blk0_old n o k

/-- The old × old block of the degree-`1 → 2` chain model is that of `C_∅`'s model.
Kind: PROVED. -/
theorem blk1_old : ∀ (n : ℕ) (o' : Fin m1 ⊕ Unit ⊕ Fin m2) (o : Fin m0 ⊕ Unit ⊕ Fin m1),
    c.blk1 n (chainIdx2 m1 m2 n (Sum.inl o')) (chainIdx1 m0 m1 n (Sum.inl o)) =
      c.d1 (chainIdx2 m1 m2 0 (Sum.inl o')) (chainIdx1 m0 m1 0 (Sum.inl o))
  | 0, _, _ => rfl
  | n + 1, o', o => by
    change fromBlocks (c.blk1 n) (c.Q n) 0 (c.B n)
      ((chE2 m1 m2 n).symm (chainIdx2 m1 m2 (n + 1) (Sum.inl o')))
      ((chE1 m0 m1 n).symm (chainIdx1 m0 m1 (n + 1) (Sum.inl o))) = _
    rw [chE2_symm_old, chE1_symm_old]
    exact blk1_old n o' o

/-- The old columns of the degree-`2 → 3` chain model are those of `C_∅`'s model.
Kind: PROVED. -/
theorem blk2_old : ∀ (n : ℕ) (k : Fin m2) (o : Fin m1 ⊕ Unit ⊕ Fin m2),
    c.blk2 n k (chainIdx2 m1 m2 n (Sum.inl o)) = c.d2 k (chainIdx2 m1 m2 0 (Sum.inl o))
  | 0, _, _ => rfl
  | n + 1, k, o => by
    change fromCols (c.blk2 n) (c.V n) k
      ((chE2 m1 m2 n).symm (chainIdx2 m1 m2 (n + 1) (Sum.inl o))) = _
    rw [chE2_symm_old]
    exact blk2_old n k o

end ChainMat

section Chain

variable {A : Type} [CommRing A] {ι : Type} [DecidableEq ι] {C : Finset ι → GCx A}
  {E : ∀ (T : Finset ι) (p : ι), SplitInclusion (C T) (C (insert p T))} {m0 m1 m2 : ℕ}
  {ps : ℕ → ι} {n : ℕ} (cd : CMChainData C E m0 m1 m2 ps n)

theorem cmState_d0_old (o : Fin m0 ⊕ Unit ⊕ Fin m1) (k : Fin m0) :
    (cmState cd n le_rfl).d0 (chainIdx1 m0 m1 n (Sum.inl o)) k =
      cd.st0.d0 (chainIdx1 m0 m1 0 (Sum.inl o)) k := by
  rw [← blk0_eq cd (fun _ => 0) (fun _ => 0) n le_rfl]
  exact Clr.ChainMat.blk0_old (cdMat cd) n o k

theorem cmState_d1_old (o' : Fin m1 ⊕ Unit ⊕ Fin m2) (o : Fin m0 ⊕ Unit ⊕ Fin m1) :
    (cmState cd n le_rfl).d1 (chainIdx2 m1 m2 n (Sum.inl o')) (chainIdx1 m0 m1 n (Sum.inl o)) =
      cd.st0.d1 (chainIdx2 m1 m2 0 (Sum.inl o')) (chainIdx1 m0 m1 0 (Sum.inl o)) := by
  rw [← blk1_eq cd (fun _ => 0) (fun _ => 0) n le_rfl]
  exact Clr.ChainMat.blk1_old (cdMat cd) n o' o

theorem cmState_d2_old (k : Fin m2) (o : Fin m1 ⊕ Unit ⊕ Fin m2) :
    (cmState cd n le_rfl).d2 k (chainIdx2 m1 m2 n (Sum.inl o)) =
      cd.st0.d2 k (chainIdx2 m1 m2 0 (Sum.inl o)) := by
  rw [← blk2_eq cd (fun _ => 0) (fun _ => 0) n le_rfl]
  exact Clr.ChainMat.blk2_old (cdMat cd) n k o

end Chain

/-! ### At the stage complexes, in the source coordinates -/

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
  {N0 : Type} (σ : N0 ≃ Fin P.ps.length × Bool)

omit [(Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))] in
theorem srcIdx2_inl (o : Fin m1 ⊕ Unit ⊕ Fin m2) :
    srcIdx2 σ m1 m2 (Sum.inl o) = chainIdx2 m1 m2 P.ps.length (Sum.inl o) := by
  simp only [srcIdx2, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_refl, id]

/-- **The old rows of `d0` of the stage model are `st0`'s.** Kind: PROVED. -/
theorem stageState_old0 :
    ((stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d0.submatrix (srcIdx1 σ m0 m1)
      id).toRows₁ = st0.d0.submatrix (fun o => chainIdx1 m0 m1 0 (Sum.inl o)) id := by
  refine Matrix.ext fun o k => ?_
  change (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d0
    (srcIdx1 σ m0 m1 (Sum.inl o)) k = _
  rw [srcIdx1_inl, stageState_eq]
  exact cmState_d0_old _ o k

/-- **The old × old block of `d1` of the stage model is `st0`'s.** Kind: PROVED. -/
theorem stageState_old1 :
    ((stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d1.submatrix (srcIdx2 σ m1 m2)
      (srcIdx1 σ m0 m1)).toBlocks₁₁ =
      st0.d1.submatrix (fun o' => chainIdx2 m1 m2 0 (Sum.inl o'))
        (fun o => chainIdx1 m0 m1 0 (Sum.inl o)) := by
  refine Matrix.ext fun o' o => ?_
  change (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d1
    (srcIdx2 σ m1 m2 (Sum.inl o')) (srcIdx1 σ m0 m1 (Sum.inl o)) = _
  rw [srcIdx2_inl, srcIdx1_inl, stageState_eq]
  exact cmState_d1_old _ o' o

/-- **The old columns of `d2` of the stage model are `st0`'s.** Kind: PROVED. -/
theorem stageState_old2 :
    ((stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d2.submatrix id
      (srcIdx2 σ m1 m2)).toCols₁ = st0.d2.submatrix id (fun o => chainIdx2 m1 m2 0 (Sum.inl o)) := by
  refine Matrix.ext fun k o => ?_
  change (stageState P h28 hI hs1 m0 m1 m2 st0 zR hzR lamR hlamR).d2 k
    (srcIdx2 σ m1 m2 (Sum.inl o)) = _
  rw [srcIdx2_inl, stageState_eq]
  exact cmState_d2_old _ k o

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
