import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.OffDiagSel
import ZInQKernel.Contrib.OneProof.Ms7E3.Adapter

/-!
# (R3 · step 3, part A) The family homotopy source from the transferred chain models

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5424) and Lemma `ex:limits-inner-limit`
(tex 4391–4451). At every retained stage `s` the family stage complex at the full graph support,
`famCxU P s … T_full`, retracts onto d1's transferred chain model `famState` (main's `cmState` on
`famChain`). Read in the coordinates `old ⊕ (Fin 2 × N₀)` (two Tate coordinates at every new
place, `σ : N₀ ≃ Fin n × Bool` the place of each step and side), this gives a homotopy family
source whose models have, at every stage:

* **`famSource_Y`, `famSource_T`** (PROVED): `Y = 0` and `T = 0` exactly;
* **`famSource_B`** (PROVED): the disk block is `blockDiagonal (famDiskBlk …)`, the diagonal blocks
  `z_w • Fr − q` of main's `twoPlaceBlock` at the place of each new summand.

The C_∅ models `st0` and the relaxed classes `zR`, `lamR` are parameters (integrator ruling
04:01Z: `st0` stays an explicit named parameter). `famSource_genuine`: the source pin
`E3Gap_genuineStageSource`.

**Old guard only** (review finding F1): depends on `sq` / `hsq` / `hsq0` / `hfix`, the old guard's
square-root data, which `not_clearingInputsE3` refutes at unused-prime addresses (the `(b1)`
vacuity of the old guard). No witness of the weakened `clrIn` may depend on this file; the
`ClrSourceE3V` / relaxed-universal assembly uses only the stage route (`StageSource`, `StageOld`,
`StagedFlat`, `SelReindex`, `ChainBlocks`, `OffDiagSel`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Manuscript.RC.MsFamilySelmer
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (twoPlaceBlock)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famCxU famCharStage loc2NHyp_famCharStage
  SquaresFixedAbove2N)
open ZInQ.Contrib.OneProof.Ms7E3 (HomotopyFamilySource)
open ZInQ.Contrib.OneProof.Ms7E3.Padding (HomotopyRetainedModel GModelEquivalence)
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2 famToStageA)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### The disk coordinates by new place -/

section Index

variable {n : ℕ} {N0 : Type} (σ : N0 ≃ Fin n × Bool)

/-- The summand of a side `c` (`false = w`, `true = w̄`) of a step. Kind: definition. -/
def sideIdx (c : Bool) (t : Fin 2) : NS := if c then Sum.inr t else Sum.inl t

/-- The two Tate coordinates at every new place, by step: `Fin 2 × N₀ ≃ Fin n × NS`.
Kind: definition. -/
def diskEquiv : Fin 2 × N0 ≃ Fin n × NS :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) σ).trans ((Equiv.prodComm _ _).trans
    ((Equiv.prodAssoc _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.boolProdEquivSum (Fin 2)))))

theorem diskEquiv_apply (t : Fin 2) (v : N0) :
    diskEquiv σ (t, v) = ((σ v).1, sideIdx (σ v).2 t) := by
  simp only [diskEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id_eq, Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodAssoc_apply,
    Equiv.boolProdEquivSum, Equiv.coe_fn_mk, sideIdx]

variable (m0 m1 m2 : ℕ)

/-- Degree one: `Ix1 m0 m1 (Fin 2 × N₀) ≃ cD1 m0 m1 n`. Kind: definition. -/
def srcIdx1 : Ix1 m0 m1 (Fin 2 × N0) ≃ cD1 m0 m1 n :=
  (Equiv.sumCongr (Equiv.refl _) (diskEquiv σ)).trans (chainIdx1 m0 m1 n)

/-- Degree two: `Ix2 m1 m2 (Fin 2 × N₀) ≃ cD2 m1 m2 n`. Kind: definition. -/
def srcIdx2 : Ix2 m1 m2 (Fin 2 × N0) ≃ cD2 m1 m2 n :=
  (Equiv.sumCongr (Equiv.refl _) (diskEquiv σ)).trans (chainIdx2 m1 m2 n)

theorem twoPlaceBlock_side {A : Type} [CommRing A] (F : Matrix (Fin 2) (Fin 2) A) (q z zi : A)
    (c c' : Bool) (t t' : Fin 2) :
    twoPlaceBlock F q z zi (sideIdx c t) (sideIdx c' t') =
      if c = c' then ((if c then zi else z) • F - q • 1) t t' else 0 := by
  cases c <;> cases c' <;> rfl

end Index

/-! ### Matrices of a reindexed block model -/

section Reindex

variable {A : Type} [CommRing A] (D : BlockComplex A) {κ1 κ2 : Type} [Fintype κ1] [DecidableEq κ1]
  (e1 : (Fin D.m0 ⊕ Unit ⊕ Fin D.m1) ≃ κ1) (e2 : (Fin D.m1 ⊕ Unit ⊕ Fin D.m2) ≃ κ2)

theorem toGCx_d_one_two_apply (v : Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → A) :
    D.toGCx.d 1 2 rfl v = D.d1 *ᵥ v := by
  rfl

theorem toGCx_d_zero_one_apply (v : Fin D.m0 → A) :
    D.toGCx.d 0 1 rfl v = D.d0 *ᵥ v := by
  rfl

/-- The degree-one matrix of the reindexed block model. Kind: PROVED. -/
theorem matIn_reindex_d1 (r : κ2) (c : κ1) :
    matIn ((FourFree.ofBlock D).e1.trans (LinearEquiv.funCongrLeft A A e1.symm))
      ((FourFree.ofBlock D).e2.trans (LinearEquiv.funCongrLeft A A e2.symm))
      (D.toGCx.d 1 2 rfl) r c = D.d1 (e2.symm r) (e1.symm c) := by
  rw [matIn, LinearMap.toMatrix'_apply]
  change (D.toGCx.d 1 2 rfl
    ((Pi.single c (1 : A) : κ1 → A) ∘ e1 : Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → A)) (e2.symm r) = _
  refine (congrFun (toGCx_d_one_two_apply D _) (e2.symm r)).trans ?_
  rw [single_comp_equivA e1 c, Matrix.mulVec_single_one]
  rfl

omit [Fintype κ1] [DecidableEq κ1] in
/-- The degree-zero matrix of the reindexed block model. Kind: PROVED. -/
theorem matIn_reindex_d0 (r : κ1) (c : Fin D.m0) :
    matIn ((FourFree.ofBlock D).e0.trans (LinearEquiv.funCongrLeft A A (Equiv.refl _).symm))
      ((FourFree.ofBlock D).e1.trans (LinearEquiv.funCongrLeft A A e1.symm))
      (D.toGCx.d 0 1 rfl) r c = D.d0 (e1.symm r) c := by
  rw [matIn, LinearMap.toMatrix'_apply]
  change (D.toGCx.d 0 1 rfl ((Pi.single c (1 : A) : Fin D.m0 → A))) (e1.symm r) = _
  refine (congrFun (toGCx_d_zero_one_apply D _) (e1.symm r)).trans ?_
  rw [Matrix.mulVec_single_one]
  rfl

end Reindex

/-! ### Matrices of a homotopy family source at a retained stage -/

section SourceMats

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)

theorem HFS_d1_of_mem {s : ℕ} (hs : s ∈ S.G) :
    S.d1 s = (matIn (S.RM s hs).b.e1 (S.RM s hs).b.e2 ((S.RM s hs).Y.d 1 2 rfl)).map
      (famToStageA s b) :=
  dite_eq_left_of_eq_true (eq_true hs)

theorem HFS_d0_of_mem {s : ℕ} (hs : s ∈ S.G) :
    S.d0 s = (matIn (S.RM s hs).b.e0 (S.RM s hs).b.e1 ((S.RM s hs).Y.d 0 1 rfl)).map
      (famToStageA s b) :=
  dite_eq_left_of_eq_true (eq_true hs)

theorem HFS_d1_of_not_mem {s : ℕ} (hs : s ∉ S.G) : S.d1 s = 0 :=
  dite_eq_right_of_eq_false (eq_false hs)

theorem HFS_d0_of_not_mem {s : ℕ} (hs : s ∉ S.G) : S.d0 s = 0 :=
  dite_eq_right_of_eq_false (eq_false hs)

end SourceMats

/-! ### The homotopy model of a chain state, reindexed -/

section BlockRM

variable {A : Type} [CommRing A] {X : GCx A} {m0 m1 m2 n : ℕ} {ι1 ι2 : Type} [Fintype ι1]
  [DecidableEq ι1] (st : CMState m0 m1 m2 X n) (E1 : ι1 ≃ cD1 m0 m1 n) (E2 : ι2 ≃ cD2 m1 m2 n)

/-- The homotopy model of `X` given by a chain state, in the bases reindexed by `E1`, `E2`.
Kind: definition. -/
def blockRM : HomotopyRetainedModel X (Fin m0) ι1 ι2 (Fin m2) where
  Y := st.D.toGCx
  R := GModelEquivalence.ofRetraction st.R
  b := ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex (FourFree.ofBlock st.D) (Equiv.refl _)
    E1.symm E2.symm (Equiv.refl _)

theorem blockRM_d1 (r : ι2) (c : ι1) :
    matIn (blockRM st E1 E2).b.e1 (blockRM st E1 E2).b.e2 ((blockRM st E1 E2).Y.d 1 2 rfl) r c =
      st.d1 (E2 r) (E1 c) :=
  matIn_reindex_d1 st.D E1.symm E2.symm r c

omit [Fintype ι1] [DecidableEq ι1] in
theorem blockRM_d0 (r : ι1) (c : Fin m0) :
    matIn (blockRM st E1 E2).b.e0 (blockRM st E1 E2).b.e1 ((blockRM st E1 E2).Y.d 0 1 rfl) r c =
      st.d0 (E1 r) c :=
  matIn_reindex_d0 st.D E1.symm r c

end BlockRM

/-! ### The source -/

section Source

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]
  (sq : ∀ s, Fam.Q → CoefModules.KS C.K (P.S₀ s))
  (hsq : ∀ s (q : Fam.Q), sq s q ^ 2 =
    algebraMap C.K (CoefModules.KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ s (q : Fam.Q), sq s q ≠ 0) (hfix : ∀ s, SquaresFixedAbove2N P s (sq s))
  (h28 : Limits.MilneADT_I_2_8) (hI : IwasawaGenerators)
  (m0 m1 m2 : ℕ)
  (st0 : ∀ s, CMState m0 m1 m2 (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) ∅) 0)
  (zR : ∀ s i, (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s)
    (insert (P.pidx i) (chainT P.pidx i))).X 1)
  (hzR : ∀ s i, (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s)
    (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl (zR s i) = 0)
  (lamR : ∀ s i, (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s)
    (insert (P.pidx i) (chainT P.pidx i))).X 2 →ₗ[FamRing s Fam.b] FamRing s Fam.b)
  (hlamR : ∀ s i, lamR s i ∘ₗ (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s)
    (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl = 0)

/-- The universal family character of the stage. Kind: definition. -/
abbrev famU (s : ℕ) := famCharStage P s (sq s) (hsq s) (hsq0 s)

/-- **The transferred model of the stage** at the full graph support (d1's `famState`).
Kind: definition. -/
@[irreducible] def famStageState (s : ℕ) (hs1 : 0 < s) :
    CMState m0 m1 m2 (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) (chainT P.pidx P.ps.length))
      P.ps.length :=
  famState P h28 hI hs1 (famU P sq hsq hsq0 s)
    (loc2NHyp_famCharStage P s (sq s) (hsq s) (hsq0 s) (hfix s)) m0 m1 m2 (st0 s) (zR s)
    (hzR s) (lamR s) (hlamR s)

/-- The step disk block at side `c`: `z_c • Fr − q`. Kind: definition. -/
def famDiskBlk (s : ℕ) (αG : SelmerComplex.GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) (i : ℕ)
    (c : Bool) : Matrix (Fin 2) (Fin 2) (FamRing s Fam.b) :=
  famZ P s αG (P.pidx i, c) • famFr P s i - ((P.ps.getD i 1 : ℕ) : FamRing s Fam.b) • 1

variable (G : Set ℕ) (hG0 : ∀ s ∈ G, 0 < s) {N0 : Type} [Fintype N0] [DecidableEq N0]
  (σ : N0 ≃ Fin P.ps.length × Bool)

open scoped Classical in
/-- **The family homotopy source at the full graph support**: the family stage complexes
`famCxU … T_full`, the transferred chain models at the retained stages, and the transported
class and functional. Kind: definition. -/
def famSource : HomotopyFamilySource Fam.b (Fin 2 × N0) where
  X s := famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) (chainT P.pidx P.ps.length)
  G := G
  m0 := m0
  m1 := m1
  m2 := m2
  RM s hs := blockRM (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s
    (hG0 s hs)) (srcIdx1 σ m0 m1) (srcIdx2 σ m1 m2)
  z s := if hs : s ∈ G then
    (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s (hG0 s hs)).z
    else 0
  hz s := by
    split_ifs with hs
    · exact (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s
        (hG0 s hs)).hz
    · exact map_zero _
  lam s := if hs : s ∈ G then
    (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s (hG0 s hs)).lam
    else 0
  hlam s := by
    split_ifs with hs
    · exact (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s
        (hG0 s hs)).hlam
    · exact LinearMap.zero_comp _

/-- **The source pin**: the source's complexes are the family stage complexes at the full graph
support. Kind: PROVED. -/
theorem famSource_genuine :
    ZInQ.Contrib.OneProof.Ms7E3.E3Gap_genuineStageSource (C := C) (D := D)
      (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ) :=
  ⟨x, Ψ, P, sq, hsq, hsq0, hfix, chainT P.pidx P.ps.length, fun _ => rfl⟩

theorem famSource_d1_apply (s : ℕ) (hs : s ∈ G) (r : Ix2 m1 m2 (Fin 2 × N0))
    (c : Ix1 m0 m1 (Fin 2 × N0)) :
    (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ).d1 s r c =
      famToStageA s Fam.b ((famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR
        hlamR s (hG0 s hs)).d1 (srcIdx2 σ m1 m2 r) (srcIdx1 σ m0 m1 c)) := by
  rw [HFS_d1_of_mem _ hs]
  exact congrArg (famToStageA s Fam.b)
    (blockRM_d1 (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s
      (hG0 s hs)) (srcIdx1 σ m0 m1) (srcIdx2 σ m1 m2) r c)

theorem famSource_d0_apply (s : ℕ) (hs : s ∈ G) (r : Ix1 m0 m1 (Fin 2 × N0)) (c : Fin m0) :
    (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ).d0 s r c =
      famToStageA s Fam.b ((famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR
        hlamR s (hG0 s hs)).d0 (srcIdx1 σ m0 m1 r) c) := by
  rw [HFS_d0_of_mem _ hs]
  exact congrArg (famToStageA s Fam.b)
    (blockRM_d0 (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s
      (hG0 s hs)) (srcIdx1 σ m0 m1) (srcIdx2 σ m1 m2) r c)

/-! ### The blocks of the stage models -/

theorem famStageState_eq (s : ℕ) (hs1 : 0 < s) :
    famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s hs1 =
      cmState (famChain P h28 hI hs1 (famU P sq hsq hsq0 s)
        (loc2NHyp_famCharStage P s (sq s) (hsq s) (hsq0 s) (hfix s)) m0 m1 m2 (st0 s) (zR s)
        (hzR s) (lamR s) (hlamR s)) P.ps.length le_rfl := by
  unfold famStageState famState
  rfl

theorem famStage_d0_disk (s : ℕ) (hs1 : 0 < s) (j : Fin P.ps.length) (a : NS) (k : Fin m0) :
    (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s hs1).d0
      (chainIdx1 m0 m1 P.ps.length (Sum.inr (j, a))) k = 0 := by
  rw [famStageState_eq]
  exact cmState_d0_disk _ j a k

theorem famStage_d1_disk_old (s : ℕ) (hs1 : 0 < s) (j : Fin P.ps.length) (a : NS)
    (o : Fin m0 ⊕ Unit ⊕ Fin m1) :
    (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s hs1).d1
      (chainIdx2 m1 m2 P.ps.length (Sum.inr (j, a))) (chainIdx1 m0 m1 P.ps.length (Sum.inl o)) =
      0 := by
  rw [famStageState_eq]
  exact cmState_d1_disk_old _ j a o

/-- **The disk block of the stage model** (tex 5420–5424), from the support switches'
off-diagonal maps (`suppChain_offDiagBase`). Kind: PROVED. -/
theorem famStage_d1_disk_disk (s : ℕ) (hs1 : 0 < s) (j j' : Fin P.ps.length) (c c' : Bool)
    (t t' : Fin 2) :
    (famStageState P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR s hs1).d1
      (chainIdx2 m1 m2 P.ps.length (Sum.inr (j, sideIdx c t)))
      (chainIdx1 m0 m1 P.ps.length (Sum.inr (j', sideIdx c' t'))) =
      if j = j' ∧ c = c' then famDiskBlk P s (famU P sq hsq hsq0 s) j c t t' else 0 := by
  rw [famStageState_eq]
  refine (cmState_d1_disk_disk _ (suppChain_offDiagBase C.K (P.S₀ s) (P.S s) (FamRing s Fam.b)
    (famMG P s (famU P sq hsq hsq0 s))
    (famCondsG P s (famU P sq hsq hsq0 s)
      (loc2NHyp_famCharStage P s (sq s) (hsq s) (hsq0 s) (hfix s)))
    (P.place s) (famXG P s (famU P sq hsq hsq0 s)) (famEUG P s (famU P sq hsq hsq0 s)) P.pidx
    P.ps.length P.hnew) j j' (sideIdx c t) (sideIdx c' t')).trans ?_
  by_cases hj : j = j'
  · subst hj
    rw [ite_eq_left rfl]
    refine (twoPlaceBlock_side _ _ _ _ c c' t t').trans ?_
    by_cases hc : c = c'
    · subst hc
      rw [ite_eq_left rfl, ite_eq_left (show j = j ∧ c = c from ⟨rfl, rfl⟩)]
      cases c <;> rfl
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.1)]

/-! ### The models of the source -/

omit [(Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]
  [Fintype N0] [DecidableEq N0] in
theorem srcIdx1_inr (t : Fin 2) (v : N0) :
    srcIdx1 σ m0 m1 (Sum.inr (t, v)) =
      chainIdx1 m0 m1 P.ps.length (Sum.inr ((σ v).1, sideIdx (σ v).2 t)) := by
  simp only [srcIdx1, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, diskEquiv_apply]

omit [(Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]
  [Fintype N0] [DecidableEq N0] in
theorem srcIdx1_inl (o : Fin m0 ⊕ Unit ⊕ Fin m1) :
    srcIdx1 σ m0 m1 (Sum.inl o) = chainIdx1 m0 m1 P.ps.length (Sum.inl o) := by
  simp only [srcIdx1, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_refl, id]

omit [(Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]
  [Fintype N0] [DecidableEq N0] in
theorem srcIdx2_inr (t : Fin 2) (v : N0) :
    srcIdx2 σ m1 m2 (Sum.inr (t, v)) =
      chainIdx2 m1 m2 P.ps.length (Sum.inr ((σ v).1, sideIdx (σ v).2 t)) := by
  simp only [srcIdx2, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, diskEquiv_apply]

/-- **`Y = 0`** at every stage. Kind: PROVED. -/
theorem famSource_Y (s : ℕ) :
    (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ).models.Y s =
      0 := by
  refine Matrix.ext fun r k => ?_
  change (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ).d0 s
    (Sum.inr r) k = 0
  by_cases hs : s ∈ G
  · obtain ⟨t, v⟩ := r
    refine (famSource_d0_apply P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ
      s hs (Sum.inr (t, v)) k).trans ?_
    rw [srcIdx1_inr]
    exact (congrArg (famToStageA s Fam.b) (famStage_d0_disk P sq hsq hsq0 hfix h28 hI m0 m1 m2
      st0 zR hzR lamR hlamR s (hG0 s hs) (σ v).1 (sideIdx (σ v).2 t) k)).trans (map_zero _)
  · rw [HFS_d0_of_not_mem _ hs]
    rfl

/-- **`T = 0`** at every stage. Kind: PROVED. -/
theorem famSource_T (s : ℕ) :
    (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ).models.T s =
      0 := by
  refine Matrix.ext fun r o => ?_
  change (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ).d1 s
    (Sum.inr r) (Sum.inl o) = 0
  by_cases hs : s ∈ G
  · obtain ⟨t, v⟩ := r
    refine (famSource_d1_apply P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ
      s hs (Sum.inr (t, v)) (Sum.inl o)).trans ?_
    rw [srcIdx2_inr]
    exact (congrArg (famToStageA s Fam.b) (famStage_d1_disk_old P sq hsq hsq0 hfix h28 hI m0 m1
      m2 st0 zR hzR lamR hlamR s (hG0 s hs) (σ v).1 (sideIdx (σ v).2 t) o)).trans (map_zero _)
  · rw [HFS_d1_of_not_mem _ hs]
    rfl

/-- **The disk block is block diagonal by new place** at every retained stage, with the step
disk block `z • Fr − q` of the place. Kind: PROVED. -/
theorem famSource_B (s : ℕ) (hs : s ∈ G) :
    (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ).models.B s =
      Matrix.blockDiagonal fun v =>
        (famDiskBlk P s (famU P sq hsq hsq0 s) (σ v).1 (σ v).2).map (famToStageA s Fam.b) := by
  refine Matrix.ext fun r r' => ?_
  obtain ⟨t, v⟩ := r
  obtain ⟨t', v'⟩ := r'
  change (famSource P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ).d1 s
    (Sum.inr (t, v)) (Sum.inr (t', v')) = _
  refine (famSource_d1_apply P sq hsq hsq0 hfix h28 hI m0 m1 m2 st0 zR hzR lamR hlamR G hG0 σ
    s hs (Sum.inr (t, v)) (Sum.inr (t', v'))).trans ?_
  rw [srcIdx2_inr, srcIdx1_inr, famStage_d1_disk_disk, Matrix.blockDiagonal_apply]
  by_cases hv : v = v'
  · subst hv
    rw [ite_eq_left (show (σ v).1 = (σ v).1 ∧ (σ v).2 = (σ v).2 from ⟨rfl, rfl⟩),
      ite_eq_left (show v = v from rfl)]
    rfl
  · have hne : ¬ ((σ v).1 = (σ v').1 ∧ (σ v).2 = (σ v').2) := fun h =>
      hv (σ.injective (Prod.ext h.1 h.2))
    rw [ite_eq_right hne, ite_eq_right hv, map_zero]

end Source

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
