import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageHEBase
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeStage
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.RelaxedSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageSource

/-!
# clrIn-univ, stage-HE glue (part 2): the stage homotopy equivalence

At a stage `s`, two model equivalences of the base complex `stagedCx P₀ s T`:

* `E₁`: a retained model of the relaxed universal family complex `famCxRG U s αG hloc`, base-changed
  along `sgnEv 0 s` (`bcModelEquiv`) and transported along
  `bc(famCxRG) ≅ specCx U 0 s ≅ stagedCx P₀ s T` (d2's `specBcEquiv` and a degreewise bijective
  `GHom`, the base comparison);
* `E₂`: the stage state `st`'s retract onto its shape block (`ofRetraction`), in the coordinates
  `srcIdx1 σ` / `srcIdx2 σ`.

* **`stageHE_at`** (PROVED): the matrix homotopy equivalence between the base-changed retained model
  and the reindexed stage state (1564904b's `heqI_of_models`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageHE

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Contrib.OneProof.Ms7E3.Padding (GModelEquivalence HomotopyRetainedModel)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG (HEqI heqI_of_models fd0 fd1 fd2)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr (srcIdx1 srcIdx2)
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing FamRingA sgnEv kerGen)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (U : ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv.RelaxedUnivPres C D F Ψ)
  {x₀ : Addr F.b} (P₀ : StagedPresentation C D F x₀ Ψ) (T : Finset P₀.ι)

/-- The generators of `ker (sgnEv 0 s)` vanish under it. PROVED. -/
theorem sgnEv_kerGen (s : ℕ) (k : ZInQ.Manuscript.RC.MsFamilySelmer.KerIdx s) :
    (sgnEv (0 : Addr F.b) s).toRingHom (kerGen (Fam := F) (x := (0 : Addr F.b)) s k) = 0 := by
  have h : kerGen (Fam := F) (x := (0 : Addr F.b)) s k ∈
      RingHom.ker (sgnEv (0 : Addr F.b) s).toRingHom := by
    rw [← ZInQ.Manuscript.RC.MsFamilySelmer.kerGen_span (Fam := F) (x := (0 : Addr F.b)) s]
    exact Ideal.subset_span ⟨k, rfl⟩
  exact h

/-- **The stage homotopy equivalence** at a stage `s`: a retained model of the relaxed universal
family complex, base-changed along `sgnEv 0 s`, is homotopy equivalent (as matrices) to the stage
state `st` of the base `stagedCx P₀ s T` in the coordinates `srcIdx1 σ` / `srcIdx2 σ`, given a
degreewise bijective comparison `eb : specCx U 0 s → stagedCx P₀ s T`. Definition (PROVED). -/
def stageHE_at (s : ℕ)
    (αG : ZInQ.Manuscript.RC.SelmerComplex.GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [ZInQ.Manuscript.RC.CoefModules.IsOpenKer αG] (hloc : U.Loc2NHypR s αG)
    {m0 m1 m2 n : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0] (σ : N0 ≃ Fin n × Bool)
    (RM : HomotopyRetainedModel (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.famCxRG U s αG
      hloc) (Fin m0) (Ix1 m0 m1 (Fin 2 × N0)) (Ix2 m1 m2 (Fin 2 × N0)) (Fin m2))
    (eb : GHom (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.specCx U 0 s αG hloc)
      (stagedCx P₀ s T)) (heb : ∀ k, Function.Bijective (eb.f k k rfl))
    (st : CMState m0 m1 m2 (stagedCx P₀ s T) n) :
    HEqI ((fd0 RM.b).map (sgnEv (0 : Addr F.b) s).toRingHom)
      ((fd1 RM.b).map (sgnEv (0 : Addr F.b) s).toRingHom)
      ((fd2 RM.b).map (sgnEv (0 : Addr F.b) s).toRingHom)
      (st.d0.submatrix (srcIdx1 σ m0 m1) id)
      (st.d1.submatrix (srcIdx2 σ m1 m2) (srcIdx1 σ m0 m1))
      (st.d2.submatrix id (srcIdx2 σ m1 m2)) := by
  letI : Algebra (FamRing s F.b) (StageRing s) := (sgnEv (0 : Addr F.b) s).toRingHom.toAlgebra
  let F0 := ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.famSpecR U 0 s αG hloc
  have hF0 := ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.goodSpec_famSpecR U 0 s αG hloc
  let sp := fun k => ZInQ.Contrib.OneProof.Ms7Mx.Shared.specBcEquiv (kerGen s)
    (sgnEv_kerGen (F := F) s) (ZInQ.Contrib.OneProof.Ms2Retained.sgnEv_surjective 0 s) F0 hF0 k
  let ee : ∀ k, (bcCx (StageRing s) (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.famCxRG
      U s αG hloc)).X k ≃ₗ[StageRing s] (stagedCx P₀ s T).X k := fun k =>
    (sp k).trans (LinearEquiv.ofBijective (eb.f k k rfl) (heb k))
  have hee : ∀ a b (h : a + 1 = b) (t : (bcCx (StageRing s)
      (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.famCxRG U s αG hloc)).X a),
      (stagedCx P₀ s T).d a b h (ee a t) = ee b ((bcCx (StageRing s)
        (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.famCxRG U s αG hloc)).d a b h t) := by
    intro a b h t
    change (stagedCx P₀ s T).d a b h (eb.f a a rfl (sp a t)) = eb.f b b rfl (sp b _)
    rw [← ZInQ.Contrib.OneProof.Ms7Mx.Shared.specBcEquiv_comm]
    exact (eb.comm a b a b rfl h h rfl (sp a t)).symm
  let E₁ := transportX ee hee
    (ZInQ.Contrib.OneProof.Ms7Mx.Shared.bcModelEquiv (StageRing s) RM.R)
  let E₂ := GModelEquivalence.ofRetraction st.R
  let Dsh := shapeBlock m0 m1 m2 n st.d0 st.d1 st.d2 st.h10 st.h21
  let bZ := FourFree.reindex (FourFree.ofBlock Dsh) (Equiv.refl (Fin m0)) (srcIdx1 σ m0 m1)
    (srcIdx2 σ m1 m2) (Equiv.refl (Fin m2))
  have H := heqI_of_models E₁ E₂ (FourFree.bc (B := StageRing s) RM.b) bZ
  have z0 : fd0 bZ = st.d0.submatrix (srcIdx1 σ m0 m1) id := by
    change matIn ((LinearEquiv.refl _ _).trans (LinearEquiv.funCongrLeft _ _ (Equiv.refl (Fin m0))))
      ((LinearEquiv.refl _ _).trans (LinearEquiv.funCongrLeft _ _ (srcIdx1 σ m0 m1)))
      (Matrix.toLin' st.d0) = _
    rw [matIn_reindex, ZInQ.Manuscript.RC.Wiring.matIn_refl_toLin']
    rfl
  have z1 : fd1 bZ = st.d1.submatrix (srcIdx2 σ m1 m2) (srcIdx1 σ m0 m1) := by
    change matIn ((LinearEquiv.refl _ _).trans (LinearEquiv.funCongrLeft _ _ (srcIdx1 σ m0 m1)))
      ((LinearEquiv.refl _ _).trans (LinearEquiv.funCongrLeft _ _ (srcIdx2 σ m1 m2)))
      (Matrix.toLin' st.d1) = _
    rw [matIn_reindex, ZInQ.Manuscript.RC.Wiring.matIn_refl_toLin']
  have z2 : fd2 bZ = st.d2.submatrix id (srcIdx2 σ m1 m2) := by
    change matIn ((LinearEquiv.refl _ _).trans (LinearEquiv.funCongrLeft _ _ (srcIdx2 σ m1 m2)))
      ((LinearEquiv.refl _ _).trans (LinearEquiv.funCongrLeft _ _ (Equiv.refl (Fin m2))))
      (Matrix.toLin' st.d2) = _
    rw [matIn_reindex, ZInQ.Manuscript.RC.Wiring.matIn_refl_toLin']
    rfl
  exact H.cast (fd0_bc _ RM.b) (fd1_bc _ RM.b) (fd2_bc _ RM.b) z0 z1 z2

/-- `stageHE_at` for a retained model of any complex equal to `famCxRG`. Definition. -/
def stageHE_of_eq (s : ℕ)
    (αG : ZInQ.Manuscript.RC.SelmerComplex.GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [ZInQ.Manuscript.RC.CoefModules.IsOpenKer αG] (hloc : U.Loc2NHypR s αG)
    {m0 m1 m2 n : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0] (σ : N0 ≃ Fin n × Bool)
    (X : GCx (FamRing s F.b))
    (hX : X = ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.famCxRG U s αG hloc)
    (RM : HomotopyRetainedModel X (Fin m0) (Ix1 m0 m1 (Fin 2 × N0)) (Ix2 m1 m2 (Fin 2 × N0))
      (Fin m2))
    (eb : GHom (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.specCx U 0 s αG hloc)
      (stagedCx P₀ s T)) (heb : ∀ k, Function.Bijective (eb.f k k rfl))
    (st : CMState m0 m1 m2 (stagedCx P₀ s T) n) :
    HEqI ((fd0 RM.b).map (sgnEv (0 : Addr F.b) s).toRingHom)
      ((fd1 RM.b).map (sgnEv (0 : Addr F.b) s).toRingHom)
      ((fd2 RM.b).map (sgnEv (0 : Addr F.b) s).toRingHom)
      (st.d0.submatrix (srcIdx1 σ m0 m1) id)
      (st.d1.submatrix (srcIdx2 σ m1 m2) (srcIdx1 σ m0 m1))
      (st.d2.submatrix id (srcIdx2 σ m1 m2)) := by
  subst hX
  exact stageHE_at U P₀ T s αG hloc σ RM eb heb st

/-! ### The stage-HE glue output -/

section Output

open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG (augS IxA IxB padE0 padE1 padE2)
open ZInQ.Manuscript.RC.Limits (StageA stageEquiv)

variable {N0 : Type} [Fintype N0] [DecidableEq N0]
  (S : ZInQ.Contrib.OneProof.Ms7E3.HomotopyFamilySource F.b (Fin 2 × N0))

/-- The source's degree-zero matrix at a retained stage. PROVED. -/
theorem src_d0_eq {i : ℕ} (h : i ∈ S.G) :
    S.d0 i = (fd0 (S.RM i h).b).map (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA i F.b) := by
  unfold ZInQ.Contrib.OneProof.Ms7E3.HomotopyFamilySource.d0
  rw [dite_eq_left h]

/-- The source's degree-one matrix at a retained stage. PROVED. -/
theorem src_d1_eq {i : ℕ} (h : i ∈ S.G) :
    S.d1 i = (fd1 (S.RM i h).b).map (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA i F.b) := by
  unfold ZInQ.Contrib.OneProof.Ms7E3.HomotopyFamilySource.d1
  rw [dite_eq_left h]

/-- The source's degree-two matrix at a retained stage. PROVED. -/
theorem src_d2_eq {i : ℕ} (h : i ∈ S.G) :
    S.d2 i = (fd2 (S.RM i h).b).map (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA i F.b) := by
  unfold ZInQ.Contrib.OneProof.Ms7E3.HomotopyFamilySource.d2
  rw [dite_eq_left h]

variable [∀ s, DecidableEq (ZInQ.Manuscript.RC.SelmerComplex.Places C.K (P₀.S₀ s))]

/-- The σ-reindexed stage state's degree-zero matrix at stage `i`, moved to `StageA i` (zero at
`i = 0`). Definition. -/
def stageD0 (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) {m0 m1 m2 : ℕ}
    (σ : N0 ≃ Fin P₀.ps.length × Bool) (st0 : ∀ s, CMState m0 m1 m2 (stagedCx P₀ s ∅) 0)
    (zR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 1)
    (hzR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl (zR s i) = 0)
    (lamR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 2 →ₗ[StageRing s]
      StageRing s)
    (hlamR : ∀ s i,
      lamR s i ∘ₗ (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl = 0)
    (i : ℕ) : Matrix (Ix1 m0 m1 (Fin 2 × N0)) (Fin m0) (StageA i) :=
  if hi : 0 < i then
    ((ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.stageState P₀ h28 hI hi m0 m1 m2 (st0 i) (zR i)
      (hzR i) (lamR i) (hlamR i)).d0.submatrix (srcIdx1 σ m0 m1) id).map (stageEquiv i)
  else 0

/-- The σ-reindexed stage state's degree-one matrix at stage `i`, moved to `StageA i`.
Definition. -/
def stageD1 (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) {m0 m1 m2 : ℕ}
    (σ : N0 ≃ Fin P₀.ps.length × Bool) (st0 : ∀ s, CMState m0 m1 m2 (stagedCx P₀ s ∅) 0)
    (zR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 1)
    (hzR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl (zR s i) = 0)
    (lamR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 2 →ₗ[StageRing s]
      StageRing s)
    (hlamR : ∀ s i,
      lamR s i ∘ₗ (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl = 0)
    (i : ℕ) : Matrix (Ix2 m1 m2 (Fin 2 × N0)) (Ix1 m0 m1 (Fin 2 × N0)) (StageA i) :=
  if hi : 0 < i then
    ((ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.stageState P₀ h28 hI hi m0 m1 m2 (st0 i) (zR i)
      (hzR i) (lamR i) (hlamR i)).d1.submatrix (srcIdx2 σ m1 m2) (srcIdx1 σ m0 m1)).map
      (stageEquiv i)
  else 0

/-- The σ-reindexed stage state's degree-two matrix at stage `i`, moved to `StageA i`.
Definition. -/
def stageD2 (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) {m0 m1 m2 : ℕ}
    (σ : N0 ≃ Fin P₀.ps.length × Bool) (st0 : ∀ s, CMState m0 m1 m2 (stagedCx P₀ s ∅) 0)
    (zR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 1)
    (hzR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl (zR s i) = 0)
    (lamR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 2 →ₗ[StageRing s]
      StageRing s)
    (hlamR : ∀ s i,
      lamR s i ∘ₗ (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl = 0)
    (i : ℕ) : Matrix (Fin m2) (Ix2 m1 m2 (Fin 2 × N0)) (StageA i) :=
  if hi : 0 < i then
    ((ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.stageState P₀ h28 hI hi m0 m1 m2 (st0 i) (zR i)
      (hzR i) (lamR i) (hlamR i)).d2.submatrix id (srcIdx2 σ m1 m2)).map (stageEquiv i)
  else 0

/-- The disk blocks at stage `i`. Definition. -/
def stageBlk (σ : N0 ≃ Fin P₀.ps.length × Bool) (i : ℕ) (v : N0) :
    Matrix (Fin 2) (Fin 2) (StageA i) :=
  (stageDiskBlk P₀ i (σ v).1 (σ v).2).map (stageEquiv i)

/-- **The stage-HE glue** (the output 1564904b's `exists_shape_smith2` consumes, with the padded
source equations `hsrc0/1/2` of the relaxed source as named hypotheses): on a set `G` of retained
positive stages whose source complexes are `famCxRG` and whose base comparisons are degreewise
bijective, the σ-reindexed stage states `D` (moved to `StageA` along `stageEquiv`) are homotopy
equivalent to the padded source at each stage, square to zero, and carry the block clauses with
`blk i v = (stageDiskBlk P₀ i (σ v).1 (σ v).2).map (stageEquiv i)`. PROVED. -/
theorem stageHE_spec (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (G : Set ℕ) (hGS : ∀ i, i ∈ G → i ∈ S.G)
    (hG0 : ∀ i, i ∈ G → 0 < i)
    (αG : ∀ s, ZInQ.Manuscript.RC.SelmerComplex.GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [∀ s, ZInQ.Manuscript.RC.CoefModules.IsOpenKer (αG s)] (hloc : ∀ s, U.Loc2NHypR s (αG s))
    (hX : ∀ i, i ∈ G →
      S.X i = ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.famCxRG U i (αG i) (hloc i))
    (hbase : ∀ i, i ∈ G → ∃ e : GHom
      (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.specCx U 0 i (αG i) (hloc i))
      (stagedCx P₀ i (chainT P₀.pidx P₀.ps.length)), ∀ k, Function.Bijective (e.f k k rfl))
    (σ : N0 ≃ Fin P₀.ps.length × Bool)
    (st0 : ∀ s, CMState S.m0 S.m1 S.m2 (stagedCx P₀ s ∅) 0)
    (zR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 1)
    (hzR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl (zR s i) = 0)
    (lamR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 2 →ₗ[StageRing s]
      StageRing s)
    (hlamR : ∀ s i,
      lamR s i ∘ₗ (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl = 0)
    {Y0 Y1 Y2 Y3 K K' : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3]
    [Fintype K] [Fintype K'] [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3]
    [DecidableEq K] [DecidableEq K']
    (e0 : Fin S.m0 ≃ Y0) (e1 : IxA S ≃ Y1 ⊕ K) (e2 : IxB S ≃ (Y2 ⊕ K) ⊕ K')
    (e3 : Fin S.m2 ≃ Y3 ⊕ K')
    (a0 : ∀ i, Matrix Y1 Y0 (StageA i)) (a1 : ∀ i, Matrix Y2 Y1 (StageA i))
    (a2 : ∀ i, Matrix Y3 Y2 (StageA i))
    (hsrc0 : ∀ i, i ∈ G → ((S.d0 i).map (augS F.b i) : Matrix (IxA S) (Fin S.m0) _) =
      (padE0 (K := K) (a0 i)).submatrix e1 e0)
    (hsrc1 : ∀ i, i ∈ G → ((S.d1 i).map (augS F.b i) : Matrix (IxB S) (IxA S) _) =
      (padE1 (K := K) (K' := K') (a1 i)).submatrix e2 e1)
    (hsrc2 : ∀ i, i ∈ G → ((S.d2 i).map (augS F.b i) : Matrix (Fin S.m2) (IxB S) _) =
      (padE2 (K := K) (K' := K') (a2 i)).submatrix e3 e2) :
      ∀ i, i ∈ G →
        stageD1 P₀ h28 hI σ st0 zR hzR lamR hlamR i * stageD0 P₀ h28 hI σ st0 zR hzR lamR hlamR i
          = 0 ∧
        stageD2 P₀ h28 hI σ st0 zR hzR lamR hlamR i * stageD1 P₀ h28 hI σ st0 zR hzR lamR hlamR i
          = 0 ∧
        (stageD1 P₀ h28 hI σ st0 zR hzR lamR hlamR i).toBlocks₂₂ =
          Matrix.blockDiagonal (stageBlk P₀ σ i) ∧
        (stageD1 P₀ h28 hI σ st0 zR hzR lamR hlamR i).toBlocks₂₁ = 0 ∧
        (stageD0 P₀ h28 hI σ st0 zR hzR lamR hlamR i).toRows₂ = 0 ∧
        Nonempty (HEqI ((padE0 (K := K) (a0 i)).submatrix e1 e0)
          ((padE1 (K := K) (K' := K') (a1 i)).submatrix e2 e1)
          ((padE2 (K := K) (K' := K') (a2 i)).submatrix e3 e2)
          (stageD0 P₀ h28 hI σ st0 zR hzR lamR hlamR i)
          (stageD1 P₀ h28 hI σ st0 zR hzR lamR hlamR i)
          (stageD2 P₀ h28 hI σ st0 zR hzR lamR hlamR i)) ∧
        ∀ v, stageBlk P₀ σ i v = (stageDiskBlk P₀ i (σ v).1 (σ v).2).map (stageEquiv i) := by
  classical
  intro i hi
  let stS : ∀ i, 0 < i → CMState S.m0 S.m1 S.m2 (stagedCx P₀ i (chainT P₀.pidx P₀.ps.length))
      P₀.ps.length := fun i hi =>
    ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.stageState P₀ h28 hI hi S.m0 S.m1 S.m2 (st0 i)
      (zR i) (hzR i) (lamR i) (hlamR i)
  have hp := hG0 i hi
  simp only [stageD0, stageD1, stageD2, stageBlk, dite_eq_left hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => trivial⟩
  · rw [← Matrix.map_mul, Matrix.submatrix_mul_equiv, (stS i hp).h10]
    simp
  · rw [← Matrix.map_mul, Matrix.submatrix_mul_equiv, (stS i hp).h21]
    simp
  · rw [show (((stS i hp).d1.submatrix (srcIdx2 σ S.m1 S.m2) (srcIdx1 σ S.m0 S.m1)).map
        (stageEquiv i)).toBlocks₂₂ = (((stS i hp).d1.submatrix (srcIdx2 σ S.m1 S.m2)
        (srcIdx1 σ S.m0 S.m1)).toBlocks₂₂).map (stageEquiv i) from rfl,
      ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.stageState_B,
      Matrix.blockDiagonal_map _ _ (map_zero _)]
    rfl
  · rw [show (((stS i hp).d1.submatrix (srcIdx2 σ S.m1 S.m2) (srcIdx1 σ S.m0 S.m1)).map
        (stageEquiv i)).toBlocks₂₁ = (((stS i hp).d1.submatrix (srcIdx2 σ S.m1 S.m2)
        (srcIdx1 σ S.m0 S.m1)).toBlocks₂₁).map (stageEquiv i) from rfl,
      ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.stageState_T, Matrix.map_zero _ (map_zero _)]
  · rw [show (((stS i hp).d0.submatrix (srcIdx1 σ S.m0 S.m1) id).map (stageEquiv i)).toRows₂ =
        (((stS i hp).d0.submatrix (srcIdx1 σ S.m0 S.m1) id).toRows₂).map (stageEquiv i) from rfl,
      ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.stageState_Y, Matrix.map_zero _ (map_zero _)]
  · obtain ⟨eb, heb⟩ := hbase i hi
    have H := stageHE_of_eq U P₀ (chainT P₀.pidx P₀.ps.length) i (αG i) (hloc i) σ (S.X i)
      (hX i hi) (S.RM i (hGS i hi)) eb heb (stS i hp)
    have c0 : ((fd0 (S.RM i (hGS i hi)).b).map (sgnEv (0 : Addr F.b) i).toRingHom).map
        (stageEquiv i).toRingHom = (padE0 (K := K) (a0 i)).submatrix e1 e0 := by
      rw [← hsrc0 i hi, src_d0_eq S (hGS i hi), augS_famToStageA_map]
      rfl
    have c1 : ((fd1 (S.RM i (hGS i hi)).b).map (sgnEv (0 : Addr F.b) i).toRingHom).map
        (stageEquiv i).toRingHom = (padE1 (K := K) (K' := K') (a1 i)).submatrix e2 e1 := by
      rw [← hsrc1 i hi, src_d1_eq S (hGS i hi), augS_famToStageA_map]
      rfl
    have c2 : ((fd2 (S.RM i (hGS i hi)).b).map (sgnEv (0 : Addr F.b) i).toRingHom).map
        (stageEquiv i).toRingHom = (padE2 (K := K) (K' := K') (a2 i)).submatrix e3 e2 := by
      rw [← hsrc2 i hi, src_d2_eq S (hGS i hi), augS_famToStageA_map]
      rfl
    exact ⟨(H.map (stageEquiv i).toRingHom).cast c0 c1 c2 rfl rfl rfl⟩

/-- **The stage-HE glue, existential form** (the output 1564904b's `exists_shape_smith2`
consumes): `stageHE_spec` at the named witnesses `stageD0/1/2`, `stageBlk`. PROVED. -/
theorem exists_stageHE (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (G : Set ℕ) (hGS : ∀ i, i ∈ G → i ∈ S.G)
    (hG0 : ∀ i, i ∈ G → 0 < i)
    (αG : ∀ s, ZInQ.Manuscript.RC.SelmerComplex.GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [∀ s, ZInQ.Manuscript.RC.CoefModules.IsOpenKer (αG s)] (hloc : ∀ s, U.Loc2NHypR s (αG s))
    (hX : ∀ i, i ∈ G →
      S.X i = ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.famCxRG U i (αG i) (hloc i))
    (hbase : ∀ i, i ∈ G → ∃ e : GHom
      (ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.specCx U 0 i (αG i) (hloc i))
      (stagedCx P₀ i (chainT P₀.pidx P₀.ps.length)), ∀ k, Function.Bijective (e.f k k rfl))
    (σ : N0 ≃ Fin P₀.ps.length × Bool)
    (st0 : ∀ s, CMState S.m0 S.m1 S.m2 (stagedCx P₀ s ∅) 0)
    (zR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 1)
    (hzR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl (zR s i) = 0)
    (lamR : ∀ s i, (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).X 2 →ₗ[StageRing s]
      StageRing s)
    (hlamR : ∀ s i,
      lamR s i ∘ₗ (stagedCx P₀ s (insert (P₀.pidx i) (chainT P₀.pidx i))).d 1 2 rfl = 0)
    {Y0 Y1 Y2 Y3 K K' : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3]
    [Fintype K] [Fintype K'] [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3]
    [DecidableEq K] [DecidableEq K']
    (e0 : Fin S.m0 ≃ Y0) (e1 : IxA S ≃ Y1 ⊕ K) (e2 : IxB S ≃ (Y2 ⊕ K) ⊕ K')
    (e3 : Fin S.m2 ≃ Y3 ⊕ K')
    (a0 : ∀ i, Matrix Y1 Y0 (StageA i)) (a1 : ∀ i, Matrix Y2 Y1 (StageA i))
    (a2 : ∀ i, Matrix Y3 Y2 (StageA i))
    (hsrc0 : ∀ i, i ∈ G → ((S.d0 i).map (augS F.b i) : Matrix (IxA S) (Fin S.m0) _) =
      (padE0 (K := K) (a0 i)).submatrix e1 e0)
    (hsrc1 : ∀ i, i ∈ G → ((S.d1 i).map (augS F.b i) : Matrix (IxB S) (IxA S) _) =
      (padE1 (K := K) (K' := K') (a1 i)).submatrix e2 e1)
    (hsrc2 : ∀ i, i ∈ G → ((S.d2 i).map (augS F.b i) : Matrix (Fin S.m2) (IxB S) _) =
      (padE2 (K := K) (K' := K') (a2 i)).submatrix e3 e2) :
    ∃ (D0 : ∀ i, Matrix (IxA S) (Fin S.m0) (StageA i))
      (D1 : ∀ i, Matrix (IxB S) (IxA S) (StageA i))
      (D2 : ∀ i, Matrix (Fin S.m2) (IxB S) (StageA i))
      (blk : ∀ i, N0 → Matrix (Fin 2) (Fin 2) (StageA i)),
      ∀ i, i ∈ G →
        D1 i * D0 i = 0 ∧ D2 i * D1 i = 0 ∧
        (D1 i).toBlocks₂₂ = Matrix.blockDiagonal (blk i) ∧ (D1 i).toBlocks₂₁ = 0 ∧
        (D0 i).toRows₂ = 0 ∧
        Nonempty (HEqI ((padE0 (K := K) (a0 i)).submatrix e1 e0)
          ((padE1 (K := K) (K' := K') (a1 i)).submatrix e2 e1)
          ((padE2 (K := K) (K' := K') (a2 i)).submatrix e3 e2) (D0 i) (D1 i) (D2 i)) ∧
        ∀ v, blk i v = (stageDiskBlk P₀ i (σ v).1 (σ v).2).map (stageEquiv i) :=
  ⟨stageD0 P₀ h28 hI σ st0 zR hzR lamR hlamR, stageD1 P₀ h28 hI σ st0 zR hzR lamR hlamR,
    stageD2 P₀ h28 hI σ st0 zR hzR lamR hlamR, stageBlk P₀ σ,
    stageHE_spec U P₀ S h28 hI G hGS hG0 αG hloc hX hbase σ st0 zR hzR lamR hlamR e0 e1 e2 e3
      a0 a1 a2 hsrc0 hsrc1 hsrc2⟩

end Output

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageHE
