import ZInQKernel.Contrib.OneProof.R10Stages.Stages

/-!
# The stage data of (4.5) at an address with no unused prime, with no orientation input

Manuscript `diophantine_zq.tex`, tex 3912–3921 ((4.5) at the stages `i`, retained along the
ultrafilter), tex 4401–4406 (one fixed nonprincipal ultrafilter), tex 4150 (no chain at `U_x = ∅`).

* **`stagesOfRetainedOn`** (definition, `hstage` PROVED): `PackageStages45 c U P` from one
  `RetainedStage45` per stage of a `U`-large set `Gs`, whose model coordinates of `z_i(0)` and model
  differential are those of the stage matrices `c i` (the convention of
  `Ms4Final.stagesOfFibresOn` off the retained stages); `stagesOfRetainedOn_jay`,
  `stagesOfRetainedOn_stage` (PROVED);
* **`noChainStages`** (definition): the stage data on the stage matrices of the retained models of
  `C_∅`, from the retained models with the actual classes `L • zActOf (I t) (hA t)` of ONE anchored
  datum `H` at every stage (one base point `Pt`), the Kummer cycles of `Pt` and their lifted model
  coordinates. Its stage at `t + 1` is the split-norm stage of `H` at the conductor of the stage
  (`noChainStages_stage_a`, `noChainStages_stage_W`), its multiplier is `L`
  (`noChainStages_L`), and its Kummer coordinates are the given lifts (`noChainStages_jay`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open Matrix Filter
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage RetainedStage45)
open ZInQ.Manuscript.RC.BaseZeroAssembly (SplitNormStage)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.CloudB3E2.NormCochain (FullAnchor)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 NoChainE2Inputs st0Mat)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zActOf)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)
open scoped Classical

variable {m0 m1 m2 : ℕ}

/-! ### From retained stages on a `U`-large set -/

section Generic

variable {Gp : Type} [AddCommGroup Gp] {P : Gp} (c : ℕ → ChainMat LamI m0 m1 m2)
  (U : Ultrafilter ℕ) {Gs : Set ℕ} (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs) (L : ℤ) (hL : L ≠ 0)
  (R : ∀ s, s ∈ Gs → RetainedStage45 P L s (Fintype.card (cD1 m0 m1 0)) m0)

/-- **The stage data of (4.5) from retained stages on a `U`-large set** (tex 3912–3921,
4401–4406): at `s ∈ Gs` the split-norm stage, the Kummer coordinates and the witnesses of `R s`;
off `Gs` (a set outside the ultrafilter) the Kummer coordinates and witnesses are `0` and the stage
is that of one retained stage. PROVED (a constructor). -/
def stagesOfRetainedOn
    (hzeta : ∀ s (h : s ∈ Gs) a, (R s h).zeta (Fintype.equivFin (cD1 m0 m1 0) a) = stageZeta c s a)
    (hdC : ∀ s (h : s ∈ Gs) a b,
      (R s h).dC (Fintype.equivFin (cD1 m0 m1 0) a) b = stageD0 c s a b) :
    PackageStages45 c U P where
  L := L
  hL := hL
  stage := fun s => if h : s ∈ Gs then (R s h).S else (R _ hG.exists.choose_spec).S
  jay := fun s a => if h : s ∈ Gs then (R s h).jay (Fintype.equivFin (cD1 m0 m1 0) a) else 0
  vv := fun s => if h : s ∈ Gs then Classical.choose (R s h).exists_witness else 0
  hstage := hG.mono fun s hs a => by
    have h := Classical.choose_spec (R s hs).exists_witness (Fintype.equivFin (cD1 m0 m1 0) a)
    simp only [hs, ↓reduceDIte]
    generalize Classical.choose (R s hs).exists_witness = v at h ⊢
    have hrow : ((R s hs).dC *ᵥ v) (Fintype.equivFin (cD1 m0 m1 0) a) = (stageD0 c s *ᵥ v) a := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => by rw [hdC]
    rw [hzeta, hrow] at h
    exact h

/-- Its Kummer coordinates at a retained stage are those of the retained stage. PROVED. -/
theorem stagesOfRetainedOn_jay (hzeta hdC) {s : ℕ} (hs : s ∈ Gs) (a : cD1 m0 m1 0) :
    (stagesOfRetainedOn c U hG L hL R hzeta hdC).jay s a =
      (R s hs).jay (Fintype.equivFin (cD1 m0 m1 0) a) := by
  change (if h : s ∈ Gs then (R s h).jay (Fintype.equivFin (cD1 m0 m1 0) a) else 0) = _
  rw [dite_eq_left hs]

/-- Its split-norm stage at a retained stage is that of the retained stage. PROVED. -/
theorem stagesOfRetainedOn_stage (hzeta hdC) {s : ℕ} (hs : s ∈ Gs) :
    (stagesOfRetainedOn c U hG L hL R hzeta hdC).stage s = (R s hs).S := by
  change (if h : s ∈ Gs then (R s h).S else (R _ hG.exists.choose_spec).S) = _
  rw [dite_eq_left hs]

/-- Its multiplier is `L`. PROVED (definitional). -/
theorem stagesOfRetainedOn_L (hzeta hdC) : (stagesOfRetainedOn c U hG L hL R hzeta hdC).L = L :=
  rfl

end Generic

/-! ### The no-chain stages -/

section NoChain

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily}

/-- **The data of the no-chain stages** (tex 3895–3921, 4150, 4391–4451): `U`-many positive retained
stages with their retained models of `C_∅` lifted by the stage matrices `c`; at each retained stage
`t + 1` the stage's Heegner inputs, the anchor of ONE datum `H` (with its norm relations, the
admissibility and the splitting at the conductor of the stage), the class of the model is
`L • zActOf (I t) (hA t)`, the base point of `H` is `Pt`, and a Kummer cycle of `Pt` with lifted
model coordinates. Kind: definition (data). -/
structure NoChainStageData (N : NoChainPres C D F x G.toFamily) (U : Ultrafilter ℕ)
    (c : ℕ → ChainMat LamI m0 m1 m2) (H : HeegnerPointData (Ecurve ℓ))
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) (L : ℤ) : Type 1 where
  /-- the retained stages -/
  Gs : Set ℕ
  /-- they are `U`-many -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs
  /-- they are positive -/
  hpos : ∀ s ∈ Gs, 0 < s
  /-- the retained models of `C_∅` -/
  st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (cx0 N s) 0
  /-- the stage matrices lift them -/
  hc : ∀ s (h : s ∈ Gs), c s = stageLift s (st0Mat (st s h))
  /-- the Heegner inputs of the stages -/
  I : ∀ t, t + 1 ∈ Gs → NoChainE2Inputs N t
  /-- the anchor of the datum `H` for the stage's parametrization, embedding and identification -/
  hAnc : ∀ t (h : t + 1 ∈ Gs), FullAnchor (Ecurve ℓ) C.K (I t h).cp (I t h).emb (I t h).κ H
  /-- the norm relations (4.1) of `H` -/
  hN : H.NormRelations
  /-- `(1, d)` is admissible for `H`, `d` the conductor of the stage -/
  hadm : ∀ t (h : t + 1 ∈ Gs), H.Admissible 1 (I t h).d
  /-- `d` splits in `K` -/
  hspl : ∀ t (h : t + 1 ∈ Gs), jacobiSym H.DK (I t h).d = 1
  /-- the base point of `H` is `Pt` at every stage -/
  hPt : ∀ t (h : t + 1 ∈ Gs), anchorBasePoint (hAnc t h) = Pt
  /-- the class of the retained model is `L • zActOf` of the anchored datum -/
  hz : ∀ t (h : t + 1 ∈ Gs), (st (t + 1) h).z = L • zActOf (I t h) (hAnc t h)
  /-- the Kummer cycle of `Pt` -/
  J : ∀ t (h : t + 1 ∈ Gs), NcJCycle (I t h) Pt
  /-- its lifted model coordinates -/
  jay : ∀ t, t + 1 ∈ Gs → Fin (Fintype.card (cD1 m0 m1 0)) → ℤ_[2]
  /-- they are the model coordinates of the Kummer cycle -/
  hjay : ∀ t (h : t + 1 ∈ Gs) k, (MsHeegnerStages.CMState.fibre0 (st (t + 1) h)).R.p.f 1 1 rfl
    ((letI := (fib0 (t + 1)).toAlgebra
      (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1).symm)
      (((J t h).jG, (J t h).jU, (J t h).jL) : selT (ncFibreData N (t + 1)) 1))
      ((Fintype.equivFin (cD1 m0 m1 0)).symm k) =
    Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay t h k)

variable {U : Ultrafilter ℕ} {c : ℕ → ChainMat LamI m0 m1 m2} {H : HeegnerPointData (Ecurve ℓ)}
  {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} {L : ℤ}
  (B : NoChainStageData N U c H Pt L) (hh : F.h x = 1)

/-- **The retained stages of the no-chain stage data** (definition): at `t + 1` the retained stage
`ncRetained`; the stage `0` is not retained. -/
def NoChainStageData.retained :
    ∀ s, s ∈ B.Gs → RetainedStage45 Pt L s (Fintype.card (cD1 m0 m1 0)) m0
  | 0, h => (lt_irrefl 0 (B.hpos 0 h)).elim
  | t + 1, h => ncRetained (B.I t h) (B.hAnc t h) B.hN (B.hadm t h) (B.hspl t h) hh (B.hPt t h) L c
      (B.st (t + 1) h) (B.hc (t + 1) h) (B.hz t h) (B.J t h) (B.jay t h) (B.hjay t h)

/-- Their model coordinates of `z_s(0)` are the stage matrices' (`stageZeta`). PROVED. -/
theorem NoChainStageData.retained_zeta :
    ∀ s (h : s ∈ B.Gs) a,
      (B.retained hh s h).zeta (Fintype.equivFin (cD1 m0 m1 0) a) = stageZeta c s a
  | 0, h, _ => (lt_irrefl 0 (B.hpos 0 h)).elim
  | _ + 1, _, a => by
    change stageZeta c _ ((Fintype.equivFin (cD1 m0 m1 0)).symm
      (Fintype.equivFin (cD1 m0 m1 0) a)) = _
    rw [Equiv.symm_apply_apply]

/-- Their model differentials are the stage matrices' (`stageD0`). PROVED. -/
theorem NoChainStageData.retained_dC :
    ∀ s (h : s ∈ B.Gs) a b,
      (B.retained hh s h).dC (Fintype.equivFin (cD1 m0 m1 0) a) b = stageD0 c s a b
  | 0, h, _, _ => (lt_irrefl 0 (B.hpos 0 h)).elim
  | _ + 1, _, a, b => by
    change stageD0 c _ ((Fintype.equivFin (cD1 m0 m1 0)).symm
      (Fintype.equivFin (cD1 m0 m1 0) a)) b = _
    rw [Equiv.symm_apply_apply]

/-- **The stage data of (4.5) at an address with no unused prime** (tex 3895–3921, 4150,
4391–4451): `stagesOfRetainedOn` at the retained stages of `B`, with the multiplier `L ≠ 0`.
Definition. -/
def noChainStages (hL : L ≠ 0) : PackageStages45 c U Pt :=
  stagesOfRetainedOn c U B.hG L hL (B.retained hh) (B.retained_zeta hh) (B.retained_dC hh)

/-- Its multiplier is `L`. PROVED (definitional). -/
theorem noChainStages_L (hL : L ≠ 0) : (noChainStages B hh hL).L = L :=
  rfl

/-- **Its Kummer coordinates at a retained stage `t + 1` are the given lifts.** PROVED. -/
theorem noChainStages_jay (hL : L ≠ 0) {t : ℕ} (h : t + 1 ∈ B.Gs) (a : cD1 m0 m1 0) :
    (noChainStages B hh hL).jay (t + 1) a = B.jay t h (Fintype.equivFin (cD1 m0 m1 0) a) :=
  stagesOfRetainedOn_jay c U B.hG L hL (B.retained hh) (B.retained_zeta hh) (B.retained_dC hh)
    h a

/-- **Its trace coefficient at a retained stage `t + 1` is `a_d`**, `d` the conductor of the
stage. PROVED. -/
theorem noChainStages_stage_a (hL : L ≠ 0) {t : ℕ} (h : t + 1 ∈ B.Gs) :
    ((noChainStages B hh hL).stage (t + 1)).a = (Ecurve ℓ).LFunction (B.I t h).d := by
  rw [noChainStages, stagesOfRetainedOn_stage c U B.hG L hL (B.retained hh) (B.retained_zeta hh)
    (B.retained_dC hh) h]
  exact ncStage_a (B.I t h) (B.hAnc t h) B.hN (B.hadm t h) (B.hspl t h) (B.hPt t h)

/-- **Its weighted point at a retained stage `t + 1` is the weighted point of `H` at `d`.**
PROVED. -/
theorem noChainStages_stage_W (hL : L ≠ 0) {t : ℕ} (h : t + 1 ∈ B.Gs) :
    ((noChainStages B hh hL).stage (t + 1)).W = stageW (B.hAnc t h) (B.hadm t h) := by
  rw [noChainStages, stagesOfRetainedOn_stage c U B.hG L hL (B.retained hh) (B.retained_zeta hh)
    (B.retained_dC hh) h]
  exact ncStage_W (B.I t h) (B.hAnc t h) B.hN (B.hadm t h) (B.hspl t h) (B.hPt t h)

/-- **The retained boundary in the limit** (`PackageStages45.limit_identity_rat` at the no-chain
stages): the central cycle of the limit model is `L m` times the limit Kummer coordinates plus a
central boundary. PROVED. -/
theorem noChainStages_limit (hL : L ≠ 0) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    toQ (ZInQ.Manuscript.RC.Limits.ulimVec U (stageZeta c)) =
      ((L : ℚ_[2]) * ((noChainStages B hh hL).mu : ℚ_[2])) •
          toQ (ZInQ.Manuscript.RC.Limits.ulimVec U (noChainStages B hh hL).jay) +
        (ZInQ.Manuscript.RC.Limits.ulimMat U (stageD0 c)).map PadicInt.Coe.ringHom *ᵥ
          toQ (ZInQ.Manuscript.RC.Limits.ulimVec U (noChainStages B hh hL).vv) :=
  (noChainStages B hh hL).limit_identity_rat hU

end NoChain

end ZInQ.Contrib.OneProof.R10Stages
