import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Core
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreStageCanonical
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreLocalFacts
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycleGlobal
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycle
import ZInQKernel.Contrib.OneProof.Ms2Heegner.StageCoherence
import ZInQKernel.Contrib.OneProof.Ms3Coherence.TraceBridge
import ZInQKernel.Contrib.OneProof.Ms3Coherence.Anchor

/-!
# Rank 10: the base-zero stages at the chain address `0` (the stages of (4.5) on `P₀`)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-central-specialization` (tex 3895–3925: "the
split norm relation gives an actual finite-stage boundary `z_i(0) − L m_i j_i(b_h) = d v_i`"), at
the base `h_0 = 1` of a chain address (tex 4142–4194), in the coordinates of the package's own
stage matrices (Lemma `ex:limits-inner-limit`, tex 4391–4451); one orientation, so one base point
along the ultrafilter (tex 2914–2917).

Over an address package `A` at the address `0` (its presentation `P₀ = A.P`), the stage data
`PackageStages45 A.pre.mats U Pt` on the package's stage matrices **on the nose**, from one
`FibreStageInputs` per stage of a `U`-large set of retained stages (`ofStageFibresOn`, main's
`PackageStages45.ofStageFibres` on a subset; `Ms2Heegner.fibreStageInputsOfE2`, `L = 1`), from:

* `hPt : ∀ᶠ s in U, ∀ t hs, t + 1 = s → anchorBasePoint (A.I t hs).anchor = Pt` (one base point
  along `U`), discharged from the Gross orientation (`exists_eventually_oriented`: the orientation
  at conductor one is a class mod `2N`, constant along `U`; `anchorBasePoint_eq_of_oriented`);
* `hadm`, `hspl` (admissibility / splitting of the stage conductor; at the address `0`,
  `Ms3Coherence.admissible_of_anchor` / `split_of_anchor`), `hpos` (positive retained stages);
* `J`: a Kummer cycle `j_{t+1}(b₁)` of `Pt` at every stage (`ChainJ`: BPK_P₀'s cycle, or main's
  `exists_jCycle`). The norm relations of the stage data are PROVED (`datum_normRelations`).

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages.ChainP0

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.BaseZeroAssembly (SplitNormStage)
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms3Coherence (OrientedAtOne)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop E2ChainInputsS.neZero_d

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  (A : AddrCore C D F 0 Ψ U hU h28 hI)

/-- **A Kummer cycle `j_{t+1}(b₁)` of a point on the fibre cone of `C_∅` at the stage `t + 1`**
(tex 3912–3918): a cone cycle whose global class is the Kummer class of the point. Data. -/
structure ChainJ (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) (t : ℕ) (hs : t + 1 ∈ A.Gs) :
    Type 1 where
  /-- the global part -/
  jG : (stageFibreData A.P (t + 1)).G.X 1
  /-- the local-condition part -/
  jU : (stageFibreData A.P (t + 1)).U.X 1
  /-- the local part -/
  jL : (stageFibreData A.P (t + 1)).L.X 0
  hjG : (stageFibreData A.P (t + 1)).G.d 1 2 rfl jG = 0
  hjU : (stageFibreData A.P (t + 1)).U.d 1 2 rfl jU = 0
  hj : (stageFibreData A.P (t + 1)).res.f 1 1 rfl jG - (stageFibreData A.P (t + 1)).ι.f 1 1 rfl jU =
    (stageFibreData A.P (t + 1)).L.d 0 1 rfl jL
  /-- its class is the Kummer class of the point -/
  hjcls : fibCls A.P (t + 1) jG = fibKummer A.P t (A.I t hs) Pt

/-! ### One stage -/

omit [(Ecurve ℓ).IsElliptic] in
/-- The second component of a chosen witness (helper). PROVED. -/
theorem choose_snd_fst {α : Type} {P Q : α → Prop} {R : ∀ a, P a → Prop}
    (h : ∃ a, ∃ hp : P a, Q a ∧ R a hp) : Q (Classical.choose h) :=
  (Classical.choose_spec h).snd.1

/-- **The norm relations of the stage's anchored datum** (4.1) (tex 2914–2936): main's
`E2ChainInputsS.datum` is chosen from `gx_step_heegner_at`, whose conclusion carries them. PROVED. -/
theorem datum_normRelations {Fam : Family} {x : Addr Fam.b}
    {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q} {P : StagedPresentation C D Fam x G.toFamily}
    {t : ℕ} (I : E2ChainInputsS P t) : I.datum.NormRelations := by
  unfold E2ChainInputsS.datum
  exact choose_snd_fst _

section Stage

variable {A} {t : ℕ} (hs : t + 1 ∈ A.Gs) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
  (hPt : anchorBasePoint (A.I t hs).anchor = Pt)
  (hadm : (A.I t hs).datum.Admissible 1 (A.I t hs).d)
  (hspl : jacobiSym (A.I t hs).datum.DK (A.I t hs).d = 1)

include hPt hadm hspl in
/-- **The split-norm stage of the stage's anchored datum at its conductor**, read at the common
base point `Pt` (tex 2914–2936, 3895–3911). Definition. -/
def stageAt : SplitNormStage Pt :=
  hPt ▸ splitNormStageOfAnchor (datum_normRelations (A.I t hs)) (A.I t hs).anchor (A.I t hs).d
    hadm hspl

/-- Its weighted point is the stage point `W_r` of the datum. PROVED. -/
theorem stageAt_W : (stageAt hs hPt hadm hspl).W = stageW (A.I t hs).anchor hadm := by
  subst hPt
  exact (splitNormStageOfAnchor_W (datum_normRelations (A.I t hs)) (A.I t hs).anchor (A.I t hs).d
    hadm hspl).1

/-- Its trace coefficient is `a_d`. PROVED. -/
theorem stageAt_a : (stageAt hs hPt hadm hspl).a = (Ecurve ℓ).LFunction (A.I t hs).d := by
  subst hPt
  exact splitNormStageOfAnchor_a (datum_normRelations (A.I t hs)) (A.I t hs).anchor (A.I t hs).d
    hadm hspl

/-- **The coherence of the stage's E2 inputs with the split-norm stage** (tex 2914–2936): the
trace of lane E2's actual point is the weighted point, for the same anchored datum. PROVED. -/
theorem coherence_stageAt : E2TraceCoherence t (A.I t hs) (stageAt hs hPt hadm hspl).W := by
  rw [stageAt_W]
  exact ZInQ.Contrib.OneProof.Ms3Coherence.actualTrace_actualPt_zero_eq (A.I t hs) rfl hadm

/-- **Lifted model coordinates of a Kummer cycle** (chosen lifts to `ℤ₂`). Definition. -/
def jayOf (J : ChainJ A Pt t hs) : Fin (Fintype.card (cD1 A.pre.m0 A.pre.m1 0)) → ℤ_[2] :=
  fun k => Classical.choose (Ideal.Quotient.mk_surjective (I := twoAdicStage (t + 1))
    ((CMState.fibre0 (A.pre.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData A.P (t + 1)) 1).symm)
        ((J.jG, J.jU, J.jL) : selT (stageFibreData A.P (t + 1)) 1))
      ((Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0)).symm k)))

/-- They lift the model coordinates. PROVED. -/
theorem jayOf_spec (J : ChainJ A Pt t hs) (k : Fin (Fintype.card (cD1 A.pre.m0 A.pre.m1 0))) :
    (CMState.fibre0 (A.pre.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData A.P (t + 1)) 1).symm)
        ((J.jG, J.jU, J.jL) : selT (stageFibreData A.P (t + 1)) 1))
      ((Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0)).symm k) =
    Ideal.Quotient.mk (twoAdicStage (t + 1)) (jayOf hs J k) :=
  (Classical.choose_spec (Ideal.Quotient.mk_surjective (I := twoAdicStage (t + 1))
    ((CMState.fibre0 (A.pre.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData A.P (t + 1)) 1).symm)
        ((J.jG, J.jU, J.jL) : selT (stageFibreData A.P (t + 1)) 1))
      ((Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0)).symm k)))).symm

include hPt hadm hspl in
/-- **The fibre inputs of one retained stage** (main's `fibreStageInputsOfE2` at `h_0 = 1`, the
local facts PROVED, `hzcls` from `coherence_stageAt`, `L = 1`). Definition. -/
def fibAt (J : ChainJ A Pt t hs) : FibreStageInputs Pt 1 A.pre hs :=
  fibreStageInputsOfE2 (Family.h_zero F) A.I A.pre hs (stageAt hs hPt hadm hspl)
    (coherence_stageAt hs hPt hadm hspl) (FibreStageInputs.honto_proved A.pre hs)
    (FibreStageInputs.hinj_proved A.pre hs) J.jG J.jU J.jL J.hjG J.hjU J.hj J.hjcls
    (jayOf hs J) (jayOf_spec hs J)

end Stage

/-! ### The stage data from fibre stages on a `U`-large set of retained stages -/

/-- **The stage data of (4.5) from fibre stages on a `U`-large subset `G'` of the retained stages**
(main's `PackageStages45.ofStageFibres`, with the inputs given on `G' ⊆ A.Gs` only; every field
is read along `U`). Definition (a constructor; `hstage` PROVED as in main). -/
def ofStageFibresOn {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (G' : Set ℕ)
    (hG' : ∀ᶠ s in (U : Filter ℕ), s ∈ G') (hsub : ∀ s ∈ G', s ∈ A.Gs)
    (stage : ℕ → SplitNormStage Pt)
    (I : ∀ s (hs : s ∈ G'), FibreStageInputs Pt 1 A.pre (hsub s hs))
    (hS : ∀ s (hs : s ∈ G'), (I s hs).S = stage s) : PackageStages45 A.pre.mats U Pt where
  L := 1
  hL := one_ne_zero
  stage := stage
  jay := fun s a => if hs : s ∈ G' then
    (I s hs).toRetained.jay (Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0) a) else 0
  vv := fun s => if hs : s ∈ G' then Classical.choose (I s hs).toRetained.exists_witness else 0
  hstage := hG'.mono fun s hs a => by
    have h := Classical.choose_spec (I s hs).toRetained.exists_witness
      (Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0) a)
    simp only [hs, ↓reduceDIte]
    generalize Classical.choose (I s hs).toRetained.exists_witness = v at h ⊢
    have hrow : ((I s hs).toRetained.dC.mulVec v)
        (Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0) a) =
        ((stageD0 A.pre.mats s).mulVec v) a := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => by rw [FibreStageInputs.toRetained_dC]
    have hSa : (I s hs).toRetained.S.a = (stage s).a := by
      change (I s hs).S.a = _
      rw [hS s hs]
    rw [FibreStageInputs.toRetained_zeta, hrow, hSa] at h
    exact h

/-! ### All stages -/

section All

variable (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)

/-- The retained stages at which the stage datum has the base point `Pt`. Definition. -/
def goodSet : Set ℕ :=
  {s | s ∈ A.Gs ∧ ∀ t (hs : t + 1 ∈ A.Gs), t + 1 = s → anchorBasePoint (A.I t hs).anchor = Pt}

variable (hPt : ∀ᶠ s in (U : Filter ℕ),
    ∀ t (hs : t + 1 ∈ A.Gs), t + 1 = s → anchorBasePoint (A.I t hs).anchor = Pt)
  (hadm : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).datum.Admissible 1 (A.I t hs).d)
  (hspl : ∀ t (hs : t + 1 ∈ A.Gs), jacobiSym (A.I t hs).datum.DK (A.I t hs).d = 1)
  (hpos : ∀ s ∈ A.Gs, 0 < s)
  (J : ∀ t (hs : t + 1 ∈ A.Gs), ChainJ A Pt t hs)

include hPt in
/-- It is `U`-large. PROVED. -/
theorem goodSet_eventually : ∀ᶠ s in (U : Filter ℕ), s ∈ goodSet A Pt :=
  A.hG.and hPt

include hadm hspl hpos J in
/-- The fibre inputs at the good stages. Definition. -/
def fibGood : ∀ s (hs : s ∈ goodSet A Pt), FibreStageInputs Pt 1 A.pre hs.1
  | 0, hs => absurd (hpos 0 hs.1) (lt_irrefl 0)
  | t + 1, hs => fibAt hs.1 (hs.2 t hs.1 rfl) (hadm t hs.1) (hspl t hs.1) (J t hs.1)

include hPt hadm hspl hpos J

/-- The split-norm stages: those of the good stages, and of a fixed good stage elsewhere.
Definition. -/
def stageP0 (s : ℕ) : SplitNormStage Pt :=
  if hs : s ∈ goodSet A Pt then (fibGood A Pt hadm hspl hpos J s hs).S
  else (fibGood A Pt hadm hspl hpos J _ (goodSet_eventually A Pt hPt).exists.choose_spec).S

/-- **The stage data of (4.5) on the package's own stage matrices at the chain address `0`**
(tex 3895–3925, 4391–4451): `PackageStages45 A.pre.mats U Pt` with `L = 1`. Definition. -/
def stagesP0 : PackageStages45 A.pre.mats U Pt :=
  ofStageFibresOn A (goodSet A Pt) (goodSet_eventually A Pt hPt) (fun _ hs => hs.1)
    (stageP0 A Pt hPt hadm hspl hpos J) (fibGood A Pt hadm hspl hpos J) (fun s hs => by
      simp only [stageP0, hs, ↓reduceDIte])

/-- Its multiplier is `L = 1`. PROVED (`rfl`). -/
theorem stagesP0_L : (stagesP0 A Pt hPt hadm hspl hpos J).L = 1 := rfl

/-- Its stage at a good stage `t + 1` is the split-norm stage of the stage's datum. PROVED. -/
theorem stagesP0_stage {t : ℕ} (hs : t + 1 ∈ goodSet A Pt) :
    (stagesP0 A Pt hPt hadm hspl hpos J).stage (t + 1) =
      stageAt hs.1 (hs.2 t hs.1 rfl) (hadm t hs.1) (hspl t hs.1) := by
  change stageP0 A Pt hPt hadm hspl hpos J (t + 1) = _
  unfold stageP0
  split_ifs
  rfl

/-- Its weighted point at a good stage `t + 1` is the stage point `W_r` of the datum. PROVED. -/
theorem stagesP0_stage_W {t : ℕ} (hs : t + 1 ∈ goodSet A Pt) :
    ((stagesP0 A Pt hPt hadm hspl hpos J).stage (t + 1)).W =
      stageW (A.I t hs.1).anchor (hadm t hs.1) := by
  rw [stagesP0_stage A Pt hPt hadm hspl hpos J hs]
  exact stageAt_W hs.1 (hs.2 t hs.1 rfl) (hadm t hs.1) (hspl t hs.1)

/-- Its trace coefficient at a good stage `t + 1` is `a_d`. PROVED. -/
theorem stagesP0_stage_a {t : ℕ} (hs : t + 1 ∈ goodSet A Pt) :
    ((stagesP0 A Pt hPt hadm hspl hpos J).stage (t + 1)).a =
      (Ecurve ℓ).LFunction (A.I t hs.1).d := by
  rw [stagesP0_stage A Pt hPt hadm hspl hpos J hs]
  exact stageAt_a hs.1 (hs.2 t hs.1 rfl) (hadm t hs.1) (hspl t hs.1)

/-- Its Kummer coordinates at a good stage `t + 1` are the lifted model coordinates of the cycle
`J`. PROVED. -/
theorem stagesP0_jay {t : ℕ} (hs : t + 1 ∈ goodSet A Pt) (a : cD1 A.pre.m0 A.pre.m1 0) :
    (stagesP0 A Pt hPt hadm hspl hpos J).jay (t + 1) a =
      jayOf hs.1 (J t hs.1) (Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0) a) := by
  change (if h : t + 1 ∈ goodSet A Pt then
      (fibGood A Pt hadm hspl hpos J (t + 1) h).toRetained.jay
        (Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0) a) else 0) = _
  split_ifs
  rfl

end All

/-! ### One base point along `U` from the orientation (route (b)) -/

section Orientation

variable (cp : CSTParam (Ecurve ℓ)) (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
  (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
  (hcp : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).cp = cp)
  (hemb : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).emb = emb)
  (hκ : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).κ = κ)

omit [(Ecurve ℓ).IsElliptic] in
/-- The orientation at conductor one only depends on `β mod 2N`. PROVED. -/
theorem orientedAtOne_congr {p : CSTParam (Ecurve ℓ)}
    {ι : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {H : ZInQ.Manuscript.RC.PrintsArith.HeegnerPointData (Ecurve ℓ)} {β β' : ℤ}
    (h : β ≡ β' [ZMOD 2 * (ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) : ℤ)])
    (hO : OrientedAtOne C.K p ι β H) : OrientedAtOne C.K p ι β' H := by
  obtain ⟨A', B, C', hF, hB, hy⟩ := hO
  exact ⟨A', B, C', hF, hB.trans h, hy⟩

include hcp hemb hκ in
/-- The stage's anchor, read with the common `(cp, emb, κ)`. PROVED. -/
theorem anchorAt (t : ℕ) (hs : t + 1 ∈ A.Gs) :
    FullAnchor (Ecurve ℓ) C.K cp emb κ (A.I t hs).datum := by
  rw [← hcp t hs, ← hemb t hs, ← hκ t hs]
  exact (A.I t hs).anchor

include hcp hemb hκ in
/-- **One orientation class along `U`** (pigeonhole over `ℤ/2N`: every anchored datum is oriented
at some `β`, `exists_orientedAtOne`, and the classes mod `2N` take finitely many values).
PROVED. -/
theorem exists_eventually_oriented
    (hN0 : 0 < ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ)) :
    ∃ β : ℤ, ∀ᶠ s in (U : Filter ℕ), ∀ t (hs : t + 1 ∈ A.Gs), t + 1 = s →
      OrientedAtOne C.K cp emb β (A.I t hs).datum := by
  have : NeZero (2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ)) := ⟨by omega⟩
  let f : ℕ → ZMod (2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ)) := fun s =>
    if hs : s - 1 + 1 ∈ A.Gs then
      (((ZInQ.Contrib.OneProof.Ms3Coherence.exists_orientedAtOne
        (anchorAt A cp emb κ hcp hemb hκ (s - 1) hs)).choose : ℤ) :
          ZMod (2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ)))
    else 0
  obtain ⟨i, hi⟩ := Ultrafilter.eq_pure_of_finite (U.map f)
  have hev : ∀ᶠ s in (U : Filter ℕ), f s = i := by
    have : ({i} : Set _) ∈ U.map f := by rw [hi]; exact Set.mem_singleton i
    exact Ultrafilter.mem_map.mp this
  refine ⟨((i.val : ℕ) : ℤ), hev.mono fun s hfs t hs hts => ?_⟩
  subst hts
  have hs' : t + 1 - 1 + 1 ∈ A.Gs := by simpa using hs
  have hf : f (t + 1) = (((ZInQ.Contrib.OneProof.Ms3Coherence.exists_orientedAtOne
      (anchorAt A cp emb κ hcp hemb hκ t hs)).choose : ℤ) :
        ZMod (2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))) := by
    simp only [f, hs', ↓reduceDIte]
  have hβ := (ZInQ.Contrib.OneProof.Ms3Coherence.exists_orientedAtOne
    (anchorAt A cp emb κ hcp hemb hκ t hs)).choose_spec
  refine orientedAtOne_congr ?_ hβ
  have h1 : (((ZInQ.Contrib.OneProof.Ms3Coherence.exists_orientedAtOne
      (anchorAt A cp emb κ hcp hemb hκ t hs)).choose : ℤ) :
        ZMod (2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))) =
      ((((i.val : ℕ) : ℤ)) : ZMod (2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))) := by
    rw [← hf, hfs]
    simp
  have h2 := (ZMod.intCast_eq_intCast_iff _ _ _).mp h1
  exact_mod_cast h2

include hcp hemb hκ in
/-- **One base point along `U` from the Gross orientation** (tex 2914–2917; Gross 1984 through
main's `GrossHeegnerOrbitOrientation`, `anchorBasePoint_eq_of_oriented`). PROVED. -/
theorem exists_eventually_basePoint
    (hG : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hcop : Nat.Coprime (ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))
      (NumberField.discr C.K).natAbs)
    (hN0 : 0 < ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))
    (hpos : ∀ s ∈ A.Gs, 0 < s) :
    ∃ Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point, ∀ᶠ s in (U : Filter ℕ),
      ∀ t (hs : t + 1 ∈ A.Gs), t + 1 = s → anchorBasePoint (A.I t hs).anchor = Pt := by
  obtain ⟨β, hβ⟩ := exists_eventually_oriented A cp emb κ hcp hemb hκ hN0
  obtain ⟨s₀, hs₀G, hs₀β⟩ := (A.hG.and hβ).exists
  obtain ⟨t₀, rfl⟩ : ∃ t₀, t₀ + 1 = s₀ := ⟨s₀ - 1, Nat.succ_pred_eq_of_pos (hpos s₀ hs₀G)⟩
  refine ⟨anchorBasePoint (A.I t₀ hs₀G).anchor, (A.hG.and hβ).mono fun s hs t ht hts => ?_⟩
  have e1 := ZInQ.Contrib.OneProof.Ms3Coherence.anchorBasePoint_congr (hcp t ht) (hemb t ht)
    (hκ t ht) (A.I t ht).anchor (anchorAt A cp emb κ hcp hemb hκ t ht)
  have e2 := ZInQ.Contrib.OneProof.Ms3Coherence.anchorBasePoint_congr (hcp t₀ hs₀G)
    (hemb t₀ hs₀G) (hκ t₀ hs₀G) (A.I t₀ hs₀G).anchor (anchorAt A cp emb κ hcp hemb hκ t₀ hs₀G)
  rw [e1, e2]
  exact ZInQ.Contrib.OneProof.Ms3Coherence.anchorBasePoint_eq_of_oriented hG hcop
    (anchorAt A cp emb κ hcp hemb hκ t₀ hs₀G) (anchorAt A cp emb κ hcp hemb hκ t ht)
    (hs₀β t₀ hs₀G rfl) (hs.2 t ht hts)

end Orientation

/-! ### Non-vacuity (rule 15) -/

omit [(Ecurve ℓ).IsElliptic] in
/-- The curve of the Kummer side is `E_ℓ` over `K` (so `Pt` is a point of `curveOver ℓ K`).
PROVED (`rfl`). -/
theorem curveOver_eq (C : TateCoef (Ecurve ℓ)) :
    ZInQ.Manuscript.RC.BaseZeroLeaf.curveOver ℓ C.K = (Ecurve ℓ).baseChange C.K := rfl

/-- **A Kummer cycle from main's `exists_jCycle`** (at `h_0 = 1`). Definition. -/
def jOfExists (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) (t : ℕ) (hs : t + 1 ∈ A.Gs) :
    ChainJ A Pt t hs :=
  let h := exists_jCycle (Family.h_zero F) A.I hs Pt
  { jG := h.choose
    jU := h.choose_spec.choose
    jL := h.choose_spec.choose_spec.choose
    hjG := h.choose_spec.choose_spec.choose_spec.1
    hjU := h.choose_spec.choose_spec.choose_spec.2.1
    hj := h.choose_spec.choose_spec.choose_spec.2.2.1
    hjcls := h.choose_spec.choose_spec.choose_spec.2.2.2 }

/-- **Non-vacuity at the chain address `0`** (rule 15: any address package at `0`, in particular
the headline's chain packages, `unusedAt F 0 ≠ ∅`): the stage conductors are the moving primes
(`d = θ_0(r_{t+1}) = r_{t+1}`), so admissibility and splitting come from the moving-prime facts;
the norm relations are PROVED; the Kummer cycles from `exists_jCycle`; one base point along `U`
from the Gross orientation (`exists_eventually_basePoint`); `hpos` named. PROVED. -/
theorem nonempty_stagesP0 (cp : CSTParam (Ecurve ℓ))
    (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
    (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (hcp : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).cp = cp)
    (hemb : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).emb = emb)
    (hκ : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).κ = κ)
    (hG : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hcop : Nat.Coprime (ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))
      (NumberField.discr C.K).natAbs)
    (hN0 : 0 < ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))
    (hpos : ∀ s ∈ A.Gs, 0 < s)
    (hd : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).d = Ψ.r (t + 1))
    (hr6 : ∀ t, ¬ Ψ.r (t + 1) ∣
      6 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) * (NumberField.discr C.K).natAbs)
    (hrs : ∀ t, jacobiSym (NumberField.discr C.K) (Ψ.r (t + 1)) = 1) :
    ∃ Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point,
      Nonempty (PackageStages45 A.pre.mats U Pt) := by
  obtain ⟨Pt, hPt⟩ := exists_eventually_basePoint A cp emb κ hcp hemb hκ hG hcop hN0 hpos
  exact ⟨Pt, ⟨stagesP0 A Pt hPt
    (fun t hs => by
      rw [hd t hs]
      exact ZInQ.Contrib.OneProof.Ms3Coherence.admissible_of_anchor (A.I t hs).anchor
        (Ψ.r_prime (t + 1)) (hr6 t))
    (fun t hs => by
      rw [hd t hs]
      exact ZInQ.Contrib.OneProof.Ms3Coherence.split_of_anchor (A.I t hs).anchor (hrs t))
    hpos (jOfExists A Pt)⟩⟩

end ZInQ.Contrib.OneProof.R10Stages.ChainP0
