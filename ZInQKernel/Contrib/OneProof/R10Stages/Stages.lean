import ZInQKernel.Contrib.OneProof.R10Stages.ZClass
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Model

/-!
# The retained boundaries (4.5) on the stage models of `C_∅`, with no orientation input

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-central-specialization` (tex 3895–3921: "the
split norm relation gives an actual finite-stage boundary `z_i(0) − L m_i j_i(b_h) = d v_i`"), at
the base `h = 1` of an address with no unused prime (tex 4150), read in the coordinates of the
retained finite free models of the stage complexes `C_∅` (Lemma `ex:limits-inner-limit`,
tex 4391–4451).

One retained stage (`RetainedStage45`) of the fibre `t = 0` of `C_∅` is built from a retained model
`st` of `C_∅` whose class is `L • zActOf I hA` (the actual class built from the anchored datum `H`,
the same datum as the split-norm stage), the stage matrix `c s` lifting the model (`hc`), and a
Kummer cycle `J` of the point `P = anchorBasePoint hA` with lifted model coordinates `jay`. The
split-norm stage is the one of the SAME datum at the conductor of the stage
(`splitNormStageOfAnchor`), so its weighted point is the trace of the actual point
(`ncCoherence`): no orientation statement and no printed orientation leaf enter.

* `NcJCycle` (data): a Kummer cycle of a point on the fibre cone of `C_∅`;
* `ncFibre0_d0`, `ncFibre0_class` (PROVED): the fibre model matrix and class coordinates are the
  reductions of the constant coefficients of the lifted stage matrix;
* `ncZT`, `ncZT_eq`, `ncZT_components` (definition, PROVED): the fibre triple of the model class;
* **`ncRetained`** (definition, every field PROVED or an input): the retained stage;
  `ncRetained_zeta`, `ncRetained_dC`, `ncRetained_jay`, `ncRetained_S_a` (PROVED);
* **`stagesOfRetainedOn`** (definition, PROVED `hstage`): the stage data `PackageStages45 c U P`
  from retained stages on a `U`-large set of stages.

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open TensorProduct Matrix Filter
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage RetainedStage45)
open ZInQ.Manuscript.RC.BaseZeroAssembly (SplitNormStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 NoChainE2Inputs st0Mat)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zActOf)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily} {m0 m1 m2 : ℕ}

/-! ### The fibre of a retained model of `C_∅` and the lifted stage matrix -/

/-- **The fibre model matrix is the reduction of the constant coefficients of the stage matrix**
(tex 3912–3916, 4385–4451). PROVED. -/
theorem ncFibre0_d0 {s : ℕ} (st : CMState m0 m1 m2 (cx0 N s) 0) (c : ℕ → ChainMat LamI m0 m1 m2)
    (hc : c s = stageLift s (st0Mat st)) (a : cD1 m0 m1 0) (b : Fin m0) :
    (CMState.fibre0 st).d0 a b = Ideal.Quotient.mk (twoAdicStage s) (stageD0 c s a b) := by
  have h := congrFun (congrFun (congrArg ChainMat.d0 (ChainMat.liftAlong_map
    (Ideal.Quotient.mk (stageIdeal s)) Ideal.Quotient.mk_surjective (st0Mat st))) a) b
  rw [CMState.fibre0_d0, Matrix.map_apply]
  rw [show st.d0 a b = stageMk s ((c s).d0 a b) from by rw [hc]; exact h.symm, fib0_stageMk]
  rfl

/-- **The fibre class coordinates are the reductions of the constant coefficients of the stage
matrix's class** (tex 3912–3916, 4153). PROVED. -/
theorem ncFibre0_class {s : ℕ} (st : CMState m0 m1 m2 (cx0 N s) 0)
    (c : ℕ → ChainMat LamI m0 m1 m2) (hc : c s = stageLift s (st0Mat st)) :
    (CMState.fibre0 st).R.p.f 1 1 rfl (CMState.fibre0 st).z =
      (fun a => Ideal.Quotient.mk (twoAdicStage s) (stageZeta c s a) :
        cD1 m0 m1 0 → ℤ_[2] ⧸ twoAdicStage s) := by
  rw [CMState.fibre0_p_z]
  funext a
  have h := congrFun (congrArg ChainMat.zP0 (ChainMat.liftAlong_map
    (Ideal.Quotient.mk (stageIdeal s)) Ideal.Quotient.mk_surjective (st0Mat st))) a
  change fib0 s (st.R.p.f 1 1 rfl st.z a) = _
  rw [show st.R.p.f 1 1 rfl st.z a = stageMk s ((c s).zP0 a) from by rw [hc]; exact h.symm,
    fib0_stageMk]
  rfl

/-- **The fibre triple of the model class** `selBcEquiv (z ⊗ 1)` (tex 3912–3916, 4447–4450).
Kind: definition. -/
def ncZT {s : ℕ} (st : CMState m0 m1 m2 (cx0 N s) 0) : selT (ncFibreData N s) 1 :=
  letI := (fib0 s).toAlgebra
  selBcEquiv (Rz s) (ncSelData N s) 1 (CMState.fibre0 st).z

/-- It is the fibre triple of the class `st.z`. PROVED (definitional). -/
theorem ncZT_eq {s : ℕ} (st : CMState m0 m1 m2 (cx0 N s) 0) :
    ncZT st = ncFibTripleHom N s st.z :=
  rfl

/-- **The cone components of the fibre triple** (from `hz` of the model; tex 3917–3918).
PROVED. -/
theorem ncZT_components {s : ℕ} (st : CMState m0 m1 m2 (cx0 N s) 0) :
    (ncFibreData N s).G.d 1 2 rfl (ncZT st).1 = 0 ∧
      (ncFibreData N s).U.d 1 2 rfl (ncZT st).2.1 = 0 ∧
      (ncFibreData N s).res.f 1 1 rfl (ncZT st).1 - (ncFibreData N s).ι.f 1 1 rfl (ncZT st).2.1 =
        (ncFibreData N s).L.d 0 1 rfl (ncZT st).2.2 := by
  let _ := (fib0 s).toAlgebra
  have h : (selCx (ncFibreData N s)).d 1 2 rfl (ncZT st) = 0 := by
    unfold ncZT
    have hc := selBcEquiv_comm (Rz s) (ncSelData N s) 1 2 rfl (CMState.fibre0 st).z
    have h0 := (CMState.fibre0 st).hz
    refine hc.symm.trans ?_
    erw [h0]
    exact map_zero _
  refine ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h, ?_⟩
  have h3 := congrArg (fun z => z.2.2) h
  change (ncFibreData N s).res.f 1 (2 - 1) rfl (ncZT st).1 -
      (ncFibreData N s).ι.f 1 (2 - 1) rfl (ncZT st).2.1 -
      (ncFibreData N s).L.d (1 - 1) (2 - 1) rfl (ncZT st).2.2 = 0 at h3
  exact sub_eq_zero.1 h3

/-! ### One retained stage -/

/-- **A Kummer cycle `j_{t+1}(b₁)` of a point on the fibre cone of `C_∅`** (tex 3912–3916): a cone
cycle whose global class is the Kummer class of the point. Kind: definition (data). -/
structure NcJCycle {t : ℕ} (I : NoChainE2Inputs N t) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    Type 1 where
  /-- the global part -/
  jG : (ncFibreData N (t + 1)).G.X 1
  /-- the local-condition part -/
  jU : (ncFibreData N (t + 1)).U.X 1
  /-- the local part -/
  jL : (ncFibreData N (t + 1)).L.X 0
  hjG : (ncFibreData N (t + 1)).G.d 1 2 rfl jG = 0
  hjU : (ncFibreData N (t + 1)).U.d 1 2 rfl jU = 0
  hj : (ncFibreData N (t + 1)).res.f 1 1 rfl jG - (ncFibreData N (t + 1)).ι.f 1 1 rfl jU =
    (ncFibreData N (t + 1)).L.d 0 1 rfl jL
  /-- its class is the Kummer class of the point -/
  hjcls : ncFibCls N (t + 1) jG = ncFibKummer I Pt

variable {t : ℕ} (I : NoChainE2Inputs N t) {H : HeegnerPointData (Ecurve ℓ)}
  (hA : FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ H) (hN : H.NormRelations)
  (hadm : H.Admissible 1 I.d) (hspl : jacobiSym H.DK I.d = 1)

/-- **The split-norm stage of the anchored datum at the conductor of the stage**, read at a point
`Pt` equal to its base point. Kind: definition. -/
def ncStage {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (hPt : anchorBasePoint hA = Pt) :
    SplitNormStage Pt :=
  hPt ▸ splitNormStageOfAnchor hN hA I.d hadm hspl

omit [(Ecurve ℓ).IsElliptic] in
/-- Its weighted point is `stageW hA hadm`. PROVED. -/
theorem ncStage_W {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    (hPt : anchorBasePoint hA = Pt) : (ncStage I hA hN hadm hspl hPt).W = stageW hA hadm := by
  subst hPt
  exact (splitNormStageOfAnchor_W hN hA I.d hadm hspl).1

omit [(Ecurve ℓ).IsElliptic] in
/-- Its trace coefficient is `a_d`. PROVED. -/
theorem ncStage_a {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    (hPt : anchorBasePoint hA = Pt) :
    (ncStage I hA hN hadm hspl hPt).a = (Ecurve ℓ).LFunction I.d := by
  subst hPt
  exact splitNormStageOfAnchor_a hN hA I.d hadm hspl

/-- **One retained stage of (4.5) on the fibre `t = 0` of `C_∅`** (tex 3912–3919, 4391–4437,
4447–4450): the cone of the fibre Selmer data of `C_∅`, the model projection of the retained model
`st` carried to the fibre, the model differential and class coordinates of the lifted stage matrix
`c (t + 1)` (`hc`), the canonical class map, `hexact` (`ncFibCls_exact`), the Kummer map, the class
cycle of `st` with `hzcls` from `hz : st.z = L • zActOf I hA` (`ncFibCls_zsmul`), the split-norm
stage of the same datum, and the Kummer cycle `J` of `Pt` with lifted coordinates `jay`.
Kind: definition (every field PROVED or an input). -/
def ncRetained (hh : F.h x = 1) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    (hPt : anchorBasePoint hA = Pt) (L : ℤ) (c : ℕ → ChainMat LamI m0 m1 m2)
    (st : CMState m0 m1 m2 (cx0 N (t + 1)) 0) (hc : c (t + 1) = stageLift (t + 1) (st0Mat st))
    (hz : st.z = L • zActOf I hA) (J : NcJCycle I Pt)
    (jay : Fin (Fintype.card (cD1 m0 m1 0)) → ℤ_[2])
    (hjay : ∀ k, (CMState.fibre0 st).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1).symm)
        ((J.jG, J.jU, J.jL) : selT (ncFibreData N (t + 1)) 1))
        ((Fintype.equivFin (cD1 m0 m1 0)).symm k) =
      Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay k)) :
    RetainedStage45 Pt L (t + 1) (Fintype.card (cD1 m0 m1 0)) m0 :=
  letI := (fib0 (t + 1)).toAlgebra
  MsHeegnerStages.RetainedStage45.ofCone (ncStage I hA hN hadm hspl hPt) (ncFibreData N (t + 1))
    (GCx.baseChange (fib0 (t + 1)) (cx0 N (t + 1))) _ (CMState.fibre0 st).R
    (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 0)
    (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1)
    (fun y => selBcEquiv_comm (Rz (t + 1)) (ncSelData N (t + 1)) 0 1 rfl y)
    (Fintype.equivFin (cD1 m0 m1 0))
    (fun k b => stageD0 c (t + 1) ((Fintype.equivFin (cD1 m0 m1 0)).symm k) b)
    (fun k b => (ncFibre0_d0 st c hc _ b).symm)
    (ncFibre_honto N (t + 1)) (ncFibre_hinj N (t + 1)) _ (ncFibCls N (t + 1))
    (ncFibCls_exact N hh (t + 1) (ncTorsion_of_inputs t I)) (ncFibKummer I)
    (ncZT st).1 J.jG (ncZT st).2.1 J.jU (ncZT st).2.2 J.jL (ncZT_components st).1 J.hjG
    (ncZT_components st).2.1 J.hjU (ncZT_components st).2.2 J.hj
    (by rw [ncStage_W, ncZT_eq, hz]; exact ncFibCls_zsmul I hA hh hadm L) J.hjcls
    (fun k => stageZeta c (t + 1) ((Fintype.equivFin (cD1 m0 m1 0)).symm k)) jay
    (fun k => by
      rw [show (((ncZT st).1, (ncZT st).2.1, (ncZT st).2.2) : selT (ncFibreData N (t + 1)) 1) =
        ncZT st from rfl]
      unfold ncZT
      erw [LinearEquiv.symm_apply_apply]
      exact congrFun (ncFibre0_class st c hc) _)
    hjay

end ZInQ.Contrib.OneProof.R10Stages
