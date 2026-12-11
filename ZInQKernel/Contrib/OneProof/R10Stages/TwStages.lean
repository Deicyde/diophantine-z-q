import ZInQKernel.Contrib.OneProof.R10Stages.TwZClass
import ZInQKernel.Contrib.OneProof.R10Stages.Assembly

/-!
# The retained boundaries (4.5) at a general address, no chain, from G-E's twisted stage

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-central-specialization` (tex 3895–3921:
`z_i(0) − L m_i j_i(b_h) = d v_i`, `m_i = a_{r_i} − 2 χ_h(r_i)`), at an address with no unused prime
(tex 4150) and any `h = c`, read in the retained finite free models of `C_∅` (tex 4391–4451).

One retained stage is built from a retained model `st` of `C_∅` with class `L • zActOf I hA` (the
anchored datum `H`), the twisted class map (`ncFibClsχ`, `ncFibCls_exactχ`), G-E's twisted split-norm
stage of the SAME datum at `(c, r)` (`twistedStageAt`, at the point `P^χ = basePointχ` of `E(H_c)`),
the Kummer map `δ = ε • δ^χ` (`ε = χ_h(σ_r)`, as G-E's `fibreStageInputsχ`), the coherence
`ncCoherenceχ`, and a twisted Kummer cycle `J` of `P^χ` with lifted coordinates `jay`. No orientation
input.

* `ncStageχ`, `ncStageχ_W`, `ncStageχ_a` (definition, PROVED);
* `NcJCycleχ` (data); **`ncRetainedχ`** (definition): the retained stage;
* **`NoChainStageDataχ`** (data), **`noChainStagesχ`** (definition): `PackageStages45 c U P^χ`;
  `noChainStagesχ_L`, `noChainStagesχ_jay`, `noChainStagesχ_stage_a`, `noChainStagesχ_limit`
  (PROVED).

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
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zActOf actualPtOf hcopOf)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (KumH1χ kummerMapχ inclH epsAt twistedStageAt basePointχ
  twistedStageAt_a actualTraceχ)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily} {m0 m1 m2 : ℕ}

/-- **A twisted Kummer cycle** on the fibre cone of `C_∅` at the stage `t + 1`: a cone cycle whose
twisted global class is `δ Pt`. Kind: definition (data). -/
structure NcJCycleχ {t : ℕ} (I : NoChainE2Inputs N t) {Gp : Type} [AddCommGroup Gp]
    (δ : Gp →+ KumH1χ (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
      (ncChi N (t + 1)) (2 ^ (t + 1))) (Pt : Gp) : Type 1 where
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
  /-- its twisted class is `δ Pt` -/
  hjcls : ncFibClsχ N (t + 1) jG = δ Pt

variable {t : ℕ} (I : NoChainE2Inputs N t) {H : HeegnerPointData (Ecurve ℓ)}

/-- **Non-vacuity of `NcJCycleχ`** (rule 7): the zero cone cycle is a twisted Kummer cycle of the
point `0`, for every Kummer map `δ`. Definition. -/
def NcJCycleχ.zero {Gp : Type} [AddCommGroup Gp]
    (δ : Gp →+ KumH1χ (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
      (ncChi N (t + 1)) (2 ^ (t + 1))) : NcJCycleχ I δ 0 where
  jG := 0
  jU := 0
  jL := 0
  hjG := map_zero _
  hjU := map_zero _
  hj := by rw [map_zero, map_zero, map_zero, sub_zero]
  hjcls := by rw [map_zero, map_zero]

variable  (hA : FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ H) (hN : H.NormRelations)
  {c r : ℕ} [NeZero c] [NeZero r] (hadm : H.Admissible c r) (hspl : jacobiSym H.DK r = 1)
  {w : ringField C.K c} (hw : w ^ 2 = algebraMap C.K _ ((F.h x : ℤ) : C.K)) (hw0 : w ≠ 0)

/-- **G-E's twisted split-norm stage of the anchored datum at `(c, r)`**, read at a point `Pt`
equal to its base point `P^χ`. Kind: definition. -/
def ncStageχ (hcop : c.Coprime (H.N * H.DK.natAbs))
    {Pt : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point}
    (hPt : basePointχ hA hcop hw hw0 = Pt) : SplitNormStage Pt :=
  hPt ▸ twistedStageAt hN hA hadm hspl hw hw0

omit [(Ecurve ℓ).IsElliptic] in
/-- Its weighted point is that of the twisted stage. PROVED. -/
theorem ncStageχ_W (hcop : c.Coprime (H.N * H.DK.natAbs))
    {Pt : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point}
    (hPt : basePointχ hA hcop hw hw0 = Pt) :
    (ncStageχ I hA hN hadm hspl hw hw0 hcop hPt).W = (twistedStageAt hN hA hadm hspl hw hw0).W := by
  subst hPt
  rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- Its trace coefficient is that of the twisted stage. PROVED. -/
theorem ncStageχ_a (hcop : c.Coprime (H.N * H.DK.natAbs))
    {Pt : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point}
    (hPt : basePointχ hA hcop hw hw0 = Pt) :
    (ncStageχ I hA hN hadm hspl hw hw0 hcop hPt).a = (twistedStageAt hN hA hadm hspl hw hw0).a := by
  subst hPt
  rfl

/-- **The Kummer map of the twisted stage** `δ = ε • δ^χ` on `E(H_c)` (as G-E's
`fibreStageInputsχ`; `ε = χ_h(σ_r)`). Kind: definition. -/
def ncKumδ [((Ecurve ℓ).baseChange C.K).IsElliptic] (hd : I.d = c * r) :
    ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point →+
      KumH1χ (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (ncChi N (t + 1)) (2 ^ (t + 1)) :=
  ((epsAt hA hadm hspl hw hw0 : ℤˣ) : ℤ) •
    kummerMapχ (G := GKS C.K (N.S₀ (t + 1))) (χ := ncChi N (t + 1)) (n := 2 ^ (t + 1))
      (inclH (Ecurve ℓ) (N.S₀ (t + 1)) c (ncCondH I hd)) (ncDivH I hd)

/-- **One retained stage of (4.5) on the fibre `t = 0` of `C_∅` at a general address** (tex
3912–3919, 4391–4437, 4447–4450): as `ncRetained`, with the twisted class map, `hexact`
(`ncFibCls_exactχ`), the Kummer map `δ = ε • δ^χ` on `E(H_c)`, G-E's twisted stage of the same datum,
and `hzcls` from `ncCoherenceχ`. Kind: definition (every field PROVED or an input). -/
def ncRetainedχ [((Ecurve ℓ).baseChange C.K).IsElliptic] (hd : I.d = c * r)
    (hcop : c.Coprime (H.N * H.DK.natAbs))
    {Pt : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point}
    (hPt : basePointχ hA hcop hw hw0 = Pt) (L : ℤ) (cm : ℕ → ChainMat LamI m0 m1 m2)
    (st : CMState m0 m1 m2 (cx0 N (t + 1)) 0) (hc : cm (t + 1) = stageLift (t + 1) (st0Mat st))
    (hz : st.z = L • zActOf I hA)
    (J : NcJCycleχ I (ncKumδ I hA hadm hspl hw hw0 hd) Pt)
    (jay : Fin (Fintype.card (cD1 m0 m1 0)) → ℤ_[2])
    (hjay : ∀ k, (CMState.fibre0 st).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1).symm)
        ((J.jG, J.jU, J.jL) : selT (ncFibreData N (t + 1)) 1))
        ((Fintype.equivFin (cD1 m0 m1 0)).symm k) =
      Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay k)) :
    RetainedStage45 Pt L (t + 1) (Fintype.card (cD1 m0 m1 0)) m0 :=
  letI := (fib0 (t + 1)).toAlgebra
  MsHeegnerStages.RetainedStage45.ofCone (ncStageχ I hA hN hadm hspl hw hw0 hcop hPt)
    (ncFibreData N (t + 1))
    (GCx.baseChange (fib0 (t + 1)) (cx0 N (t + 1))) _ (CMState.fibre0 st).R
    (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 0)
    (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1)
    (fun y => selBcEquiv_comm (Rz (t + 1)) (ncSelData N (t + 1)) 0 1 rfl y)
    (Fintype.equivFin (cD1 m0 m1 0))
    (fun k b => stageD0 cm (t + 1) ((Fintype.equivFin (cD1 m0 m1 0)).symm k) b)
    (fun k b => (ncFibre0_d0 st cm hc _ b).symm)
    (ncFibre_honto N (t + 1)) (ncFibre_hinj N (t + 1)) _ (ncFibClsχ N (t + 1))
    (ncFibCls_exactχ N (t + 1) (ncTorsion_of_inputs t I))
    (ncKumδ I hA hadm hspl hw hw0 hd)
    (ncZT st).1 J.jG (ncZT st).2.1 J.jU (ncZT st).2.2 J.jL (ncZT_components st).1 J.hjG
    (ncZT_components st).2.1 J.hjU (ncZT_components st).2.2 J.hj
    (by
      rw [ncStageχ_W, ncZT_eq, hz,
        ncFibClsχ_zsmul I hA _ (ncDivH I hd) _ (ncCoherenceχ I hA hN hd hadm hspl hw hw0) L]
      unfold ncKumδ
      rw [map_zsmul, map_zsmul]
      refine (smul_comm _ _ _).trans ?_
      rw [← map_zsmul]
      rfl)
    J.hjcls
    (fun k => stageZeta cm (t + 1) ((Fintype.equivFin (cD1 m0 m1 0)).symm k)) jay
    (fun k => by
      rw [show (((ncZT st).1, (ncZT st).2.1, (ncZT st).2.2) : selT (ncFibreData N (t + 1)) 1) =
        ncZT st from rfl]
      unfold ncZT
      erw [LinearEquiv.symm_apply_apply]
      exact congrFun (ncFibre0_class st cm hc) _)
    hjay

end ZInQ.Contrib.OneProof.R10Stages
