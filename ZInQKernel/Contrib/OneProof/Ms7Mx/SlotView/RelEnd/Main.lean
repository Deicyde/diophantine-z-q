import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.RelEnd.Limit

/-!
# RelV-END (main): the generic up-to-unit comparison from stagewise data

* `StageEndHE src L` (definition): stagewise four-term homotopy equivalences (main's `HEMat` over
  `LamI`, exact modulo the stage ideals on a `U`-large set) from the family source's specialized
  stage models at `x` to the END block (position `L.ps.length`) of `L`'s stage chains, with stage
  lifts of the source's class / functional sent to the END class / functional modulo the stage
  ideals (`haug`).
* **`relVEnd_upToUnit`** (PROVED): `∃ ε : Λˣ, specCoord src.models U hU x =
  algebraMap Λ (Frac 𝒪) ε * iotaO (retainedEnd L)`.

Kinds: definition and PROVED.
-/

noncomputable section

open scoped PowerSeries.WithPiTopology

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelEnd

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.Torsion (BasedCx torsion FourCx)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Manuscript.RC.Rings (iotaO)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA)
open ZInQ.Manuscript.RC.Limits (ulimHom stageMap stageIdeal)
open ZInQ.Contrib.OneProof.Ms7E3 (HomotopyFamilySource modelBased modelOrientation)
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate (endBased endOrientation retainedEnd basedMap)
open ZInQ.Contrib.OneProof.MsRetarget (specModels specCoord specLimit)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {N : Type} [Fintype N]
  [DecidableEq N]

/-- **The stagewise data of RelV-END** at an address `x`: four-term homotopy equivalences over
`LamI`, exact modulo the stage ideals on a `U`-large set, from the family source's specialized
stage models to the END block of `L`'s stage chains, carrying the source's class / functional
(through stage lifts) to the END class / functional. Definition. -/
structure StageEndHE (src : HomotopyFamilySource F.b N) (L : CommonCoordinateLimitSTE C D F x U hU) where
  /-- the stagewise homotopy equivalences -/
  c : ℕ → HEMat LamI (Fin src.m0) ((Fin src.m0 ⊕ Unit ⊕ Fin src.m1) ⊕ N)
    ((Fin src.m1 ⊕ Unit ⊕ Fin src.m2) ⊕ N) (Fin src.m2) (Fin L.m0) (cD1 L.m0 L.m1 L.ps.length)
    (cD2 L.m1 L.m2 L.ps.length) (Fin L.m2)
  hc : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s)
  hA0 : ∀ᶠ s in (U : Filter ℕ), (c s).dA0.map (stageMap s) =
    ((specModels src.models x).c0 s).fromRows ((specModels src.models x).Y s)
  hA1 : ∀ᶠ s in (U : Filter ℕ), (c s).dA1.map (stageMap s) =
    Matrix.fromBlocks ((specModels src.models x).P s) ((specModels src.models x).Q s)
      ((specModels src.models x).T s) ((specModels src.models x).B s)
  hA2 : ∀ᶠ s in (U : Filter ℕ), (c s).dA2.map (stageMap s) =
    ((specModels src.models x).U s).fromCols ((specModels src.models x).V s)
  hB0 : ∀ s, (c s).dB0 = (L.c s).blk0 L.ps.length
  hB1 : ∀ s, (c s).dB1 = (L.c s).blk1 L.ps.length
  hB2 : ∀ s, (c s).dB2 = (L.c s).blk2 L.ps.length
  /-- stage lifts of the source's class -/
  zL : ℕ → (Fin src.m0 ⊕ Unit ⊕ Fin src.m1) ⊕ N → LamI
  hzL : ∀ᶠ s in (U : Filter ℕ), ∀ a, stageMap s (zL s a) = (specModels src.models x).z s a
  /-- stage lifts of the source's functional -/
  lL : ℕ → (Fin src.m1 ⊕ Unit ⊕ Fin src.m2) ⊕ N → LamI
  hlL : ∀ᶠ s in (U : Filter ℕ), ∀ a, stageMap s (lL s a) = (specModels src.models x).lam s a
  /-- the class goes to the END class -/
  hcls : ∀ᶠ s in (U : Filter ℕ), ∀ b,
    (c s).f1.mulVec (zL s) b - (L.c s).zP L.ps.length b ∈ stageIdeal s
  /-- the functional goes to the END functional -/
  hfun : ∀ᶠ s in (U : Filter ℕ), ∀ b,
    Matrix.vecMul (lL s) (c s).g2 b - (L.c s).lP L.ps.length b ∈ stageIdeal s

namespace StageEndHE

variable {src : HomotopyFamilySource F.b N} {L : CommonCoordinateLimitSTE C D F x U hU}
  (H : StageEndHE src L)

/-- The structure map `Λ → Frac Λ`. Definition. -/
abbrev φΛ : Lambda →+* FractionRing Lambda := algebraMap Lambda (FractionRing Lambda)

/-- The limit homotopy equivalence. Definition. -/
abbrev E := limitHE H.c U

theorem hE : H.E.Holds ⊥ := HEMat.limit_holds H.c hU H.hc

theorem hEF : (H.E.map φΛ).Holds ⊥ := by
  rw [HEMat.holds_map_iff, Ideal.comap_bot_of_injective _ (IsFractionRing.injective Lambda _)]
  exact H.hE

/-- The limit class over `Λ`. Definition. -/
def zlim : (Fin src.m0 ⊕ Unit ⊕ Fin src.m1) ⊕ N → Lambda := fun a => ulimHom U (fun s => H.zL s a)

/-- The limit functional over `Λ`. Definition. -/
def llim : (Fin src.m1 ⊕ Unit ⊕ Fin src.m2) ⊕ N → Lambda := fun a => ulimHom U (fun s => H.lL s a)

theorem dA1_mulVec_zlim : H.E.dA1.mulVec H.zlim = 0 := by
  funext b
  have h := ulimHom_mulVec U (fun s => (H.c s).dA1) H.zL b
  refine h.trans ?_
  rw [ulimHom_eq_ulimA hU (a := fun _ => 0)]
  · exact map_zero _
  · filter_upwards [H.hA1, H.hzL] with s h1 h2
    rw [RingHom.map_mulVec, h1]
    have : (stageMap s ∘ H.zL s) = (specModels src.models x).z s := funext h2
    rw [this]
    exact congrFun ((specModels src.models x).hz s) b

theorem llim_vecMul_dA1 : Matrix.vecMul H.llim H.E.dA1 = 0 := by
  funext b
  have h := ulimHom_vecMul U (fun s => (H.c s).dA1) H.lL b
  refine h.trans ?_
  rw [ulimHom_eq_ulimA hU (a := fun _ => 0)]
  · exact map_zero _
  · filter_upwards [H.hA1, H.hlL] with s h1 h2
    rw [RingHom.map_vecMul, h1]
    have : (stageMap s ∘ H.lL s) = (specModels src.models x).lam s := funext h2
    rw [this]
    exact congrFun ((specModels src.models x).hlam s) b

/-- The limit class over `Frac Λ`. Definition. -/
abbrev z : (Fin src.m0 ⊕ Unit ⊕ Fin src.m1) ⊕ N → FractionRing Lambda := φΛ ∘ H.zlim

/-- The limit functional over `Frac Λ`. Definition. -/
abbrev lam : (Fin src.m1 ⊕ Unit ⊕ Fin src.m2) ⊕ N → FractionRing Lambda := φΛ ∘ H.llim

theorem hz : (H.E.map φΛ).dA1.mulVec H.z = 0 := by
  funext b
  show (H.E.dA1.map φΛ).mulVec (φΛ ∘ H.zlim) b = 0
  rw [← RingHom.map_mulVec, H.dA1_mulVec_zlim]
  exact map_zero _

theorem hlam : Matrix.vecMul H.lam (H.E.map φΛ).dA1 = 0 := by
  funext b
  show Matrix.vecMul (φΛ ∘ H.llim) (H.E.dA1.map φΛ) b = 0
  rw [← RingHom.map_vecMul, H.llim_vecMul_dA1]
  exact map_zero _

theorem matIn_bot {m n : Type} {M : Matrix m n (FractionRing Lambda)} (h : MatIn ⊥ M) : M = 0 := by
  ext i j
  exact (Ideal.mem_bot).mp (h i j)

theorem hz' : ((H.E.map φΛ).cxB H.hEF).d1.mulVec ((H.E.map φΛ).f1.mulVec H.z) = 0 := by
  have h := matIn_bot H.hEF.hf1
  rw [sub_eq_zero] at h
  show (H.E.map φΛ).dB1.mulVec ((H.E.map φΛ).f1.mulVec H.z) = 0
  rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, H.hz, Matrix.mulVec_zero]

theorem hl' : Matrix.vecMul (Matrix.vecMul H.lam (H.E.map φΛ).g2) ((H.E.map φΛ).cxB H.hEF).d1 = 0 := by
  have h := matIn_bot H.hEF.hg1
  rw [sub_eq_zero] at h
  show Matrix.vecMul (Matrix.vecMul H.lam (H.E.map φΛ).g2) (H.E.map φΛ).dB1 = 0
  rw [Matrix.vecMul_vecMul, h, ← Matrix.vecMul_vecMul, H.hlam, Matrix.zero_vecMul]

theorem iotaO_E_entry {m n : Type} (A : ℕ → Matrix m n LamI)
    (B : (i : ℕ) → Matrix m n (ZInQ.Manuscript.RC.Limits.StageA i))
    (h : ∀ᶠ i in (U : Filter ℕ), (A i).map (stageMap i) = B i) (a : m) (b : n) :
    iotaO (φΛ (ulimHom U (fun s => A s a b))) =
      algebraMap Lambda (FractionRing OO) (ulimA U hU (fun s => B s a b)) := by
  rw [iotaO_algebraMap_eq, ulimHom_entry hU h a b]

theorem h0 : (specLimit src.models U hU x).toFour.d0 = ((H.E.map φΛ).cxA H.hEF).d0.map iotaO := by
  ext a b
  have e := iotaO_E_entry (hU := hU) (fun s => (H.c s).dA0) _ H.hA0 a b
  rcases a with a | a
  · exact e.symm
  · exact e.symm

theorem h1 : (specLimit src.models U hU x).toFour.d1 = ((H.E.map φΛ).cxA H.hEF).d1.map iotaO := by
  ext a b
  have e := iotaO_E_entry (hU := hU) (fun s => (H.c s).dA1) _ H.hA1 a b
  rcases a with a | a <;> rcases b with b | b
  · exact e.symm
  · exact e.symm
  · exact e.symm
  · exact e.symm

theorem h2 : (specLimit src.models U hU x).toFour.d2 = ((H.E.map φΛ).cxA H.hEF).d2.map iotaO := by
  ext a b
  have e := iotaO_E_entry (hU := hU) (fun s => (H.c s).dA2) _ H.hA2 a b
  rcases b with b | b
  · exact e.symm
  · exact e.symm

theorem hzz : ZInQ.Contrib.OneProof.MsRetarget.specCycle src.models U hU x = iotaO ∘ H.z := by
  funext a
  show _ = iotaO (φΛ (ulimHom U (fun s => H.zL s a)))
  rw [iotaO_algebraMap_eq, ulimHom_eq_ulimA hU (H.hzL.mono fun s h => h a)]
  rfl

theorem hll : ZInQ.Contrib.OneProof.MsRetarget.specRow src.models U hU x = iotaO ∘ H.lam := by
  funext a
  show _ = iotaO (φΛ (ulimHom U (fun s => H.lL s a)))
  rw [iotaO_algebraMap_eq, ulimHom_eq_ulimA hU (H.hlL.mono fun s h => h a)]
  rfl

theorem hS : modelBased src.models U hU x = basedMap
    (((H.E.map φΛ).cxA H.hEF).aug H.z H.lam H.hz H.hlam).toBased iotaO := by
  unfold modelBased
  exact (toBased_aug_map iotaO _ _ _ _ _ _ _ _ _ _ H.h0 H.h1 H.h2 H.hzz H.hll).symm

theorem prodChain_zP (i : ℕ) (b : cD1 L.m0 L.m1 i) :
    (prodChain L.c).zP i b = fun s => (L.c s).zP i b := by
  funext s
  have := congrArg (fun c => c.zP i b) (prodChain_eval L.c s)
  simp only [ChainMat.zP_map] at this
  exact this

theorem prodChain_lP (i : ℕ) (b : cD2 L.m1 L.m2 i) :
    (prodChain L.c).lP i b = fun s => (L.c s).lP i b := by
  funext s
  have := congrArg (fun c => c.lP i b) (prodChain_eval L.c s)
  simp only [ChainMat.lP_map] at this
  exact this

theorem hT : endBased L = basedMap
    (((H.E.map φΛ).cxB H.hEF).aug ((H.E.map φΛ).f1.mulVec H.z)
      (Matrix.vecMul H.lam (H.E.map φΛ).g2) H.hz' H.hl').toBased iotaO := by
  unfold endBased
  congr 1
  refine toBased_aug_congr _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · show (fracChain L.c U).blk0 L.ps.length = H.E.dB0.map φΛ
    unfold fracChain
    rw [ChainMat.blk0_map]
    ext a b
    show lamToF ((limitChain L.c U).blk0 L.ps.length a b) = φΛ (ulimHom U (fun s => (H.c s).dB0 a b))
    rw [limitChain_blk0_apply]
    refine congrArg (fun t => φΛ (ulimHom U t)) (funext fun s => ?_)
    rw [H.hB0]
  · show (fracChain L.c U).blk1 L.ps.length = H.E.dB1.map φΛ
    unfold fracChain
    rw [ChainMat.blk1_map]
    ext a b
    show lamToF ((limitChain L.c U).blk1 L.ps.length a b) = φΛ (ulimHom U (fun s => (H.c s).dB1 a b))
    rw [limitChain_blk1_apply]
    refine congrArg (fun t => φΛ (ulimHom U t)) (funext fun s => ?_)
    rw [H.hB1]
  · show (fracChain L.c U).blk2 L.ps.length = H.E.dB2.map φΛ
    unfold fracChain
    rw [ChainMat.blk2_map]
    ext a b
    show lamToF ((limitChain L.c U).blk2 L.ps.length a b) = φΛ (ulimHom U (fun s => (H.c s).dB2 a b))
    rw [limitChain_blk2_apply]
    refine congrArg (fun t => φΛ (ulimHom U t)) (funext fun s => ?_)
    rw [H.hB2]
  · funext b
    show (((limitChain L.c U).map lamToF).zP L.ps.length) b = _
    rw [ChainMat.zP_map]
    show lamToF ((((prodChain L.c).map (ulimHom U)).zP L.ps.length) b) = _
    rw [ChainMat.zP_map]
    show φΛ (ulimHom U ((prodChain L.c).zP L.ps.length b)) = (H.E.f1.map φΛ).mulVec (φΛ ∘ H.zlim) b
    rw [← RingHom.map_mulVec, prodChain_zP]
    congr 1
    rw [show H.E.f1.mulVec H.zlim b = ulimHom U (fun s => (H.c s).f1.mulVec (H.zL s) b) from
      ulimHom_mulVec U (fun s => (H.c s).f1) H.zL b]
    exact (ulimHom_eq_of_stage hU (H.hcls.mono fun s h => h b)).symm
  · funext b
    show (((limitChain L.c U).map lamToF).lP L.ps.length) b = _
    rw [ChainMat.lP_map]
    show lamToF ((((prodChain L.c).map (ulimHom U)).lP L.ps.length) b) = _
    rw [ChainMat.lP_map]
    show φΛ (ulimHom U ((prodChain L.c).lP L.ps.length b)) = Matrix.vecMul (φΛ ∘ H.llim) (H.E.g2.map φΛ) b
    rw [← RingHom.map_vecMul, prodChain_lP]
    congr 1
    rw [show Matrix.vecMul H.llim H.E.g2 b = ulimHom U (fun s => Matrix.vecMul (H.lL s) (H.c s).g2 b) from
      ulimHom_vecMul U (fun s => (H.c s).g2) H.lL b]
    exact (ulimHom_eq_of_stage hU (H.hfun.mono fun s h => h b)).symm

end StageEndHE

/-- **RelV-END, generic, up to a `Λ`-unit**: stagewise homotopy equivalences from the family
source's specialized stage models at `x` to the END block of `L` (`StageEndHE`) give
`specCoord src.models U hU x = ε · iotaO (retainedEnd L)` for a `Λ`-unit `ε`. PROVED. -/
theorem relVEnd_upToUnit {src : HomotopyFamilySource F.b N}
    {L : CommonCoordinateLimitSTE C D F x U hU} (H : StageEndHE src L) :
    ∃ ε : Lambdaˣ, specCoord src.models U hU x =
      algebraMap Lambda (FractionRing OO) ε * iotaO (retainedEnd L) :=
  specCoord_upToUnit src L H.E H.hE H.hEF H.z H.lam H.hz H.hlam H.hz' H.hl' H.hS H.hT

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelEnd
