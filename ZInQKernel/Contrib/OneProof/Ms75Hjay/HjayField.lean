import ZInQKernel.Contrib.OneProof.Ms75Hjay.Assembly

/-!
# The field `hjay` of base zero

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986), the realization of the central fibre
(tex 3951–3968), the comparison maps (tex 5315–5353), the central cycle (tex 4345–4348).

**`hjay_genuine`** (PROVED): for the genuine stage comparisons `sm = genuineStageMaps A.Q hh hSupp
hleaf` (the stage comparisons of the address package's chain slot, `Ms7Mx.E4.smOfAddress`), for
**every** inverse datum `si` and every value of the other fields, the field `hjay` of
`Ms75Final.BaseZeroInputs4LAt` holds: the ultralimit of the Kummer coordinates of the stages of the
fixed orientation is a central cycle whose class is `e₁` of the rational Kummer class of the
specified point.

Route: the rational Kummer class is the class of the rationalized integral Kummer cocycle (H1); it is
cohomologous to `j(v)` for a cycle `v` of the finite free model (the model map is a
quasi-isomorphism); `f₁` sends its class to `[(lim f₁) · v]` (H2); stagewise, `fₛ · v ≡ jay_s +
stageD0 · w_s (mod 2^s)` (H3); in the ultralimit, `lim jay = (lim f₁) · v − (lim stageD0) · z`, and
`(lim stageD0) ⊗ ℚ₂ = d⁰` of the central fibre (H4).

Kinds: PROVED. No new hypothesis; the inverse datum enters only through the `f`-entries of its
comparison sequence.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Hjay

open Matrix Filter NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Manuscript.RC.CalPoint (GlobalDivisionTowers kummerSelmerCochain kummerSelmerCochain_d
  rationalKummerClass degOneClass rationalize)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData compactKummerComplex
  rationalKummerComplex)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.GenuineSelmerB (centralFibreOf matH1 ratKummer)
open ZInQ.Contrib.OneProof.MsHeegnerStages (toQ stageD0 centralD0_eq)
open ZInQ.Contrib.OneProof.Ms2Heegner (GrossHeegnerOrbitOrientation InputsOver)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (baseZeroRealization ρQ KummerRepair
  centralD1_eq centralD2_eq)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel kummerModelHom StageInverseInput
  kummerModelHom_quasiIso)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (genuineStageMaps StageKummerSupport ChainKummerUnramified)
open ZInQ.Contrib.OneProof.Ms7E9 (E2AnchorPinL majStagesL majPointL repPinL majSetL majSetL_subset
  majSetL_eventually majStageL majJL)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Contrib.CloudB3E2.NormCochain
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The stage Kummer coordinates of the fixed orientation at a stage `t + 1`** are the lifted
coordinates of the stage's Kummer cycle. PROVED. -/
theorem majStagesL_jay_succ {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {cp : CSTParam (Ecurve ℓ)} {emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (stagePin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ) (t : ℕ)
    (hs : t + 1 ∈ majSetL hcomp stagePin) (a : cD1 A.Q.pre.m0 A.Q.pre.m1 0) :
    (majStagesL hcomp hM stagePin gross).jay (t + 1) a =
      (majJL hcomp hM stagePin gross t hs).jay (Fintype.equivFin (cD1 A.Q.pre.m0 A.Q.pre.m1 0) a) := by
  show dite _ _ _ = _
  simp only [hs, ↓reduceDIte]
  rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- **Vectors differing by a coboundary are cocycles with the same class** in `matH¹`. PROVED. -/
theorem matH1_mk_eq_of_eq_sub {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    (C : FourCx ℚ_[2] ι0 ι1 ι2 ι3) (x y : ι1 → ℚ_[2]) (hy : y ∈ LinearMap.ker C.d1.mulVecLin)
    (w : ι0 → ℚ_[2]) (hxy : x = y - C.d0 *ᵥ w) :
    ∃ hc : x ∈ LinearMap.ker C.d1.mulVecLin,
      (Submodule.Quotient.mk ⟨x, hc⟩ : matH1 C) = Submodule.Quotient.mk ⟨y, hy⟩ := by
  have hy' : C.d1 *ᵥ y = 0 := LinearMap.mem_ker.mp hy
  have hc : x ∈ LinearMap.ker C.d1.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hxy, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      C.d10, Matrix.zero_mulVec, sub_zero, hy']
  refine ⟨hc, (Submodule.Quotient.eq _).mpr ?_⟩
  refine ⟨-w, ?_⟩
  change C.d0 *ᵥ (-w) = x - y
  rw [Matrix.mulVec_neg, hxy]
  abel

/-- `toQ` of `L v - D z`. PROVED. -/
theorem toQ_sub_mulVec {m n k : Type} [Fintype n] [Fintype k] (L : Matrix m n ℤ_[2])
    (D : Matrix m k ℤ_[2]) (v : n → ℤ_[2]) (z : k → ℤ_[2]) :
    toQ (L *ᵥ v - D *ᵥ z) = L.map ρQ *ᵥ (ρQ ∘ v) - D.map ρQ *ᵥ (ρQ ∘ z) := by
  funext a
  change ρQ ((L *ᵥ v) a - (D *ᵥ z) a) = _
  rw [map_sub, RingHom.map_mulVec, RingHom.map_mulVec]
  rfl

/-- **The integral Kummer cocycle lifts to the finite free model** (tex 5285–5312): it is
cohomologous to `j(v)` for a cycle `v` of `kummerModel kp`. PROVED. -/
theorem exists_kummer_model_cycle {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {E : WeierstrassCurve K} [E.IsElliptic]
    {hFull : ∀ n : ℕ, FullTorsion K S E (2 ^ n)} (kp : KummerPerfect S E hFull)
    {Pt : E.toAffine.Point} {R : ℕ → (E.baseChange (KS K S)).toAffine.Point}
    (hR : ZInQ.Manuscript.RC.CalPoint.IsGlobalDivTower E Pt R) :
    ∃ (v : Fin (kummerModel kp).m0 ⊕ Unit ⊕ Fin (kummerModel kp).m1 → ℤ_[2])
      (b : (compactKummerComplex S E hFull).X 0),
      (kummerModel kp).d1 *ᵥ v = 0 ∧
      ((compactKummerComplex S E hFull).d 0 1).hom b =
        (show (compactKummerComplex S E hFull).X 1 from
          ((GHom.toCC (kummerModelHom kp)).f 1).hom
            (show (kummerModel kp).toGCx.toCC.X 1 from v)) -
          (show (compactKummerComplex S E hFull).X 1 from kummerSelmerCochain S E hFull hR) ∧
      (kummerModelHom kp).f 1 1 rfl (show (kummerModel kp).toGCx.X 1 from v) =
        kummerSelmerCochain S E hFull hR + (selCx (tateKummerSelData S E hFull)).d 0 1 rfl
          (show (selCx (tateKummerSelData S E hFull)).X 0 from b) := by
  have := kummerModelHom_quasiIso kp
  have hκ : ((compactKummerComplex S E hFull).d 1 2).hom (kummerSelmerCochain S E hFull hR) = 0 :=
    (GCx.toCC_d_hom _ 1 2 rfl _).trans (kummerSelmerCochain_d S E hFull hR)
  obtain ⟨v, hv, b, hb⟩ := exists_cycle_of_quasiIsoAt (GHom.toCC (kummerModelHom kp)) _ hκ
  refine ⟨v, b, (GCx.toCC_d_hom (kummerModel kp).toGCx 1 2 rfl v).symm.trans hv, hb, ?_⟩
  have h := (GCx.toCC_d_hom (selCx (tateKummerSelData S E hFull)) 0 1 rfl b).symm.trans hb
  exact (eq_sub_iff_add_eq.mp h).symm.trans (add_comm _ _)

/-- The rationalized integral Kummer cocycle is a cocycle. PROVED. -/
theorem rational_kummer_closed {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (E : WeierstrassCurve K) [E.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S E (2 ^ n)) {Pt : E.toAffine.Point}
    {R : ℕ → (E.baseChange (KS K S)).toAffine.Point}
    (hR : ZInQ.Manuscript.RC.CalPoint.IsGlobalDivTower E Pt R) :
    ((rationalKummerComplex S E hFull).d 1 2).hom
      (rationalize ((compactKummerComplex S E hFull).X 1) (kummerSelmerCochain S E hFull hR)) = 0 := by
  have hκ : ((compactKummerComplex S E hFull).d 1 2).hom
      (show (compactKummerComplex S E hFull).X 1 from kummerSelmerCochain S E hFull hR) = 0 :=
    (GCx.toCC_d_hom _ 1 2 rfl _).trans (kummerSelmerCochain_d S E hFull hR)
  refine (ModuleCat.ExtendScalars.map_tmul ρQ ((compactKummerComplex S E hFull).d 1 2) (1 : ℚ_[2])
    (show (compactKummerComplex S E hFull).X 1 from kummerSelmerCochain S E hFull hR)).trans ?_
  rw [hκ, TensorProduct.tmul_zero]
  exact rfl

/-- **`e₁` of the base-zero realization on the rational Kummer class** of a point, for any repaired
data: the class of `(lim f₁) · v` for a model cycle `v` cohomologous to the Kummer cocycle of a
tower of the point. PROVED. -/
theorem e1_ratKummer_eq (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (S : Set (HeightOneSpectrum (𝓞 C.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))
    (hdiv : GlobalDivisionTowers S (curveOver ℓ C.K))
    (Z : ZInQ.Contrib.OneProof.Ms2CentralFibre.BaseZeroRepair A.Q ‹_› C.K S hFull)
    {Pt : (curveOver ℓ C.K).toAffine.Point}
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : ZInQ.Manuscript.RC.CalPoint.IsGlobalDivTower (curveOver ℓ C.K) Pt R)
    (v : Fin Z.M.m0 ⊕ Unit ⊕ Fin Z.M.m1 → ℤ_[2]) (hv : Z.M.d1 *ᵥ v = 0)
    (b : (compactKummerComplex S (curveOver ℓ C.K) hFull).X 0)
    (hb : ((compactKummerComplex S (curveOver ℓ C.K) hFull).d 0 1).hom b =
      (show (compactKummerComplex S (curveOver ℓ C.K) hFull).X 1 from
        ((GHom.toCC Z.j).f 1).hom (show Z.M.toGCx.toCC.X 1 from v)) -
        (show (compactKummerComplex S (curveOver ℓ C.K) hFull).X 1 from
          kummerSelmerCochain S (curveOver ℓ C.K) hFull hR)) :
    ∃ hy : ((ZInQ.Contrib.OneProof.Ms2CentralFibre.CmpMats.lim U Z.cmp).f1.map ρQ) *ᵥ (ρQ ∘ v) ∈
        LinearMap.ker (centralFibreOf A.Q).d1.mulVecLin,
      (baseZeroRealization A.Q ‹_› C.K S hFull Z).e1 (ratKummer ‹_› C.K S hFull hdiv Pt) =
        Submodule.Quotient.mk ⟨_, hy⟩ := by
  have := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
  have hc' := rational_kummer_closed S (curveOver ℓ C.K) hFull hR
  obtain ⟨hy, hf1⟩ := KummerRepair.toRealization_f1_degOneClass Z hU
    (centralD0_eq _ hU _ _ _) (centralD1_eq _ hU _ _ _) (centralD2_eq _ hU _ _ _) v hv
    (kummerSelmerCochain S (curveOver ℓ C.K) hFull hR) b hb hc'
  refine ⟨hy, Eq.trans ?_ hf1⟩
  change (KummerRepair.toRealization Z hU (centralD0_eq _ hU _ _ _) (centralD1_eq _ hU _ _ _)
    (centralD2_eq _ hU _ _ _)).f1 ((HomologicalComplex.homologyMap
      (𝟙 (ZInQ.Contrib.OneProof.GenuineSelmerB.kummerK0 ‹_› C.K S hFull)) 1).hom
      (ratKummer ‹_› C.K S hFull hdiv Pt)) = _
  rw [HomologicalComplex.homologyMap_id]
  exact congrArg _ (rationalKummerClass_eq_degOneClass S (curveOver ℓ C.K) hFull hdiv hR hc')

omit [(Ecurve ℓ).IsElliptic] in
/-- `toQ` of a limit identity, with `d⁰` the reduction of the limit of the stage matrices.
PROVED. -/
theorem toQ_eq_of_ulim {ι0 ι1 ι2 ι3 α : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype α]
    (C : FourCx ℚ_[2] ι0 ι1 ι2 ι3) (jay : ℕ → ι1 → ℤ_[2]) (L : Matrix ι1 α ℤ_[2])
    (Dm : ℕ → Matrix ι1 ι0 ℤ_[2]) (v : α → ℤ_[2]) (z : ι0 → ℤ_[2])
    (hC0 : C.d0 = (ulimMat U Dm).map ρQ) (hz : ulimVec U jay = L *ᵥ v - ulimMat U Dm *ᵥ z) :
    toQ (ulimVec U jay) = L.map ρQ *ᵥ (ρQ ∘ v) - C.d0 *ᵥ (ρQ ∘ z) := by
  rw [hz, toQ_sub_mulVec, hC0]

/-- **The field `hjay` of `Ms75Final.BaseZeroInputs4LAt`, for the genuine stage comparisons and
every inverse datum** (tex 3895–3986, 3951–3968, 5315–5353). PROVED. -/
theorem hjay_genuine (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (S : Set (HeightOneSpectrum (𝓞 C.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))
    (hh : F.h 0 = 1) (hSupp : StageKummerSupport A.P S A.Gs)
    (hleaf : ChainKummerUnramified A.P hFull)
    (cp : CSTParam (Ecurve ℓ)) (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
    (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (stagePin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hdiv : GlobalDivisionTowers S (curveOver ℓ C.K))
    (kp : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      KummerPerfect S (curveOver ℓ C.K) hFull)
    (si : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageInverseInput kp (genuineStageMaps A.Q hh hSupp hleaf)) :
    ∃ hc : toQ (ulimVec U (majStagesL hcomp hM stagePin gross).jay) ∈
        LinearMap.ker (centralFibreOf A.Q).d1.mulVecLin,
      (Submodule.Quotient.mk ⟨_, hc⟩ : matH1 (centralFibreOf A.Q)) =
        (baseZeroRealization A.Q ‹_› C.K S hFull
            (repPinL A S hFull kp (haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
              genuineStageMaps A.Q hh hSupp hleaf) si).1).e1
          (ratKummer ‹_› C.K S hFull hdiv (majPointL hcomp stagePin)) := by
  have := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
  obtain ⟨R, hR⟩ := hdiv (majPointL hcomp stagePin)
  obtain ⟨v, b, hvM, hbCC, hbG⟩ := exists_kummer_model_cycle kp hR
  obtain ⟨z, hz⟩ := limit_identity A.Q hh hSupp hleaf kp si (majSetL_subset hcomp stagePin)
    (majSetL_eventually hcomp stagePin) (majStagesL hcomp hM stagePin gross).jay hR v b hbG
    (fun t hs => ⟨majStageL hcomp hM stagePin (t + 1), majJL hcomp hM stagePin gross t hs,
      majStagesL_jay_succ hcomp hM stagePin gross t hs⟩)
  obtain ⟨hy, he⟩ := e1_ratKummer_eq A S hFull hdiv
    (repPinL A S hFull kp (genuineStageMaps A.Q hh hSupp hleaf) si).1 hR v hvM b hbCC
  obtain ⟨hc, hcls⟩ := matH1_mk_eq_of_eq_sub (centralFibreOf A.Q) _ _ hy (ρQ ∘ z)
    (toQ_eq_of_ulim (centralFibreOf A.Q) _ _ _ v z (centralD0_eq _ hU _ _ _) hz)
  exact ⟨hc, hcls.trans he.symm⟩

end ZInQ.Contrib.OneProof.Ms75Hjay
