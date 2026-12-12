import ZInQKernel.Contrib.OneProof.Ms75Hjay.StageCongruence
import ZInQKernel.Contrib.OneProof.Ms75Hjay.CycleLift

/-!
# The field `hjay` of base zero, step H4: the limit and the assembly

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986), the realization of the central fibre
(tex 3951–3968), the comparison maps (tex 5315–5353).

* `stageJ_cycle` (PROVED): the Kummer cycle of a stage is a cycle of the fibre cone;
* `stage_witness` (PROVED): for every inverse datum `si`, at every retained stage, the `f₁`-entry of
  the comparison sequence applied to `v` agrees with the lifted Kummer coordinates up to `stageD0`,
  modulo `2^s`.

Kinds: PROVED. No new hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Hjay

open Matrix NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Manuscript.RC.BaseZeroAssembly (SplitNormStage)
open ZInQ.Manuscript.RC.CalPoint (IsGlobalDivTower kummerSelmerCochain)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Contrib.OneProof.MsHeegnerStages (stageFibreData stageD0)
open ZInQ.Contrib.OneProof.Ms2Heegner (StageJInputs)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel kummerModelHom StageInverseInput
  cmpSeq cmpSeq_of_mem)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (genuineStageMaps StageKummerSupport ChainKummerUnramified)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Contrib.CloudB3E2.NormCochain
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Gc : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Gc.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {Gs : Set ℕ}
  {I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t}

/-- **The Kummer cycle of a stage is a cycle of the fibre cone.** PROVED. -/
theorem stageJ_cycle {Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)}
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} {St : SplitNormStage Pt} {t : ℕ}
    {hs : t + 1 ∈ Gs} (J : StageJInputs I Q St t hs) :
    (selCx (stageFibreData P (t + 1))).d 1 2 rfl
      ((J.jG, J.jU, J.jL) : selT (stageFibreData P (t + 1)) 1) = 0 := by
  rw [selD_one_fibre]
  exact Prod.ext J.hjG (Prod.ext J.hjU (sub_eq_zero.mpr J.hj))

variable {S : Set (HeightOneSpectrum (𝓞 C.K))}
  {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}

/-- **The stage witness, for every inverse datum** (tex 3912–3919, 5315–5353): at a retained
stage `t + 1`, the `f₁`-entry of the comparison sequence of `si` applied to `v` agrees with the
lifted Kummer coordinates of the stage up to `stageD0 · w`, modulo `2^(t+1)`. Only the `f`-entries
of `si` (the lifts of the genuine composites) enter. PROVED. -/
theorem stage_witness [(curveOver ℓ C.K).IsElliptic]
    (Q : GenuineStageSTURS P h28 hI hInj U hU Gs (e2ProviderOnS P I))
    (hh : Fam.h x = 1) (hSupp : StageKummerSupport P S Gs) (hleaf : ChainKummerUnramified P hFull)
    (kp : KummerPerfect S (curveOver ℓ C.K) hFull)
    (si : StageInverseInput kp (genuineStageMaps Q hh hSupp hleaf))
    (t : ℕ) (hs : t + 1 ∈ Gs) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {St : SplitNormStage Pt} (J : StageJInputs I Q.pre St t hs)
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) Pt R)
    (v : Fin (kummerModel kp).m0 ⊕ Unit ⊕ Fin (kummerModel kp).m1 → ℤ_[2])
    (b : (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).X 0)
    (hb : (kummerModelHom kp).f 1 1 rfl (show (kummerModel kp).toGCx.X 1 from v) =
        kummerSelmerCochain S (curveOver ℓ C.K) hFull hR +
          (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).d 0 1 rfl b) :
    ∃ w : Fin Q.pre.m0 → ℤ_[2], ∀ a : cD1 Q.pre.m0 Q.pre.m1 0,
      ((cmpSeq si (t + 1)).f1 *ᵥ v) a - J.jay (Fintype.equivFin (cD1 Q.pre.m0 Q.pre.m1 0) a) -
        (stageD0 Q.pre.mats (t + 1) *ᵥ w) a ∈ twoAdicStage (t + 1) := by
  rw [cmpSeq_of_mem si hs]
  exact stage_congruence Q hh hSupp hleaf (kummerModel kp) (kummerModelHom kp) t hs hR v b hb
    ((J.jG, J.jU, J.jL) : selT (stageFibreData P (t + 1)) 1) (stageJ_cycle J) J.hjcls J.jay J.hjay

/-- The ultralimit of a constant vector. PROVED. -/
theorem ulimVec_const' {σ : Type} (v : σ → ℤ_[2]) :
    ZInQ.Manuscript.RC.Limits.ulimVec U (fun _ => v) = v :=
  funext fun a => (ZInQ.Manuscript.RC.Limits.ulimVec_apply U _ a).trans
    (ZInQ.Manuscript.RC.Limits.ulim_const U (v a))

/-- **The limit identity** (tex 3961–3968, 4345–4348): if the stage Kummer coordinates `jay` are,
on a `U`-large set of retained stages, the lifted coordinates of Kummer cycles of the stages, then
`lim jay = (lim f₁) · v - (lim stageD0) · z` for some `z`. PROVED. -/
theorem limit_identity [(curveOver ℓ C.K).IsElliptic]
    (Q : GenuineStageSTURS P h28 hI hInj U hU Gs (e2ProviderOnS P I))
    (hh : Fam.h x = 1) (hSupp : StageKummerSupport P S Gs) (hleaf : ChainKummerUnramified P hFull)
    (kp : KummerPerfect S (curveOver ℓ C.K) hFull)
    (si : StageInverseInput kp (genuineStageMaps Q hh hSupp hleaf))
    {G' : Set ℕ} (hsub : G' ⊆ Gs) (hG' : ∀ᶠ s in (U : Filter ℕ), s ∈ G')
    (jay : ℕ → cD1 Q.pre.m0 Q.pre.m1 0 → ℤ_[2]) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) Pt R)
    (v : Fin (kummerModel kp).m0 ⊕ Unit ⊕ Fin (kummerModel kp).m1 → ℤ_[2])
    (b : (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).X 0)
    (hb : (kummerModelHom kp).f 1 1 rfl (show (kummerModel kp).toGCx.X 1 from v) =
        kummerSelmerCochain S (curveOver ℓ C.K) hFull hR +
          (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).d 0 1 rfl b)
    (hstage : ∀ t (hs : t + 1 ∈ G'), ∃ (St : SplitNormStage Pt)
      (J : StageJInputs I Q.pre St t (hsub hs)),
        ∀ a, jay (t + 1) a = J.jay (Fintype.equivFin (cD1 Q.pre.m0 Q.pre.m1 0) a)) :
    ∃ z : Fin Q.pre.m0 → ℤ_[2], ZInQ.Manuscript.RC.Limits.ulimVec U jay =
      (ZInQ.Manuscript.RC.Limits.ulimMat U (fun s => (cmpSeq si s).f1)) *ᵥ v -
        (ZInQ.Manuscript.RC.Limits.ulimMat U (stageD0 Q.pre.mats)) *ᵥ z := by
  have hw : ∀ s, ∃ w : Fin Q.pre.m0 → ℤ_[2], s ∈ G' → ∀ a,
      jay s a - ((cmpSeq si s).f1 *ᵥ v - stageD0 Q.pre.mats s *ᵥ w) a ∈ twoAdicStage s := by
    intro s
    rcases s with _ | t
    · exact ⟨0, fun h => absurd (Q.pre.hpos 0 (hsub h)) (lt_irrefl 0)⟩
    · rcases Classical.em (t + 1 ∈ G') with h | h
      · obtain ⟨St, J, hJ⟩ := hstage t h
        obtain ⟨w, hw⟩ := stage_witness Q hh hSupp hleaf kp si t (hsub h) J hR v b hb
        refine ⟨w, fun _ a => ?_⟩
        have e : jay (t + 1) a - ((cmpSeq si (t + 1)).f1 *ᵥ v -
            stageD0 Q.pre.mats (t + 1) *ᵥ w) a =
            -(((cmpSeq si (t + 1)).f1 *ᵥ v) a -
              J.jay (Fintype.equivFin (cD1 Q.pre.m0 Q.pre.m1 0) a) -
                (stageD0 Q.pre.mats (t + 1) *ᵥ w) a) := by
          rw [hJ a, Pi.sub_apply]
          ring
        rw [e]
        exact (twoAdicStage (t + 1)).neg_mem (hw a)
      · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using hw
  refine ⟨ZInQ.Manuscript.RC.Limits.ulimVec U w, ?_⟩
  rw [ZInQ.Manuscript.RC.Limits.ulimVec_eq_of_sub_mem
      ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage_tendsToZero hU
      (hG'.mono fun s hs a => hw s hs a),
    ZInQ.Manuscript.RC.Limits.ulimVec_sub U (fun s => (cmpSeq si s).f1 *ᵥ v)
      (fun s => stageD0 Q.pre.mats s *ᵥ w s),
    ZInQ.Manuscript.RC.Limits.ulimVec_mulVec U (fun s => (cmpSeq si s).f1) (fun _ => v),
    ZInQ.Manuscript.RC.Limits.ulimVec_mulVec U (stageD0 Q.pre.mats) w, ulimVec_const']

end ZInQ.Contrib.OneProof.Ms75Hjay
