import ZInQKernel.Contrib.OneProof.Ms75Hjay.StageClass
import ZInQKernel.Contrib.OneProof.Ms75Hjay.KummerStage

/-!
# The field `hjay` of base zero, step H3c: the stage congruence

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986), display (4.5) in the fibre `t = 0`
(tex 3912–3919), the stage comparison (tex 3933–3938, 5315–5335).

At a retained stage `s = t + 1` of the genuine stage comparisons `ιₛ` (`Ms7Mx.E4.genuineStageMaps`),
let `v` be a cycle of the finite free model `M_K = kummerModel kp` with `j(v) = (a_R, u_R, 0) + d b`
in `C_K`, and let `Y` be a cycle of the fibre cone whose global class is `fibKummer P` (the Kummer
cycle `j_s(b₁)` of the stage), with lifted model coordinates `jay`. Then the lifted matrix of the
genuine composite applied to `v` agrees with `jay` up to the `t = 0` stage differential, modulo
`2^s`: `fₛ · v ≡ jay + stageD0 · w (mod 2^s)`.

* `genuineStageMaps_fst_kummer` (PROVED): the global component of `ιₛ(1 ⊗ (a_R, u_R, 0))`;
* `genuineStageMaps_kummer_cycle` (PROVED): it is a cycle;
* `genuineStageMaps_jv` (PROVED): `ιₛ(1 ⊗ j(v)) = Y + d W` (from `fibCls_coef_globalKummer` and
  `exists_selD_eq_sub_of_fibCls`);
* `compAt_one_eq` (PROVED): the genuine composite on `v` is `p(Y) + d₀(p W)`;
* **`stage_congruence`** (PROVED).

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
open ZInQ.Manuscript.RC.CalPoint (IsGlobalDivTower kummerSelmerCochain)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData compactKummerComplex)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Contrib.OneProof.MsHeegnerStages (stageFibreData stageSelData Rz fib0 bcCx bcHom
  blockEquiv bcBlock selBcEquiv stageD0 piScalarRight_one_tmul)
open ZInQ.Contrib.OneProof.Ms2Heegner (fibCls fibKummer)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (stageFibreSelRetract)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel kummerModelHom liftMat compMat1
  compAt)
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
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}
  (Q : GenuineStageSTURS P h28 hI hInj U hU Gs (e2ProviderOnS P I))
  (hh : Fam.h x = 1) (hSupp : StageKummerSupport P S Gs) (hleaf : ChainKummerUnramified P hFull)

/-- **The global component of the genuine stage comparison on `1 ⊗ (a_R, u_R, 0)`** is
`1 ⊗ c(a_R)` (`coefModTGlob`). PROVED. -/
theorem genuineStageMaps_fst_kummer (t : ℕ) (hs : t + 1 ∈ Gs)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) Pt R) :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    letI := (fib0 (t + 1)).toAlgebra
    (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl
        ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] kummerSelmerCochain S (curveOver ℓ C.K) hFull hR)).1 =
      (1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)]
        ((ZInQ.Contrib.OneProof.Ms7Mx.E4.coefModTGlob P hFull (t + 1) hh (hSupp (t + 1) hs).2.1).f
          ((1 : ℕ) : ℤ) (ZInQ.Manuscript.RC.CalPoint.globalKummerCochain hR)) :=
  rfl

/-- **`ιₛ(1 ⊗ (a_R, u_R, 0))` is a cycle of the fibre cone.** PROVED. -/
theorem genuineStageMaps_kummer_cycle (t : ℕ) (hs : t + 1 ∈ Gs)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) Pt R) :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    (selCx (stageFibreData P (t + 1))).d 1 2 rfl
      (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl
        ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] kummerSelmerCochain S (curveOver ℓ C.K) hFull hR)) = 0 := by
  have := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
  refine (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).comm 1 2 1 2 rfl rfl rfl rfl
    ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] kummerSelmerCochain S (curveOver ℓ C.K) hFull hR)).symm.trans ?_
  change ((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 2 2 rfl
    (LinearMap.baseChange (Rz (t + 1))
      ((selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).d 1 2 rfl)
        ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] kummerSelmerCochain S (curveOver ℓ C.K) hFull hR)) = 0
  rw [LinearMap.baseChange_tmul, ZInQ.Manuscript.RC.CalPoint.kummerSelmerCochain_d,
    TensorProduct.tmul_zero]
  exact (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 2 2 rfl).map_zero

/-- **`ιₛ(1 ⊗ j(v)) = Y + d W`** (tex 3912–3919): for a cycle `v` of `M_K` with
`j(v) = (a_R, u_R, 0) + d b` and a cycle `Y` of the fibre cone with global class `fibKummer P`.
PROVED. -/
theorem genuineStageMaps_jv [(curveOver ℓ C.K).IsElliptic]
    (M : ZInQ.Contrib.CloudB3RC53.ClearingComplex.BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)))
    (t : ℕ) (hs : t + 1 ∈ Gs) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) Pt R)
    (v : M.toGCx.X 1)
    (b : (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).X 0)
    (hb : j.f 1 1 rfl v =
        kummerSelmerCochain S (curveOver ℓ C.K) hFull hR +
          (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).d 0 1 rfl b)
    (Y : selT (stageFibreData P (t + 1)) 1)
    (hY : (selCx (stageFibreData P (t + 1))).d 1 2 rfl Y = 0)
    (hYcls : fibCls P (t + 1) Y.1 = fibKummer P t (I t hs) Pt) :
    ∃ W : selT (stageFibreData P (t + 1)) 0,
      ((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl
          ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] j.f 1 1 rfl v) =
        (show (selCx (stageFibreData P (t + 1))).X 1 from Y) +
          (selCx (stageFibreData P (t + 1))).d 0 1 rfl W := by
  have hXcls : fibCls P (t + 1) (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl
      ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] kummerSelmerCochain S (curveOver ℓ C.K) hFull hR)).1 =
        fibKummer P t (I t hs) Pt := by
    rw [genuineStageMaps_fst_kummer Q hh hSupp hleaf t hs hR]
    exact fibCls_coef_globalKummer hFull hh t (I t hs) _ hR
  obtain ⟨w1, hw1⟩ := exists_selD_eq_sub_of_fibCls hh Q.pre hs
    (ZInQ.Contrib.OneProof.Ms2Heegner.fibreCochainComparison_of_inputs t (I t hs)) _ Y
    (genuineStageMaps_kummer_cycle Q hh hSupp hleaf t hs hR) hY (hXcls.trans hYcls.symm)
  refine ⟨(show (selCx (stageFibreData P (t + 1))).X 0 from w1) +
    ((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 0 0 rfl
    ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] b), ?_⟩
  have e : ((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl
      ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]]
        (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).d 0 1 rfl b) =
      (selCx (stageFibreData P (t + 1))).d 0 1 rfl
        (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 0 0 rfl
          ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] b)) :=
    ((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).comm 0 1 0 1 rfl rfl rfl rfl
      ((1 : Rz (t + 1)) ⊗ₜ[ℤ_[2]] b)
  rw [hb, TensorProduct.tmul_add]
  refine ((((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl).map_add _ _).trans ?_
  have key : ∀ {M : Type} [AddCommGroup M] (A B Yv dw : M), dw = A - Yv →
      A + B = Yv + (dw + B) := by
    intro M _ A B Yv dw h
    rw [h]
    abel
  rw [e, map_add]
  exact key _ _ _ _ hw1

/-- The genuine composite at degree one, unfolded. PROVED. -/
theorem compAt_one_unfold [(curveOver ℓ C.K).IsElliptic]
    (M : ZInQ.Contrib.CloudB3RC53.ClearingComplex.BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)))
    (t : ℕ) (hs : t + 1 ∈ Gs) (y : Fin M.m0 ⊕ Unit ⊕ Fin M.m1 → Rz (t + 1)) :
    compAt (genuineStageMaps Q hh hSupp hleaf) M j (t + 1) hs 1 y =
      (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl
        (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl
          ((bcHom (Rz (t + 1)) j).f 1 1 rfl (blockEquiv (Rz (t + 1)) M 1 y))) :=
  rfl

/-- `blockEquiv` on the reduction of an integral vector is `1 ⊗ v`. PROVED. -/
theorem blockEquiv_one_algebraMap
    (M : ZInQ.Contrib.CloudB3RC53.ClearingComplex.BlockComplex ℤ_[2]) (s : ℕ)
    (v : Fin M.m0 ⊕ Unit ⊕ Fin M.m1 → ℤ_[2]) :
    blockEquiv (Rz s) M 1 (algebraMap ℤ_[2] (Rz s) ∘ v) =
      (1 : Rz s) ⊗ₜ[ℤ_[2]] (show M.toGCx.X 1 from v) :=
  ((TensorProduct.piScalarRight ℤ_[2] (Rz s) (Rz s)
    (Fin M.m0 ⊕ Unit ⊕ Fin M.m1)).symm_apply_eq).mpr (piScalarRight_one_tmul (Rz s) v).symm

omit [(Ecurve ℓ).IsElliptic] in
/-- The base-changed comparison on `1 ⊗ v`. PROVED. -/
theorem bcHom_one_tmul [(curveOver ℓ C.K).IsElliptic]
    (M : ZInQ.Contrib.CloudB3RC53.ClearingComplex.BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull))) (s : ℕ)
    (v : M.toGCx.X 1) :
    (bcHom (Rz s) j).f 1 1 rfl ((1 : Rz s) ⊗ₜ[ℤ_[2]] v) = (1 : Rz s) ⊗ₜ[ℤ_[2]] j.f 1 1 rfl v :=
  LinearMap.baseChange_tmul _ _ _

/-- The projection of the stage retract carries the cone differential to the model `d₀`.
PROVED. -/
theorem retract_p_d (t : ℕ) (hs : t + 1 ∈ Gs) (W : (selCx (stageFibreData P (t + 1))).X 0) :
    (show cD1 Q.pre.m0 Q.pre.m1 0 → Rz (t + 1) from
      (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl ((selCx (stageFibreData P (t + 1))).d 0 1 rfl W)) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs (t + 1) hs).st0).d0 *ᵥ
        (stageFibreSelRetract Q.pre hs).p.f 0 0 rfl W :=
  (stageFibreSelRetract Q.pre hs).p.comm 0 1 0 1 rfl rfl rfl rfl W

/-- **The genuine composite on `v` is `p(Y + d W)`** (tex 3912–3919, 5315–5335). PROVED. -/
theorem compAt_one_eq [(curveOver ℓ C.K).IsElliptic]
    (M : ZInQ.Contrib.CloudB3RC53.ClearingComplex.BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)))
    (t : ℕ) (hs : t + 1 ∈ Gs) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) Pt R)
    (v : Fin M.m0 ⊕ Unit ⊕ Fin M.m1 → ℤ_[2])
    (b : (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).X 0)
    (hb : j.f 1 1 rfl (show M.toGCx.X 1 from v) =
        kummerSelmerCochain S (curveOver ℓ C.K) hFull hR +
          (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).d 0 1 rfl b)
    (Y : selT (stageFibreData P (t + 1)) 1)
    (hY : (selCx (stageFibreData P (t + 1))).d 1 2 rfl Y = 0)
    (hYcls : fibCls P (t + 1) Y.1 = fibKummer P t (I t hs) Pt) :
    ∃ W : selT (stageFibreData P (t + 1)) 0,
      compAt (genuineStageMaps Q hh hSupp hleaf) M j (t + 1) hs 1
          (algebraMap ℤ_[2] (Rz (t + 1)) ∘ v) =
        (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl
          ((show (selCx (stageFibreData P (t + 1))).X 1 from Y) +
            (selCx (stageFibreData P (t + 1))).d 0 1 rfl W) := by
  obtain ⟨W, hW⟩ := genuineStageMaps_jv Q hh hSupp hleaf M j t hs hR
    (show M.toGCx.X 1 from v) b hb Y hY hYcls
  refine ⟨W, ?_⟩
  refine (compAt_one_unfold Q hh hSupp hleaf M j t hs (algebraMap ℤ_[2] (Rz (t + 1)) ∘ v)).trans ?_
  refine (congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl
    (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl
      ((bcHom (Rz (t + 1)) j).f 1 1 rfl z))) (blockEquiv_one_algebraMap M (t + 1) v)).trans ?_
  refine (congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl
    (((genuineStageMaps Q hh hSupp hleaf).ι (t + 1) hs).f 1 1 rfl z))
      (bcHom_one_tmul M j (t + 1) (show M.toGCx.X 1 from v))).trans ?_
  exact congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl z) hW

/-- The reduction of the lifted genuine matrix applied to `v` is the genuine composite on the
reduction of `v`. PROVED. -/
theorem mk_liftMat_compMat1_mulVec [(curveOver ℓ C.K).IsElliptic]
    (M : ZInQ.Contrib.CloudB3RC53.ClearingComplex.BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)))
    (t : ℕ) (hs : t + 1 ∈ Gs) (v : Fin M.m0 ⊕ Unit ⊕ Fin M.m1 → ℤ_[2])
    (a : cD1 Q.pre.m0 Q.pre.m1 0) :
    Ideal.Quotient.mk (twoAdicStage (t + 1))
        ((liftMat (t + 1) (compMat1 (genuineStageMaps Q hh hSupp hleaf) M j (t + 1) hs) *ᵥ v) a) =
      (show cD1 Q.pre.m0 Q.pre.m1 0 → Rz (t + 1) from
        compAt (genuineStageMaps Q hh hSupp hleaf) M j (t + 1) hs 1
          (algebraMap ℤ_[2] (Rz (t + 1)) ∘ v)) a := by
  rw [RingHom.map_mulVec]
  exact congrFun (ZInQ.Contrib.OneProof.Ms3StageMaps.liftMat_toMatrix'_mulVec
    (m := cD1 Q.pre.m0 Q.pre.m1 0) (n := ZInQ.Contrib.OneProof.Ms3StageMaps.MA1 M) (t + 1)
    (compAt (genuineStageMaps Q hh hSupp hleaf) M j (t + 1) hs 1)
    (algebraMap ℤ_[2] (Rz (t + 1)) ∘ v)) a

/-- The reduction of `stageD0 · w` is the model `d₀` on the reduction of `w`. PROVED. -/
theorem mk_stageD0_mulVec (t : ℕ) (hs : t + 1 ∈ Gs)
    (w : Fin Q.pre.m0 → ℤ_[2]) (a : cD1 Q.pre.m0 Q.pre.m1 0) :
    Ideal.Quotient.mk (twoAdicStage (t + 1)) ((stageD0 Q.pre.mats (t + 1) *ᵥ w) a) =
      ((ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs (t + 1) hs).st0).d0 *ᵥ
        (Ideal.Quotient.mk (twoAdicStage (t + 1)) ∘ w)) a := by
  rw [RingHom.map_mulVec]
  have hD : (stageD0 Q.pre.mats (t + 1)).map (Ideal.Quotient.mk (twoAdicStage (t + 1))) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs (t + 1) hs).st0).d0 := by
    ext a' c
    exact (ZInQ.Contrib.OneProof.MsHeegnerStages.StageChainsS.fibre0_d0 Q.pre hs a' c).symm
  exact congrArg (fun A => (A *ᵥ (Ideal.Quotient.mk (twoAdicStage (t + 1)) ∘ w)) a) hD

/-- `L = j + d → L - j - d = 0`. PROVED. -/
theorem sub_sub_eq_zero_of_eq {A : Type} [CommRing A] {L j' d : A} (h : L = j' + d) :
    L - j' - d = 0 := by
  rw [h]
  ring

/-- **The genuine composite on `v` is `p(Y) + d₀(p W)`**, as functions. PROVED. -/
theorem compAt_sum [(curveOver ℓ C.K).IsElliptic]
    (M : ZInQ.Contrib.CloudB3RC53.ClearingComplex.BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)))
    (t : ℕ) (hs : t + 1 ∈ Gs) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) Pt R)
    (v : Fin M.m0 ⊕ Unit ⊕ Fin M.m1 → ℤ_[2])
    (b : (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).X 0)
    (hb : j.f 1 1 rfl (show M.toGCx.X 1 from v) =
        kummerSelmerCochain S (curveOver ℓ C.K) hFull hR +
          (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).d 0 1 rfl b)
    (Y : selT (stageFibreData P (t + 1)) 1)
    (hY : (selCx (stageFibreData P (t + 1))).d 1 2 rfl Y = 0)
    (hYcls : fibCls P (t + 1) Y.1 = fibKummer P t (I t hs) Pt) :
    ∃ W : selT (stageFibreData P (t + 1)) 0,
      (show cD1 Q.pre.m0 Q.pre.m1 0 → Rz (t + 1) from
        compAt (genuineStageMaps Q hh hSupp hleaf) M j (t + 1) hs 1
          (algebraMap ℤ_[2] (Rz (t + 1)) ∘ v)) =
        (show cD1 Q.pre.m0 Q.pre.m1 0 → Rz (t + 1) from
          (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl Y) +
          (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs (t + 1) hs).st0).d0 *ᵥ
            (stageFibreSelRetract Q.pre hs).p.f 0 0 rfl W := by
  obtain ⟨W, hW⟩ := compAt_one_eq Q hh hSupp hleaf M j t hs hR v b hb Y hY hYcls
  exact ⟨W, hW.trans ((((stageFibreSelRetract Q.pre hs).p.f 1 1 rfl).map_add _ _).trans
    (congrArg _ (retract_p_d Q t hs W)))⟩

/-- **The projection of `Y` has coordinates `jay`.** PROVED. -/
theorem retract_p_Y_coord (t : ℕ) (hs : t + 1 ∈ Gs) (Y : selT (stageFibreData P (t + 1)) 1)
    (jay : Fin (Fintype.card (cD1 Q.pre.m0 Q.pre.m1 0)) → ℤ_[2])
    (hjay : ∀ k, (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0
        (Q.pre.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData P (t + 1)) 1).symm) Y)
        ((Fintype.equivFin (cD1 Q.pre.m0 Q.pre.m1 0)).symm k) =
      Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay k))
    (a : cD1 Q.pre.m0 Q.pre.m1 0) :
    (show cD1 Q.pre.m0 Q.pre.m1 0 → Rz (t + 1) from
      (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl Y) a =
      Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay (Fintype.equivFin (cD1 Q.pre.m0 Q.pre.m1 0) a)) := by
  have hj := hjay (Fintype.equivFin (cD1 Q.pre.m0 Q.pre.m1 0) a)
  rw [Equiv.symm_apply_apply] at hj
  exact hj

/-- **The stage congruence** (tex 3912–3919, 3933–3938, 5315–5335): at a retained stage `t + 1`,
for a cycle `v` of the model with `j(v) = (a_R, u_R, 0) + d b` and a cycle `Y` of the fibre cone with
global class `fibKummer P` and lifted model coordinates `jay`, the lifted matrix `fₛ` of the genuine
composite satisfies `fₛ · v ≡ jay + stageD0 · w (mod 2^s)` for some `w`. PROVED. -/
theorem stage_congruence [(curveOver ℓ C.K).IsElliptic]
    (M : ZInQ.Contrib.CloudB3RC53.ClearingComplex.BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)))
    (t : ℕ) (hs : t + 1 ∈ Gs) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) Pt R)
    (v : Fin M.m0 ⊕ Unit ⊕ Fin M.m1 → ℤ_[2])
    (b : (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).X 0)
    (hb : j.f 1 1 rfl (show M.toGCx.X 1 from v) =
        kummerSelmerCochain S (curveOver ℓ C.K) hFull hR +
          (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull)).d 0 1 rfl b)
    (Y : selT (stageFibreData P (t + 1)) 1)
    (hY : (selCx (stageFibreData P (t + 1))).d 1 2 rfl Y = 0)
    (hYcls : fibCls P (t + 1) Y.1 = fibKummer P t (I t hs) Pt)
    (jay : Fin (Fintype.card (cD1 Q.pre.m0 Q.pre.m1 0)) → ℤ_[2])
    (hjay : ∀ k, (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0
        (Q.pre.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData P (t + 1)) 1).symm) Y)
        ((Fintype.equivFin (cD1 Q.pre.m0 Q.pre.m1 0)).symm k) =
      Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay k)) :
    ∃ w : Fin Q.pre.m0 → ℤ_[2], ∀ a : cD1 Q.pre.m0 Q.pre.m1 0,
      (liftMat (t + 1) (compMat1 (genuineStageMaps Q hh hSupp hleaf) M j (t + 1) hs) *ᵥ v) a -
        jay (Fintype.equivFin (cD1 Q.pre.m0 Q.pre.m1 0) a) -
          (stageD0 Q.pre.mats (t + 1) *ᵥ w) a ∈ twoAdicStage (t + 1) := by
  obtain ⟨W, hsum⟩ := compAt_sum Q hh hSupp hleaf M j t hs hR v b hb Y hY hYcls
  choose w hw using fun c => Ideal.Quotient.mk_surjective (I := twoAdicStage (t + 1))
    ((stageFibreSelRetract Q.pre hs).p.f 0 0 rfl W c)
  refine ⟨w, fun a => ?_⟩
  have hwf : (Ideal.Quotient.mk (twoAdicStage (t + 1)) ∘ w) =
      (stageFibreSelRetract Q.pre hs).p.f 0 0 rfl W := funext hw
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub]
  refine sub_sub_eq_zero_of_eq ((mk_liftMat_compMat1_mulVec Q hh hSupp hleaf M j t hs v a).trans
    ((congrFun hsum a).trans ?_))
  rw [Pi.add_apply]
  refine congrArg₂ (· + ·) (retract_p_Y_coord Q t hs Y jay hjay a) ?_
  rw [← hwf]
  exact (mk_stageD0_mulVec Q t hs w a).symm

end ZInQ.Contrib.OneProof.Ms75Hjay
