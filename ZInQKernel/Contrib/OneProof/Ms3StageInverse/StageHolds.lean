import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Composite

/-!
# The congruences of the comparison from a homotopy inverse modulo `2^s`

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5336–5342).

The fibre-zero differentials of a retained stage are the reductions modulo `2^s` of `stageD0` and of
the constant coefficients of the stage matrices. Hence a homotopy inverse up to `λ` of the genuine
composite over `ℤ₂/2^s`, against these differentials, lifts to the fourteen congruences of the
comparison `cmpWith` modulo `2^s`: the chain-map congruences `c0`–`c2` come from the composite
itself, the other eleven from the inverse.

* `stageD0_map_eq`, `stageD1_map_eq`, `stageD2_map_eq` (PROVED): the fibre-zero differentials;
* **`holds_of_lamInverse`** (PROVED): the congruences of `cmpWith` modulo `2^s`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open Matrix NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz stageD0)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CmpMats stageFibreSelRetract)
open ZInQ.Contrib.OneProof.Ms3StageMaps
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}
  {K : Type} [Field K] [NumberField K] [(curveOver ℓ K).IsElliptic]
  {S : Set (HeightOneSpectrum (𝓞 K))}
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)}
  {Q : GenuineStageSTURS P h28 hI hInj U hU G HC}

/-- **The fibre-zero differential in degree `0`** is the reduction of `stageD0`. PROVED. -/
theorem stageD0_map_eq (s : ℕ) (hs : s ∈ G) :
    (stageD0 Q.pre.mats s).map (Ideal.Quotient.mk (twoAdicStage s)) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d0 := by
  ext a b
  exact (ZInQ.Contrib.OneProof.MsHeegnerStages.StageChainsS.fibre0_d0 Q.pre hs a b).symm

/-- **The fibre-zero differential in degree `1`** is the reduction of the constant
coefficients. PROVED. -/
theorem stageD1_map_eq (s : ℕ) (hs : s ∈ G) :
    ((Q.pre.mats s).d1.map PowerSeries.constantCoeff).map (Ideal.Quotient.mk (twoAdicStage s)) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d1 := by
  ext a b
  exact (ZInQ.Contrib.OneProof.Ms2CentralFibre.StageChainsS.fibre0_d1 Q.pre hs a b).symm

/-- **The fibre-zero differential in degree `2`** is the reduction of the constant
coefficients. PROVED. -/
theorem stageD2_map_eq (s : ℕ) (hs : s ∈ G) :
    ((Q.pre.mats s).d2.map PowerSeries.constantCoeff).map (Ideal.Quotient.mk (twoAdicStage s)) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d2 := by
  ext a b
  exact (ZInQ.Contrib.OneProof.Ms2CentralFibre.StageChainsS.fibre0_d2 Q.pre hs a b).symm

/-- Entrywise membership in `I` from equal reductions. PROVED. -/
theorem matIn_of_map_eq {m n : Type} {I : Ideal ℤ_[2]} {X Y : Matrix m n ℤ_[2]}
    (h : X.map (Ideal.Quotient.mk I) = Y.map (Ideal.Quotient.mk I)) :
    ZInQ.Contrib.OneProof.Ms2CentralFibre.MatIn I (X - Y) :=
  fun a b => mem_of_map_eq h a b

variable (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S (curveOver ℓ K) hFull)
  (I : StageMapsInput Q K S hFull) (s : ℕ) (hs : s ∈ G)

/-- **The fourteen congruences of the comparison modulo `2^s`** from a homotopy inverse up to
`λ` of the genuine composite over `ℤ₂/2^s`, against the reduced differentials of `M_K` and the
fibre-zero differentials of the stage: the lifts of `g, h, k` and `λ` satisfy `CmpMats.Holds`
against `stageD0` and the constant coefficients of the stage matrices. PROVED. -/
theorem holds_of_lamInverse (lam : ℤ_[2])
    (L : LamInverse ((kummerModel hP).d0.map (algebraMap ℤ_[2] (Rz s)))
      ((kummerModel hP).d1.map (algebraMap ℤ_[2] (Rz s)))
      ((kummerModel hP).d2.map (algebraMap ℤ_[2] (Rz s)))
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d0
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d1
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d2
      (compMat0 I (kummerModel hP) (kummerModelHom hP) s hs)
      (compMat1 I (kummerModel hP) (kummerModelHom hP) s hs)
      (compMat2 I (kummerModel hP) (kummerModelHom hP) s hs)
      (compMat3 I (kummerModel hP) (kummerModelHom hP) s hs) (algebraMap ℤ_[2] (Rz s) lam)) :
    (cmpWith hP I s hs (liftMat s L.g0) (liftMat s L.g1) (liftMat s L.g2) (liftMat s L.g3)
      (liftMat s L.h1) (liftMat s L.h2) (liftMat s L.h3) (liftMat s L.k1) (liftMat s L.k2)
      (liftMat s L.k3) lam).Holds (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
      (stageD0 Q.pre.mats s) ((Q.pre.mats s).d1.map PowerSeries.constantCoeff)
      ((Q.pre.mats s).d2.map PowerSeries.constantCoeff) (twoAdicStage s) := by
  have hq : (Ideal.Quotient.mk (twoAdicStage s) : ℤ_[2] →+* Rz s) =
      algebraMap ℤ_[2] (Rz s) := (Ideal.Quotient.algebraMap_eq (twoAdicStage s)).symm
  have c0 := compMat1_mul_d0 I (kummerModel hP) (kummerModelHom hP) s hs
  have c1 := compMat2_mul_d1 I (kummerModel hP) (kummerModelHom hP) s hs
  have c2 := compMat3_mul_d2 I (kummerModel hP) (kummerModelHom hP) s hs
  refine ⟨matIn_of_map_eq ?_, matIn_of_map_eq ?_, matIn_of_map_eq ?_, matIn_of_map_eq ?_,
    matIn_of_map_eq ?_, matIn_of_map_eq ?_, matIn_of_map_eq ?_, matIn_of_map_eq ?_,
    matIn_of_map_eq ?_, matIn_of_map_eq ?_, matIn_of_map_eq ?_, matIn_of_map_eq ?_,
    matIn_of_map_eq ?_, matIn_of_map_eq ?_⟩
  all_goals
    simp only [cmpWith, Matrix.map_mul, map_add_quot, map_smul_one_quot, liftMat_map,
      stageD0_map_eq s hs, stageD1_map_eq s hs, stageD2_map_eq s hs]
    rw [hq]
  · exact c0
  · exact c1
  · exact c2
  · exact L.d0
  · exact L.d1
  · exact L.d2
  · exact L.e0
  · exact L.e1
  · exact L.e2
  · exact L.e3
  · exact L.e0'
  · exact L.e1'
  · exact L.e2'
  · exact L.e3'

end ZInQ.Contrib.OneProof.Ms3StageInverse
