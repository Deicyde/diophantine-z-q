import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Transfer
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.BaseChange

/-!
# The stage inverse from a bound on the stage comparisons

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5353).

`StageInverseInput` asks, at `U`-many retained stages, for a homotopy inverse up to `λₛ` of the
genuine composite modulo `2^s`, with `λₛ ∣ 2^B`. By the reduction of `j` modulo `2^s`
(`gLamQI_bcHom_kummerModel`, bound `1`), the projection of the retract (bound `1`) and the
contraction (`λ = μ¹⁰`), it suffices that each stage comparison `ιₛ` is invertible on cohomology
in degrees `0`–`3` up to the reduction of an integral `μₛ` with `μₛ¹⁰ ∣ 2^B`.

* **`nonempty_stageInverseInput`** (PROVED).

Kinds: PROVED. The choice of `g, h, k` uses a disclosed local `Classical` (for a `dite` on the
cohomology bound, a proposition about the repo's complexes, not an equality of `2`-adic numbers).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open Matrix NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock Rz stageD0)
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
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S (curveOver ℓ K) hFull)
  (I : StageMapsInput Q K S hFull)

/-- The bound on the genuine composite from a bound on `ιₛ`. PROVED. -/
theorem gLamQI_compG_kummer (s : ℕ) (hs : s ∈ G) {μ : Rz s}
    (hι : GLamQI (I.ι s hs) μ {0, 1, 2, 3}) :
    GLamQI (compG I (kummerModel hP) (kummerModelHom hP) s hs) μ {0, 1, 2, 3} := by
  have h := gLamQI_compG I (kummerModel hP) (kummerModelHom hP) s hs
    (gLamQI_bcHom_kummerModel hP s {0, 1, 2, 3}) hι
  rwa [one_mul, one_mul, mul_one] at h

open Classical in
/-- **The stage inverse input from bounds on the stage comparisons** (tex 5315–5353): if at
`U`-many retained stages `ιₛ` is invertible on cohomology in degrees `0`–`3` up to the
reduction of an integral `μₛ`, and `μₛ¹⁰ ∣ 2^B` there, then `StageInverseInput` is inhabited,
with `λₛ = μₛ¹⁰`. PROVED. -/
theorem nonempty_stageInverseInput (μ : ∀ s, s ∈ G → ℤ_[2]) (B : ℕ)
    (hμ : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G, μ s hs ^ 10 ∣ 2 ^ B)
    (hι : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
      GLamQI (I.ι s hs) (algebraMap ℤ_[2] (Rz s) (μ s hs)) {0, 1, 2, 3}) :
    Nonempty (StageInverseInput hP I) := by
  have key : ∀ s (hs : s ∈ G), ∃ (g0 : Matrix (A0 hP) (Fin Q.pre.m0) ℤ_[2])
      (g1 : Matrix (A1 hP) (cD1 Q.pre.m0 Q.pre.m1 0) ℤ_[2])
      (g2 : Matrix (A2 hP) (cD2 Q.pre.m1 Q.pre.m2 0) ℤ_[2])
      (g3 : Matrix (A3 hP) (Fin Q.pre.m2) ℤ_[2])
      (h1 : Matrix (A0 hP) (A1 hP) ℤ_[2]) (h2 : Matrix (A1 hP) (A2 hP) ℤ_[2])
      (h3 : Matrix (A2 hP) (A3 hP) ℤ_[2])
      (k1 : Matrix (Fin Q.pre.m0) (cD1 Q.pre.m0 Q.pre.m1 0) ℤ_[2])
      (k2 : Matrix (cD1 Q.pre.m0 Q.pre.m1 0) (cD2 Q.pre.m1 Q.pre.m2 0) ℤ_[2])
      (k3 : Matrix (cD2 Q.pre.m1 Q.pre.m2 0) (Fin Q.pre.m2) ℤ_[2]),
      GLamQI (I.ι s hs) (algebraMap ℤ_[2] (Rz s) (μ s hs)) {0, 1, 2, 3} →
        (cmpWith hP I s hs g0 g1 g2 g3 h1 h2 h3 k1 k2 k3 (μ s hs ^ 10)).Holds
          (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2 (stageD0 Q.pre.mats s)
          ((Q.pre.mats s).d1.map PowerSeries.constantCoeff)
          ((Q.pre.mats s).d2.map PowerSeries.constantCoeff) (twoAdicStage s) := by
    intro s hs
    by_cases h : GLamQI (I.ι s hs) (algebraMap ℤ_[2] (Rz s) (μ s hs)) {0, 1, 2, 3}
    · obtain ⟨g0, g1, g2, g3, h1, h2, h3, k1, k2, k3, hH⟩ :=
        exists_holds_of_gLamQI I s hs hP (μ s hs) (gLamQI_compG_kummer hP I s hs h)
      exact ⟨g0, g1, g2, g3, h1, h2, h3, k1, k2, k3, fun _ => hH⟩
    · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun h' => absurd h' h⟩
  choose g0 g1 g2 g3 h1 h2 h3 k1 k2 k3 hk using key
  exact ⟨⟨g0, g1, g2, g3, h1, h2, h3, k1, k2, k3, fun s hs => μ s hs ^ 10, B, hμ,
    hι.mono fun s hs' hs => hk s hs (hs' hs)⟩⟩

end ZInQ.Contrib.OneProof.Ms3StageInverse
