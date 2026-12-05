import ZInQKernel.Contrib.OneProof.Ms3StageInverse.StageHolds
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.GLam

/-!
# From the cohomology of the genuine composite to the congruences of the comparison

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342).

The genuine composite `p ∘ ιₛ ∘ (j ⊗ 1)` is a composite of chain maps (`compG`). If it is
invertible up to `μ` on cohomology in degrees `0`–`3`, its matrices are (`lamQuasiIso_compMat`),
so a homotopy inverse up to `μ¹⁰` exists over `ℤ₂/2^s` (`Contraction.lean`), whose lifts satisfy
the fourteen congruences of the comparison modulo `2^s` (`holds_of_lamInverse`). The scalar
multiplies along the composite (`gLamQI_compG`): `1` for the block isomorphism and for the
projection of the retract, the bounds of `j ⊗ 1` and of `ιₛ` in between.

* `blockGHom`, `compG` (definitions), `compG_f` (PROVED, by definition);
* `gLamQI_compG` (PROVED);
* `lamQuasiIso_compMat` (PROVED);
* **`exists_holds_of_gLamQI`** (PROVED): the congruences of `cmpWith` at a stage, with
  `λ = μ¹⁰`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open Matrix NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv blockEquiv_comm Rz
  stageD0)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CmpMats stageFibreSelRetract)
open ZInQ.Contrib.OneProof.Ms3StageMaps
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open scoped PowerSeries.WithPiTopology

/-- **The block isomorphism `M ⊗ ℤ/2^s ≅ (block model over ℤ/2^s)`** as a chain map.
Definition. -/
def blockGHom (M : BlockComplex ℤ_[2]) (s : ℕ) :
    GHom (bcBlock (algebraMap ℤ_[2] (Rz s)) M).toGCx (bcCx (Rz s) M.toGCx) :=
  ofEquivFamily (blockEquiv (Rz s) M) (fun a b h y => blockEquiv_comm (B := Rz s) M a b h y)

section Eval

variable {R : Type} [CommRing R] (B : BlockComplex R)

/-- The differential of a block complex from degree `0`, evaluated. PROVED. -/
theorem toGCx_d01 (v : Fin B.m0 → R) : B.toGCx.d 0 1 rfl v = B.d0 *ᵥ v := rfl

/-- The differential of a block complex from degree `1`, evaluated. PROVED. -/
theorem toGCx_d12 (v : Fin B.m0 ⊕ Unit ⊕ Fin B.m1 → R) : B.toGCx.d 1 2 rfl v = B.d1 *ᵥ v := rfl

/-- The differential of a block complex from degree `2`, evaluated. PROVED. -/
theorem toGCx_d23 (v : Fin B.m1 ⊕ Unit ⊕ Fin B.m2 → R) : B.toGCx.d 2 3 rfl v = B.d2 *ᵥ v := rfl

/-- The differential of a block complex from degree `3` vanishes. PROVED. -/
theorem toGCx_d34 (v : Fin B.m2 → R) : B.toGCx.d 3 4 rfl v = 0 := rfl

/-- The differential of a block complex into degree `0` vanishes. PROVED. -/
theorem toGCx_dm10 (h : (-1 : ℤ) + 1 = 0) (v : B.toGCx.X (-1)) : B.toGCx.d (-1) 0 h v = 0 :=
  rfl

end Eval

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
  (I : StageMapsInput Q K S hFull)
  (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ K) hFull)))
  (s : ℕ) (hs : s ∈ G)

/-- **The stage block in fibre zero**: the four-term block complex of the package's stage
retract over `ℤ₂/2^s`. Definition. -/
abbrev stageShape : BlockComplex (Rz s) :=
  ZInQ.Manuscript.RC.Wiring.shapeBlock Q.pre.m0 Q.pre.m1 Q.pre.m2 0
    (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d0
    (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d1
    (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d2
    (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).h10
    (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).h21

/-- **The genuine composite as a chain map**: `p ∘ ιₛ ∘ (j ⊗ 1) ∘ (block isomorphism)`.
Definition. -/
def compG : GHom (bcBlock (algebraMap ℤ_[2] (Rz s)) M).toGCx (stageShape (Q := Q) s hs).toGCx :=
  gcomp (stageFibreSelRetract Q.pre hs).p (gcomp (I.ι s hs) (gcomp (bcHom (Rz s) j)
    (blockGHom M s)))

/-- The genuine composite as a chain map in every degree. PROVED. -/
theorem compG_f (n : ℤ) (v : (bcBlock (algebraMap ℤ_[2] (Rz s)) M).toGCx.X n) :
    (compG I M j s hs).f n n rfl v = compAt I M j s hs n v :=
  rfl

/-- **The bound multiplies along the composite**: `1` for the block isomorphism and the
projection of the retract, `ν` for `j ⊗ 1` and `μ` for `ιₛ`. PROVED. -/
theorem gLamQI_compG {μ ν : Rz s} {Dg : Set ℤ} (hj : GLamQI (bcHom (Rz s) j) ν Dg)
    (hι : GLamQI (I.ι s hs) μ Dg) : GLamQI (compG I M j s hs) (1 * ν * μ * 1) Dg :=
  (gLamQI_retract (stageFibreSelRetract Q.pre hs) Dg).comp
    (hι.comp (hj.comp (gLamQI_ofEquivFamily _ _ Dg)))

/-- **The matrices of the composite are invertible up to `μ` on cohomology** when the composite
is, in degrees `0`–`3`. PROVED. -/
theorem lamQuasiIso_compMat {μ : Rz s} (h : GLamQI (compG I M j s hs) μ {0, 1, 2, 3}) :
    LamQuasiIso (M.d0.map (algebraMap ℤ_[2] (Rz s))) (M.d1.map (algebraMap ℤ_[2] (Rz s)))
      (M.d2.map (algebraMap ℤ_[2] (Rz s)))
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d0
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d1
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d2
      (compMat0 I M j s hs) (compMat1 I M j s hs) (compMat2 I M j s hs) (compMat3 I M j s hs)
      μ where
  ker0 v hA hf := by
    obtain ⟨x', hx'⟩ := h.ker 0 (by simp) (-1) (by norm_num) v
      ((toGCx_d01 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) v).trans hA) 0
      ((compG_f I M j s hs 0 v).trans ((compMat0_mulVec I M j s hs v).symm.trans
        (hf.trans (toGCx_dm10 (stageShape (Q := Q) s hs) (by norm_num) 0).symm)))
    exact ((toGCx_dm10 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) (by norm_num) x').symm.trans
      hx').symm
  ker1 v hA y hf := by
    obtain ⟨x', hx'⟩ := h.ker 1 (by simp) 0 rfl v
      ((toGCx_d12 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) v).trans hA) y
      ((compG_f I M j s hs 1 v).trans ((compMat1_mulVec I M j s hs v).symm.trans
        (hf.trans (toGCx_d01 (stageShape (Q := Q) s hs) y).symm)))
    exact ⟨x', (toGCx_d01 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) x').symm.trans hx'⟩
  ker2 v hA y hf := by
    obtain ⟨x', hx'⟩ := h.ker 2 (by simp) 1 rfl v
      ((toGCx_d23 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) v).trans hA) y
      ((compG_f I M j s hs 2 v).trans ((compMat2_mulVec I M j s hs v).symm.trans
        (hf.trans (toGCx_d12 (stageShape (Q := Q) s hs) y).symm)))
    exact ⟨x', (toGCx_d12 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) x').symm.trans hx'⟩
  ker3 v y hf := by
    obtain ⟨x', hx'⟩ := h.ker 3 (by simp) 2 rfl v
      (toGCx_d34 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) v) y
      ((compG_f I M j s hs 3 v).trans ((compMat3_mulVec I M j s hs v).symm.trans
        (hf.trans (toGCx_d23 (stageShape (Q := Q) s hs) y).symm)))
    exact ⟨x', (toGCx_d23 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) x').symm.trans hx'⟩
  coker0 y hT := by
    obtain ⟨v, hv, y', hy'⟩ := h.coker 0 (by simp) (-1) (by norm_num) y
      ((toGCx_d01 (stageShape (Q := Q) s hs) y).trans hT)
    refine ⟨v, (toGCx_d01 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) v).symm.trans hv, ?_⟩
    exact hy'.trans ((congrArg₂ (· + ·) ((compG_f I M j s hs 0 v).trans
      (compMat0_mulVec I M j s hs v).symm)
      (toGCx_dm10 (stageShape (Q := Q) s hs) (by norm_num) y')).trans (add_zero _))
  coker1 y hT := by
    obtain ⟨v, hv, y', hy'⟩ := h.coker 1 (by simp) 0 rfl y
      ((toGCx_d12 (stageShape (Q := Q) s hs) y).trans hT)
    refine ⟨v, (toGCx_d12 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) v).symm.trans hv, y', ?_⟩
    exact hy'.trans (congrArg₂ (· + ·) ((compG_f I M j s hs 1 v).trans
      (compMat1_mulVec I M j s hs v).symm) (toGCx_d01 (stageShape (Q := Q) s hs) y'))
  coker2 y hT := by
    obtain ⟨v, hv, y', hy'⟩ := h.coker 2 (by simp) 1 rfl y
      ((toGCx_d23 (stageShape (Q := Q) s hs) y).trans hT)
    refine ⟨v, (toGCx_d23 (bcBlock (algebraMap ℤ_[2] (Rz s)) M) v).symm.trans hv, y', ?_⟩
    exact hy'.trans (congrArg₂ (· + ·) ((compG_f I M j s hs 2 v).trans
      (compMat2_mulVec I M j s hs v).symm) (toGCx_d12 (stageShape (Q := Q) s hs) y'))
  coker3 y := by
    obtain ⟨v, _, y', hy'⟩ := h.coker 3 (by simp) 2 rfl y
      (toGCx_d34 (stageShape (Q := Q) s hs) y)
    refine ⟨v, y', ?_⟩
    exact hy'.trans (congrArg₂ (· + ·) ((compG_f I M j s hs 3 v).trans
      (compMat3_mulVec I M j s hs v).symm) (toGCx_d23 (stageShape (Q := Q) s hs) y'))

variable (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S (curveOver ℓ K) hFull)

/-- **The congruences of the comparison at a stage from a bound on the cohomology of the
genuine composite**: if the composite (with `M = M_K` and `j` of S1) is invertible up to the
reduction of `μ` on cohomology in degrees `0`–`3`, then there are integral `g, h, k` with the
fourteen congruences of `cmpWith` modulo `2^s` for `λ = μ¹⁰`. PROVED. -/
theorem exists_holds_of_gLamQI (μ : ℤ_[2])
    (h : GLamQI (compG I (kummerModel hP) (kummerModelHom hP) s hs)
      (algebraMap ℤ_[2] (Rz s) μ) {0, 1, 2, 3}) :
    ∃ (g0 : Matrix (A0 hP) (Fin Q.pre.m0) ℤ_[2])
      (g1 : Matrix (A1 hP) (cD1 Q.pre.m0 Q.pre.m1 0) ℤ_[2])
      (g2 : Matrix (A2 hP) (cD2 Q.pre.m1 Q.pre.m2 0) ℤ_[2])
      (g3 : Matrix (A3 hP) (Fin Q.pre.m2) ℤ_[2])
      (h1 : Matrix (A0 hP) (A1 hP) ℤ_[2]) (h2 : Matrix (A1 hP) (A2 hP) ℤ_[2])
      (h3 : Matrix (A2 hP) (A3 hP) ℤ_[2])
      (k1 : Matrix (Fin Q.pre.m0) (cD1 Q.pre.m0 Q.pre.m1 0) ℤ_[2])
      (k2 : Matrix (cD1 Q.pre.m0 Q.pre.m1 0) (cD2 Q.pre.m1 Q.pre.m2 0) ℤ_[2])
      (k3 : Matrix (cD2 Q.pre.m1 Q.pre.m2 0) (Fin Q.pre.m2) ℤ_[2]),
      (cmpWith hP I s hs g0 g1 g2 g3 h1 h2 h3 k1 k2 k3 (μ ^ 10)).Holds (kummerModel hP).d0
        (kummerModel hP).d1 (kummerModel hP).d2 (stageD0 Q.pre.mats s)
        ((Q.pre.mats s).d1.map PowerSeries.constantCoeff)
        ((Q.pre.mats s).d2.map PowerSeries.constantCoeff) (twoAdicStage s) := by
  have hq := lamQuasiIso_compMat I (kummerModel hP) (kummerModelHom hP) s hs h
  obtain ⟨L⟩ := nonempty_lamInverse_of_lamQuasiIso
    (bcBlock (algebraMap ℤ_[2] (Rz s)) (kummerModel hP)).d1_d0
    (bcBlock (algebraMap ℤ_[2] (Rz s)) (kummerModel hP)).d2_d1
    (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).h10
    (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).h21
    (compMat1_mul_d0 I (kummerModel hP) (kummerModelHom hP) s hs)
    (compMat2_mul_d1 I (kummerModel hP) (kummerModelHom hP) s hs)
    (compMat3_mul_d2 I (kummerModel hP) (kummerModelHom hP) s hs) hq
  rw [← map_pow] at L
  exact ⟨_, _, _, _, _, _, _, _, _, _, holds_of_lamInverse hP I s hs (μ ^ 10) L⟩

end ZInQ.Contrib.OneProof.Ms3StageInverse
