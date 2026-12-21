import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.LiftQ

/-!
# The chain-map identities of the genuine composite

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5336–5342: "Pass to their limit at every
coefficient precision using the same retained finite diagram").

The genuine composite `p ∘ ιₛ ∘ (j ⊗ 1)` of a retained stage is a composite of chain maps, so its
matrices `fₙ` over `ℤ₂/2^s` intertwine the reduced differentials of the block model with those of
the stage block in fibre zero.

* `compAt_comm0`, `compAt_comm1`, `compAt_comm2` (PROVED): the composite commutes with the
  differentials, on vectors;
* `compMat1_mul_d0`, `compMat2_mul_d1`, `compMat3_mul_d2` (PROVED): `f_{n+1} Āₙ = T̄ₙ fₙ` over
  `ℤ₂/2^s`, for any block model and any chain map `j`.

Kinds: PROVED.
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
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CmpMats stageFibreSelRetract MatIn)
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
  (I : StageMapsInput Q K S hFull)
  (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ K) hFull)))
  (s : ℕ) (hs : s ∈ G)

/-- The composite commutes with the differentials from degree `0`, on vectors. PROVED. -/
theorem compAt_comm0 (v : MA0 M → Rz s) :
    (compAt I M j s hs 1 : (MA1 M → Rz s) →ₗ[Rz s] (cD1 Q.pre.m0 Q.pre.m1 0 → Rz s))
        (M.d0.map (algebraMap ℤ_[2] (Rz s)) *ᵥ v) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d0 *ᵥ
        (compAt I M j s hs 0 : (MA0 M → Rz s) →ₗ[Rz s] (Fin Q.pre.m0 → Rz s)) v := by
  have h1 : (bcCx (Rz s) M.toGCx).d 0 1 rfl (blockEquiv (Rz s) M 0 v) =
      blockEquiv (Rz s) M 1 (M.d0.map (algebraMap ℤ_[2] (Rz s)) *ᵥ v) :=
    blockEquiv_comm (B := Rz s) M 0 1 rfl v
  have h2 := (bcHom (Rz s) j).comm 0 1 0 1 rfl rfl rfl rfl (blockEquiv (Rz s) M 0 v)
  have h3 := (I.ι s hs).comm 0 1 0 1 rfl rfl rfl rfl
    ((bcHom (Rz s) j).f 0 0 rfl (blockEquiv (Rz s) M 0 v))
  have h4 := (stageFibreSelRetract Q.pre hs).p.comm 0 1 0 1 rfl rfl rfl rfl
    ((I.ι s hs).f 0 0 rfl ((bcHom (Rz s) j).f 0 0 rfl (blockEquiv (Rz s) M 0 v)))
  exact (congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl
      ((I.ι s hs).f 1 1 rfl ((bcHom (Rz s) j).f 1 1 rfl z))) h1.symm).trans
    ((congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl
      ((I.ι s hs).f 1 1 rfl z)) h2).trans
    ((congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl z) h3).trans h4))

/-- The composite commutes with the differentials from degree `1`, on vectors. PROVED. -/
theorem compAt_comm1 (v : MA1 M → Rz s) :
    (compAt I M j s hs 2 : (MA2 M → Rz s) →ₗ[Rz s] (cD2 Q.pre.m1 Q.pre.m2 0 → Rz s))
        (M.d1.map (algebraMap ℤ_[2] (Rz s)) *ᵥ v) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d1 *ᵥ
        (compAt I M j s hs 1 : (MA1 M → Rz s) →ₗ[Rz s] (cD1 Q.pre.m0 Q.pre.m1 0 → Rz s)) v := by
  have h1 : (bcCx (Rz s) M.toGCx).d 1 2 rfl (blockEquiv (Rz s) M 1 v) =
      blockEquiv (Rz s) M 2 (M.d1.map (algebraMap ℤ_[2] (Rz s)) *ᵥ v) :=
    blockEquiv_comm (B := Rz s) M 1 2 rfl v
  have h2 := (bcHom (Rz s) j).comm 1 2 1 2 rfl rfl rfl rfl (blockEquiv (Rz s) M 1 v)
  have h3 := (I.ι s hs).comm 1 2 1 2 rfl rfl rfl rfl
    ((bcHom (Rz s) j).f 1 1 rfl (blockEquiv (Rz s) M 1 v))
  have h4 := (stageFibreSelRetract Q.pre hs).p.comm 1 2 1 2 rfl rfl rfl rfl
    ((I.ι s hs).f 1 1 rfl ((bcHom (Rz s) j).f 1 1 rfl (blockEquiv (Rz s) M 1 v)))
  exact (congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 2 2 rfl
      ((I.ι s hs).f 2 2 rfl ((bcHom (Rz s) j).f 2 2 rfl z))) h1.symm).trans
    ((congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 2 2 rfl
      ((I.ι s hs).f 2 2 rfl z)) h2).trans
    ((congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 2 2 rfl z) h3).trans h4))

/-- The composite commutes with the differentials from degree `2`, on vectors. PROVED. -/
theorem compAt_comm2 (v : MA2 M → Rz s) :
    (compAt I M j s hs 3 : (MA3 M → Rz s) →ₗ[Rz s] (Fin Q.pre.m2 → Rz s))
        (M.d2.map (algebraMap ℤ_[2] (Rz s)) *ᵥ v) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d2 *ᵥ
        (compAt I M j s hs 2 : (MA2 M → Rz s) →ₗ[Rz s] (cD2 Q.pre.m1 Q.pre.m2 0 → Rz s)) v := by
  have h1 : (bcCx (Rz s) M.toGCx).d 2 3 rfl (blockEquiv (Rz s) M 2 v) =
      blockEquiv (Rz s) M 3 (M.d2.map (algebraMap ℤ_[2] (Rz s)) *ᵥ v) :=
    blockEquiv_comm (B := Rz s) M 2 3 rfl v
  have h2 := (bcHom (Rz s) j).comm 2 3 2 3 rfl rfl rfl rfl (blockEquiv (Rz s) M 2 v)
  have h3 := (I.ι s hs).comm 2 3 2 3 rfl rfl rfl rfl
    ((bcHom (Rz s) j).f 2 2 rfl (blockEquiv (Rz s) M 2 v))
  have h4 := (stageFibreSelRetract Q.pre hs).p.comm 2 3 2 3 rfl rfl rfl rfl
    ((I.ι s hs).f 2 2 rfl ((bcHom (Rz s) j).f 2 2 rfl (blockEquiv (Rz s) M 2 v)))
  exact (congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 3 3 rfl
      ((I.ι s hs).f 3 3 rfl ((bcHom (Rz s) j).f 3 3 rfl z))) h1.symm).trans
    ((congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 3 3 rfl
      ((I.ι s hs).f 3 3 rfl z)) h2).trans
    ((congrArg (fun z => (stageFibreSelRetract Q.pre hs).p.f 3 3 rfl z) h3).trans h4))

/-- The matrix of the composite in degree `0` acts by the composite. PROVED. -/
theorem compMat0_mulVec (v : MA0 M → Rz s) :
    compMat0 I M j s hs *ᵥ v =
      (compAt I M j s hs 0 : (MA0 M → Rz s) →ₗ[Rz s] (Fin Q.pre.m0 → Rz s)) v :=
  LinearMap.toMatrix'_mulVec _ v

/-- The matrix of the composite in degree `1` acts by the composite. PROVED. -/
theorem compMat1_mulVec (v : MA1 M → Rz s) :
    compMat1 I M j s hs *ᵥ v =
      (compAt I M j s hs 1 : (MA1 M → Rz s) →ₗ[Rz s] (cD1 Q.pre.m0 Q.pre.m1 0 → Rz s)) v :=
  LinearMap.toMatrix'_mulVec _ v

/-- The matrix of the composite in degree `2` acts by the composite. PROVED. -/
theorem compMat2_mulVec (v : MA2 M → Rz s) :
    compMat2 I M j s hs *ᵥ v =
      (compAt I M j s hs 2 : (MA2 M → Rz s) →ₗ[Rz s] (cD2 Q.pre.m1 Q.pre.m2 0 → Rz s)) v :=
  LinearMap.toMatrix'_mulVec _ v

/-- The matrix of the composite in degree `3` acts by the composite. PROVED. -/
theorem compMat3_mulVec (v : MA3 M → Rz s) :
    compMat3 I M j s hs *ᵥ v =
      (compAt I M j s hs 3 : (MA3 M → Rz s) →ₗ[Rz s] (Fin Q.pre.m2 → Rz s)) v :=
  LinearMap.toMatrix'_mulVec _ v

/-- **The chain-map identity in degree `0`** over `ℤ₂/2^s`: `f₁ Ā₀ = T̄₀ f₀`. PROVED. -/
theorem compMat1_mul_d0 :
    compMat1 I M j s hs * M.d0.map (algebraMap ℤ_[2] (Rz s)) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d0 *
        compMat0 I M j s hs := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    compMat1_mulVec, compMat0_mulVec]
  exact compAt_comm0 I M j s hs v

/-- **The chain-map identity in degree `1`** over `ℤ₂/2^s`: `f₂ Ā₁ = T̄₁ f₁`. PROVED. -/
theorem compMat2_mul_d1 :
    compMat2 I M j s hs * M.d1.map (algebraMap ℤ_[2] (Rz s)) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d1 *
        compMat1 I M j s hs := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    compMat2_mulVec, compMat1_mulVec]
  exact compAt_comm1 I M j s hs v

/-- **The chain-map identity in degree `2`** over `ℤ₂/2^s`: `f₃ Ā₂ = T̄₂ f₂`. PROVED. -/
theorem compMat3_mul_d2 :
    compMat3 I M j s hs * M.d2.map (algebraMap ℤ_[2] (Rz s)) =
      (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d2 *
        compMat2 I M j s hs := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    compMat3_mulVec, compMat2_mulVec]
  exact compAt_comm2 I M j s hs v

end ZInQ.Contrib.OneProof.Ms3StageInverse
