import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv
import ZInQKernel.Contrib.OneProof.Ms2Retained.FamFree
import ZInQKernel.Contrib.OneProof.Ms3Eq35.Support
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Models

/-!
# (c+hG) The relaxed universal family complexes have free terms

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451, 4409–4414: "a
continuous finite-coefficient cochain module is a filtered union of modules of functions on finite
clopen partitions, hence is flat"), for the relaxed universal family complexes `famCxR` of
RelaxedUniv v3 (tex 3433–3436, 3770, 4401). This is main's `Ms2Retained.FamFree` pattern at the
relaxed presentation:

* `mcoefBasisR`, `scalarBasisAR` (definitions): the rank-two scalar bases, as main's
  `StagedPresentation.mcoefBasis` / `scalarBasisA`;
* `famMGR_free` (PROVED): the family module is free over `R[G]`;
* `condsR_free` (PROVED): the scalar old conditions at a positive stage have free terms (main's
  `free_condK_X`);
* `famCondsGR_free`, **`famCxR_free`**, **`famCxR_flat`** (PROVED): the family old conditions and
  the relaxed universal complexes have free (flat) terms at every positive stage;
* `S₀_finite` (PROVED): the support is finite.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv.RelaxedUnivPres

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap stageCondsK stageIsoA)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing FamRingA FamMinS famMcoef_free bcCx)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (free_natX free_contCochains free_selmerCochains)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] RelaxedUnivPres.instFintype RelaxedUnivPres.instDecEq
attribute [local instance] fullInst isOpenKer_alphaR isOpenKer_alphaShapR mcoefModuleR
  mcoefSMulCommR mcoefContinuousConstSMulR isOpenKer_famCharR

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (U : RelaxedUnivPres C D F Ψ)

/-- **The rank-two scalar basis of the relaxed presentation** (main's `mcoefBasis`).
Kind: definition. -/
def mcoefBasisR (s s' : ℕ) : Module.Basis (Fin 2) (StageRing s')
    (Mcoef C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (U.alphaR s s')) :=
  Module.Basis.ofEquivFun
    ((stageCoefEquiv s' (TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s' : ℕ) : ℤ))
      (U.alphaR s s')).trans (stageBasis tateBasis s'))

/-- **The `A_s`-basis of the scalar module** (main's `scalarBasisA`). Kind: definition. -/
def scalarBasisAR (s : ℕ) : Module.Basis (Fin 2) (Acoef s)
    (Acoef s ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :=
  (U.mcoefBasisR s s).mapCoeffs (Limits.stageEquiv s) (fun _ _ => rfl)

/-- **The family module is free over `R[G]`.** Kind: PROVED. -/
theorem famMGR_free (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) :
    Module.Free (FamRing s F.b) (U.famMGR s αG) :=
  famMcoef_free αG (U.scalarBasisAR s)

theorem famMGR_flat (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) :
    Module.Flat (FamRing s F.b) (U.famMGR s αG) :=
  have := U.famMGR_free s αG
  inferInstance

/-- **The local continuous cochains of the family module are free.** Kind: PROVED. -/
theorem free_famLocR (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) [IsOpenKer αG]
    [IsLocalRing (FamRing s F.b)]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b))) (w : Places C.K (U.S₀ s))
    (n : ℤ) : Module.Free (FamRing s F.b)
      ((locAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) w).X n) := by
  have : Module.Flat (FamRing s F.b) (ResMod (locMap C.K (U.S₀ s) w.1) (U.famMGR s αG)) :=
    U.famMGR_flat s αG
  exact free_natX _ (fun k => free_contCochains (R := FamRing s F.b) (G := Gloc C.K w.1)
    (M := ResMod (locMap C.K (U.S₀ s) w.1) (U.famMGR s αG)) hnil k) n

/-- **The scalar old conditions have free terms at a positive stage** (main's `free_condK_X`).
Kind: PROVED. -/
theorem condsR_free (s : ℕ) [NeZero s] (v : Places C.K (U.S₀ s)) (n : ℤ) :
    Module.Free (StageRing s) (((U.condsR s s).U v).X n) := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  let _ := acoefTop (j + 1)
  have := acoefTop_discrete (j + 1)
  let _ := stageIsoA (j + 1)
  have : Module.Flat (StageRing (j + 1))
      (Mcoef C.K (U.S₀ (j + 1)) ((Ecurve ℓ).baseChange C.K) (j + 1) (U.alphaR (j + 1) (j + 1))) :=
    have := Module.Free.of_basis (U.mcoefBasisR (j + 1) (j + 1))
    inferInstance
  exact ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree.free_condK_X (U.hS (j + 1))
    ((Ecurve ℓ).baseChange C.K) (j + 1) (1 : KS C.K (U.S₀ (j + 1))) (one_sq_KS _) one_ne_zero
    (HasFullTwoTorsion.full (j + 1)) (U.ξ (j + 1)) (U.ψf (j + 1) (j + 1)) U.Pk
    (U.hΨ (j + 1) (j + 1)) (StageRing (j + 1)) (stageRing_isNilpotent_maximalIdeal (j + 1)) v n

/-- **The family old conditions have free terms** over `R[G]` at every positive stage.
Kind: PROVED. -/
theorem famCondsGR_free (s : ℕ) [NeZero s] (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [IsOpenKer αG] [IsLocalRing (FamRing s F.b)]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b))) (hloc : U.Loc2NHypR s αG)
    (v : Places C.K (U.S₀ s)) (n : ℤ) :
    Module.Free (FamRing s F.b) (((U.condsGR s αG hloc).U v).X n) := by
  change Module.Free (FamRing s F.b) ((U.condAtR s αG hloc v).U.X n)
  by_cases hv : v.1 ∈ U.Pk
  · have h : U.condAtR s αG hloc v = U.bcCondR s αG hloc v hv := dite_eq_left hv
    rw [h]
    have := U.condsR_free s v n
    change Module.Free (FamRing s F.b)
      (FamRing s F.b ⊗[StageRing s] (((U.condsR s s).U v).X n))
    exact Module.Free.of_basis (Algebra.TensorProduct.basis (FamRing s F.b)
      (Module.Free.chooseBasis (StageRing s) (((U.condsR s s).U v).X n)))
  · rw [U.condAtR_eq_fullAt s αG hloc v hv]
    exact U.free_famLocR s αG hnil v n

/-- **The relaxed universal family complexes have free terms** at every positive stage, for a
finite support. Kind: PROVED. -/
theorem famCxR_free (s : ℕ) [NeZero s] [Fintype (Places C.K (U.S₀ s))]
    [IsLocalRing (FamRing s F.b)] (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b)))
    (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hloc : U.Loc2NHypR s (U.famCharR s sq hsq hsq0)) (n : ℤ) :
    Module.Free (FamRing s F.b) ((U.famCxR s sq hsq hsq0 hloc).X n) := by
  have := U.famMGR_flat s (U.famCharR s sq hsq hsq0)
  refine free_selmerCochains hnil _ _ _ _ _ (fun v m => ?_) n
  rcases v with v | j
  · exact U.famCondsGR_free s _ hnil hloc v m
  · exact j.1.elim

omit [(Ecurve ℓ).IsElliptic] in
/-- **The support is finite.** Kind: PROVED. -/
theorem S₀_finite (s : ℕ) : (U.S₀ s).Finite := by
  have : NumberField C.K := C.numberField
  rw [U.hS₀ s]
  refine ((ZInQ.Contrib.OneProof.Ms7Mx.E9.nc_twoN_finite Ψ).union ?_).union (Ψ.Sr_finite s)
  exact F.Q.finite_toSet.biUnion fun q hq =>
    ZInQ.Contrib.OneProof.Ms3Eq35.placesOf_finite C.K (by exact_mod_cast (U.hprime q hq).1.ne_zero)

/-- **The relaxed universal family complexes have flat terms** at every positive stage.
Kind: PROVED. -/
theorem famCxR_flat (s : ℕ) [NeZero s] [IsLocalRing (FamRing s F.b)]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b)))
    (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hloc : U.Loc2NHypR s (U.famCharR s sq hsq hsq0)) (n : ℤ) :
    Module.Flat (FamRing s F.b) ((U.famCxR s sq hsq hsq0 hloc).X n) := by
  let _ : Fintype (Places C.K (U.S₀ s)) := (U.S₀_finite s).fintype
  have := U.famCxR_free s hnil sq hsq hsq0 hloc n
  infer_instance

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv.RelaxedUnivPres
