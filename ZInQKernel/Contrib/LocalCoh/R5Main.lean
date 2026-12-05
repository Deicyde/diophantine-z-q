import ZInQKernel.Contrib.LocalCoh.R5Kum
import ZInQKernel.Contrib.LocalCoh.R5Gen

/-!
# R5 at `M_i`: `H¹(K_v, M_i) ⧸ Kummer ≃ₗ[A_i] ker(σ − q)` (lane C)

* **`h1ChainG_actualKummerMap`** (PROVED): the degree-one dictionary chain carries the genuine
  local Kummer class `ι_{v,*}[κ_P]` to `1 ⊗ κ_P`, from the dictionary `D` and lane c-B's Kummer
  dictionary `hκ` (its `twistDictHyp_of_locallyQuad_kummerIota` form).
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open CategoryTheory NumberField IsDedekindDomain TensorProduct TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)

section CompGen

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] (B : WeierstrassCurve F) [B.IsElliptic]
  (m : ℕ) [NeZero m]

/-- The transported Kummer cocycle, read through `compSepTors`. PROVED. -/
theorem compSepTors_symm_cfun_kummerCocycle (P : B.toAffine.Point) (τ : AbsoluteGaloisGroup F) :
    (compSepTors F B m).symm (cfun (kummerCocycle F B m P) (fun _ => (compGal F).symm τ)) =
      WeierstrassCurve.kummerCocycle (nsmul_compDivPt F B m P) τ := by
  rw [AddEquiv.symm_apply_eq]
  have hk := compSepTors_kummerCocycle F B m P ((compGal F).symm τ)
  rw [ContinuousMulEquiv.apply_symm_apply] at hk
  rw [hk]
  rfl

end CompGen

section R5Main

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α]
  (v : Places K S) (s : KS K S) {h : K} (hs : s ^ 2 = algebraMap K (KS K S) h) (hs0 : s ≠ 0)
  (hFull : FullTorsion K S W (2 ^ i)) (hα : IsLocallyQuadAt i α (quadChar s hs hs0) v.1)

omit [W.IsElliptic] [IsOpenKer α] in
/-- The dictionary on the local coefficient module. -/
def dictLoc (D : TwistDictHyp W i α v h) :
    LocMod W i α v ≃ₗ[Acoef i] Acoef i ⊗[ℤ] (localTwist W h v.1).TorsionCoeff (2 ^ i) :=
  D.e

omit [W.IsElliptic] [IsOpenKer α] in
theorem dict_he (D : TwistDictHyp W i α v h) (σ : Gloc K v.1) (m : LocMod W i α v) :
    dictLoc W i α v D (σ • m) =
      ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct (Acoef i)
        ((localTwist W h v.1).TorsionCoeff (2 ^ i))
        (absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion K) σ) (dictLoc W i α v D m) := by
  rw [ResMod.smul_def]; exact D.he σ m

omit [IsOpenKer α] in
open scoped Classical in
/-- The dictionary on the genuine coefficient map, from lane c-B's `hκ`. PROVED. -/
theorem dictLoc_kummerIota (D : TwistDictHyp W i α v h)
    (hκ : ∀ t, D.e (kummerIotaBase W i s hs hs0 α hFull v.1 t) =
      (1 : Acoef i) ⊗ₜ (compSepTors (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i)).symm t)
    (t : TorsAlg (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i)) :
    dictLoc W i α v D (kummerIota W i s hs hs0 α hFull v.1 t) =
      (1 : Acoef i) ⊗ₜ (compSepTors (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i)).symm t := by
  rw [kummerIota_apply]
  exact hκ t

open scoped Classical in
/-- The values of the cycle representing the genuine Kummer class. PROVED. -/
theorem natC1_eq_kummer [(localTwist W h v.1).IsElliptic] [NeZero (2 ^ i)]
    (P : (localTwist W h v.1).toAffine.Point)
    (c : (natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.cycles 1)
    (hc1 : ((natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.iCycles 1).hom c =
      kummerCocycleIn (kummerIota W i s hs hs0 α hFull v.1) (1 : Acoef i) P)
    (g : Gloc K v.1) :
    ((⟨_, mem_Z1_of_cycles (natC1 W i α v c)⟩ : Z1 (Gloc K v.1) (LocMod W i α v)) :
        Gloc K v.1 → LocMod W i α v) g =
      kummerIota W i s hs hs0 α hFull v.1
        (cfun (kummerCocycle (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i) P)
          (fun _ => g)) := by
  refine (natC1_apply W i α v c g).trans ?_
  rw [hc1]
  exact (kummerCocycleIn_apply_eq (F := v.1.adicCompletion K)
    (kummerIota W i s hs hs0 α hFull v.1) (1 : Acoef i) P (fun _ => g)).trans (one_smul _ _)

open scoped Classical in
/-- The pointwise dictionary identity on the Kummer cocycles. PROVED. -/
theorem dict_kummer_pointwise [(localTwist W h v.1).IsElliptic] [NeZero (2 ^ i)]
    (D : TwistDictHyp W i α v h)
    (hκ : ∀ t, D.e (kummerIotaBase W i s hs hs0 α hFull v.1 t) =
      (1 : Acoef i) ⊗ₜ (compSepTors (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i)).symm t)
    (P : (localTwist W h v.1).toAffine.Point)
    (c : (natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.cycles 1)
    (hc1 : ((natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.iCycles 1).hom c =
      kummerCocycleIn (kummerIota W i s hs hs0 α hFull v.1) (1 : Acoef i) P)
    (τ : AbsoluteGaloisGroup (v.1.adicCompletion K)) :
    dictLoc W i α v D (((⟨_, mem_Z1_of_cycles (natC1 W i α v c)⟩ :
        Z1 (Gloc K v.1) (LocMod W i α v)) : Gloc K v.1 → LocMod W i α v)
          ((absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion K)).symm τ)) =
      (1 : Acoef i) ⊗ₜ WeierstrassCurve.kummerCocycle
        (nsmul_compDivPt (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i) P) τ :=
  (congrArg (dictLoc W i α v D) (natC1_eq_kummer W i α v s hs hs0 hFull P c hc1 _)).trans
    ((dictLoc_kummerIota W i α v s hs hs0 hFull D hκ _).trans
      (congrArg (TensorProduct.tmul ℤ (1 : Acoef i))
        (compSepTors_symm_cfun_kummerCocycle (localTwist W h v.1) (2 ^ i) P τ)))

open scoped Classical in
/-- **The dictionary chain on the genuine Kummer classes**: `ι_{v,*}[κ_P] ↦ 1 ⊗ κ_P`. PROVED. -/
theorem h1ChainG_actualKummerMap (D : TwistDictHyp W i α v h)
    (hκ : ∀ t, D.e (kummerIotaBase W i s hs hs0 α hFull v.1 t) =
      (1 : Acoef i) ⊗ₜ (compSepTors (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i)).symm t)
    [(localTwist W h v.1).IsElliptic] (P : (localTwist W h v.1).toAffine.Point) :
    h1ChainG (F := v.1.adicCompletion K) i (nsmul_torsionBy_eq_zero (2 ^ i))
        (dictLoc W i α v D) (dict_he W i α v D)
        (locH1AddEquiv W i α v (actualKummerMap W i s hs hs0 α hFull v hα P)) =
      (1 : Acoef i) ⊗ₜ (localTwist W h v.1).kummerMap (2 ^ i)
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))) P := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  have := hasOpenStabilizers_of_discrete (G := AbsoluteGaloisGroup (v.1.adicCompletion K))
    ((localTwist W h v.1).TorsionCoeff (2 ^ i))
  obtain ⟨c, hc1, hc2⟩ := exists_cycle_kummerMapIn (Acoef i) (kummerIota W i s hs hs0 α hFull v.1)
    (kummerIota_smul W i s hs hs0 α hFull v.1 hα) P
  have hA : actualKummerMap W i s hs hs0 α hFull v hα P =
      kummerMapIn (Acoef i) (kummerIota W i s hs hs0 α hFull v.1)
        (kummerIota_smul W i s hs hs0 α hFull v.1 hα) P := rfl
  have key1 : locH1AddEquiv W i α v (actualKummerMap W i s hs hs0 α hFull v hα P) =
      H1pi (Gloc K v.1) (LocMod W i α v) ⟨_, mem_Z1_of_cycles (natC1 W i α v c)⟩ := by
    rw [hA, hc2]
    exact locH1AddEquiv_homologyπ W i α v c
  rw [key1]
  rw [compKummerMap_eq (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i) _ P]
  refine h1ChainG_H1pi_eq_tmul (F := v.1.adicCompletion K) i (nsmul_torsionBy_eq_zero (2 ^ i))
    (dictLoc W i α v D) (dict_he W i α v D) ⟨_, mem_Z1_of_cycles (natC1 W i α v c)⟩
    ⟨_, WeierstrassCurve.kummerCocycle_mem_Z1
      (nsmul_compDivPt (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i) P)⟩ ?_
  intro τ
  exact dict_kummer_pointwise W i α v s hs hs0 hFull D hκ P c hc1 τ

end R5Main

end ZInQ.Contrib.LocalCoh
