import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPCoef
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.OldCondPk

/-!
# Rank 10, no-chain `b′`: Kummer conditions modulo `2^s` above `2N`

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986, 3937–3938, 3954–3962) and Lemma
`ex:arith-local-kummer` (tex 3413–3438), at a no-chain presentation `N` of the address `0`.

* `twistSign0`, `isLocallyQuadAt0`, `stageTors0_symm`, `iota0`, `iota0_smul`: the local twist has
  trivial quadratic character, the stage character is `χ_h` on the decomposition groups above
  `2N`, and the finite Kummer map `ι_v` is equivariant there;
* **`stageCoef0_kummer_mem`**: the coefficient map carries the `2`-adic Kummer cocycles into
  `kummerZ' ⊔ B¹`;
* **`stageCoef0_kummer_eq`**, **`exists_point_of_twist0`**: every finite Kummer cocycle of the twist
  is the reduction of a `2`-adic one, up to a coboundary.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP

open NumberField IsDedekindDomain WeierstrassCurve
open scoped TensorProduct
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerCocycle tateKummerFunOf IsDivTower
  divTower isDivTower_divTower)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (kpk_tauS_symm kpk_exists_twist_basePt kpk_nsmul_twist_symm
  kpkDiff kpk_kummerFunOf_eq kpk_twistTors_kummerFunOf kpk_twistPt_smul coefCochain)

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 Ψ) (s : ℕ)

/-- **The quadratic character of the local twist is trivial** (`h_0 = 1`). PROVED. -/
theorem twistSign0 (v : HeightOneSpectrum (𝓞 C.K)) (σ : Gloc C.K v) :
    twistSign (localSqrt (N.sh s) v) σ = 1 := by
  rw [twistSign_localSqrt (N.sh s) (N.hs s) (N.hs0 s) v σ,
    quadChar_eq_one_of_one (N.sh s) (N.hs s) (N.hs0 s) (h0_cast (F := F))]

/-- **Above `2N` the character of `M_s` is `χ_h` on the decomposition group.** PROVED. -/
theorem isLocallyQuadAt0 {v : HeightOneSpectrum (𝓞 C.K)} (hv : v ∈ placesTwoN C.K ℓ) :
    IsLocallyQuadAt (S := N.S₀ s) s (N.alphaF s s) (quadChar (N.sh s) (N.hs s) (N.hs0 s)) v := by
  intro σ
  change charMul ((intUnitsTo (Acoef s)).comp (quadChar (N.sh s) (N.hs s) (N.hs0 s)))
    ((N.ψf s s).comp (N.ξ s)) (locMap C.K (N.S₀ s) v σ) = _
  rw [charMul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, N.hΨ s s v hv σ, mul_one]

variable [(Ecurve ℓ).IsElliptic] {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

/-- **`stageTors0 ∘ j_S⁻¹ = j_{S₀(s)}⁻¹`** on `E(K̄_v)[2^s]`. PROVED. -/
theorem stageTors0_symm (v : HeightOneSpectrum (𝓞 C.K))
    (t : TorsAlg (v.adicCompletion C.K)
      (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)) (2 ^ s)) :
    stageTors0 N hFull s ((compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) v).symm t) =
      (compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ s) ((N.full s).full s) v).symm t :=
  kpk_tauS_symm ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) ((N.full s).full s) v t

variable {v : HeightOneSpectrum (𝓞 C.K)} (hv0 : v ∈ N.S₀ s)

/-- **The finite-level Kummer map of the stage at `v`**: `B(K̄_v)[2^s] → M_s`. Definition. -/
abbrev iota0 :=
  kummerIotaS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s (N.sh s) (N.hs s)
    (N.hs0 s) (N.alphaF s s) ((N.full s).full s) ⟨v, hv0⟩

/-- The finite-level Kummer map is `G_v`-equivariant above `2N`. PROVED. -/
theorem iota0_smul (hv : v ∈ placesTwoN C.K ℓ) :
    ∀ (σ : Gloc C.K v) t, iota0 N s hv0 (σ • t) = σ • iota0 N s hv0 t :=
  kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s (N.sh s) (N.hs s)
    (N.hs0 s) (N.alphaF s s) ((N.full s).full s) ⟨v, hv0⟩ (isLocallyQuadAt0 N s hv)

variable [DecidableEq (v.adicCompletion C.K)]
  [(localTwist ((Ecurve ℓ).baseChange C.K) ((F.h 0 : ℤ) : C.K) v).IsElliptic]

/-- **Kummer conditions modulo `2^s` above `2N`**: the coefficient map carries the `2`-adic
Kummer cocycle `κ_Q` into `kummerZ' ⊔ B¹` of `M_s` at `v`. PROVED. -/
theorem stageCoef0_kummer_mem (hv : v ∈ placesTwoN C.K ℓ)
    (Q : (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)).toAffine.Point) :
    coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
        (stageCoefLoc0 N hFull s v) (continuous_stageCoefLoc0 N hFull s v) 1
        (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) ∈
      kummerZ' (StageRing s) (iota0 N s hv0) ⊔
        contB1 (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (N.S₀ s) v) (famM0 N s s)) := by
  have hsign := twistSign0 N s v
  have hex := kpk_exists_twist_basePt _ _ (localSqrt_ne_zero (N.sh s) (N.hs0 s) v)
    (localSqrt_sq (N.sh s) (N.hs s) v) hsign Q
  have hR := (isDivTower_divTower _ _ Q).two_pow_smul s
  have hR' := kpk_nsmul_twist_symm _ _ _ _ hR hex.choose_spec
  have hι := iota0_smul N s hv0 hv
  refine Submodule.mem_sup.2 ⟨_, kummerCocycleIn_mem (iota0 N s hv0) 1 hex.choose, _,
    (mem_contB1_iff _).2 ⟨constCochain (iota0 N s hv0 (kpkDiff hR')), rfl⟩, ?_⟩
  apply Subtype.ext
  funext g
  refine Eq.trans (b := iota0 N s hv0 (kummerFunOf _ _ (2 ^ s) hR' (g 0))) ?_ ?_
  · refine Eq.trans (b := cfun (kummerCocycleIn (iota0 N s hv0) 1 hex.choose) g +
      cfun (contD (StageRing s) (Gloc C.K v) _ 0 (constCochain (iota0 N s hv0 (kpkDiff hR')))) g)
      rfl ?_
    rw [cfun_contD_constCochain, cfun_kummerCocycleIn, one_smul, ← hι, ← map_sub (iota0 N s hv0),
      ← map_add (iota0 N s hv0), ← kpk_kummerFunOf_eq]
  · change iota0 N s hv0 (kummerFunOf _ _ (2 ^ s) hR' (g 0)) = famMk0 N s ((1 : Acoef s) ⊗ₜ[ℤ]
      stageTors0 N hFull s ((compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) v).symm
        (kummerFunOf _ _ (2 ^ s) hR (g 0))))
    rw [stageTors0_symm, ← kpk_twistTors_kummerFunOf _ _ _ _ hsign hR hex.choose_spec]
    rfl

/-- **The reduction of a `2`-adic Kummer cocycle is the finite-level Kummer cocycle of the
corresponding point of the local twist, plus a coboundary.** PROVED. -/
theorem stageCoef0_kummer_eq (hv : v ∈ placesTwoN C.K ℓ)
    (Q : (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)).toAffine.Point)
    (Q' : (localTwist ((Ecurve ℓ).baseChange C.K) ((F.h 0 : ℤ) : C.K) v).toAffine.Point)
    (hQ' : basePt _ _ Q' = (twistPt _ _ two_ne_zero (localSqrt_ne_zero (N.sh s) (N.hs0 s) v)
      (localSqrt_sq (N.sh s) (N.hs s) v)).symm (basePt _ _ Q)) :
    kummerCocycleIn (iota0 N s hv0) (1 : StageRing s) Q' +
        contD (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (N.S₀ s) v) (famM0 N s s)) 0
          (constCochain (iota0 N s hv0 (kpkDiff (kpk_nsmul_twist_symm _ _ _ _
            ((isDivTower_divTower _ _ Q).two_pow_smul s) hQ')))) =
      coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
        (stageCoefLoc0 N hFull s v) (continuous_stageCoefLoc0 N hFull s v) 1
        (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) := by
  have hsign := twistSign0 N s v
  have hR := (isDivTower_divTower _ _ Q).two_pow_smul s
  have hR' := kpk_nsmul_twist_symm _ _ _ _ hR hQ'
  have hι := iota0_smul N s hv0 hv
  apply Subtype.ext
  funext g
  refine Eq.trans (b := iota0 N s hv0 (kummerFunOf _ _ (2 ^ s) hR' (g 0))) ?_ ?_
  · refine Eq.trans (b := cfun (kummerCocycleIn (iota0 N s hv0) (1 : StageRing s) Q') g +
      cfun (contD (StageRing s) (Gloc C.K v) _ 0 (constCochain (iota0 N s hv0
        (kpkDiff hR')))) g) rfl ?_
    rw [cfun_contD_constCochain, cfun_kummerCocycleIn, one_smul, ← hι, ← map_sub (iota0 N s hv0),
      ← map_add (iota0 N s hv0), ← kpk_kummerFunOf_eq]
  · change iota0 N s hv0 (kummerFunOf _ _ (2 ^ s) hR' (g 0)) =
      famMk0 N s ((1 : Acoef s) ⊗ₜ[ℤ] stageTors0 N hFull s
        ((compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) v).symm
          (kummerFunOf _ _ (2 ^ s) hR (g 0))))
    rw [stageTors0_symm, ← kpk_twistTors_kummerFunOf _ _ _ _ hsign hR hQ']
    rfl

omit [(Ecurve ℓ).IsElliptic]
  [(localTwist ((Ecurve ℓ).baseChange C.K) ((F.h 0 : ℤ) : C.K) v).IsElliptic] in
/-- **Every point of the local twist comes from a point of `E(K_v)`.** PROVED. -/
theorem exists_point_of_twist0
    (Q' : (localTwist ((Ecurve ℓ).baseChange C.K) ((F.h 0 : ℤ) : C.K) v).toAffine.Point) :
    ∃ Q : (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)).toAffine.Point,
      basePt _ _ Q' = (twistPt _ _ two_ne_zero (localSqrt_ne_zero (N.sh s) (N.hs0 s) v)
        (localSqrt_sq (N.sh s) (N.hs s) v)).symm (basePt _ _ Q) := by
  have hsign := twistSign0 N s v
  obtain ⟨Q, hQ⟩ := exists_basePt_of_fixed (fun σ => by
    rw [← kpk_twistPt_smul _ _ _ _ hsign, smul_basePt] :
    ∀ σ, σ • (twistPt _ _ two_ne_zero (localSqrt_ne_zero (N.sh s) (N.hs0 s) v)
        (localSqrt_sq (N.sh s) (N.hs s) v)) (basePt _ _ Q') =
      (twistPt _ _ two_ne_zero (localSqrt_ne_zero (N.sh s) (N.hs0 s) v)
        (localSqrt_sq (N.sh s) (N.hs s) v)) (basePt _ _ Q'))
  exact ⟨Q, by rw [hQ, AddEquiv.symm_apply_apply]⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP
