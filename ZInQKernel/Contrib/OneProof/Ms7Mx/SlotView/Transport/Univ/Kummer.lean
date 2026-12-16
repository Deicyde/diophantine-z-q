import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.KumTwist

/-!
# clrIn-univ, Kummer places (assembly): the Kummer matches `kum`

Manuscript `diophantine_zq.tex`, tex 3413–3438, 3430–3433 (at `v ∣ 2N` the twist `h_x` is a
local square, so the base Kummer condition of `E^{(1)} = E` and that of `E^{(h_x)}` agree under
the twist identification). Discharges `KumMatches` (the hypothesis `kum` of `specFlatHom`) from
`hPkP : P.Pk = U.Pk` and `hfixP`: the decomposition groups above `2N` fix the local square root
`j_v(P.sh s)` of `h_x`.

* `TL` (coefficient map at a Kummer place), `TL_smul`, `TL_bijective`, `ψLv_trLoc`;
* `tensInfl_oneTmul_compTors` (the torsion transport carries `1 ⊗ j_{U}⁻¹` to `1 ⊗ j_{P}⁻¹`);
* **`kumOf`**: the Kummer matches (stage `0`: both conditions full; stage `n + 1`: `kumPair` with
  the descended twist comparison `twD`).

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ

open NumberField IsDedekindDomain TensorProduct CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Contrib.CloudB3E2.NormCochain (stageIsoA alphaStage isLocallyQuadAt_stage)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] RelaxedUnivPres.instFintype RelaxedUnivPres.instDecEq
  RelaxedUnivPres.fullInst RelaxedUnivPres.isOpenKer_alphaR RelaxedUnivPres.isOpenKer_alphaShapR
  RelaxedUnivPres.mcoefModuleR RelaxedUnivPres.mcoefSMulCommR
  RelaxedUnivPres.mcoefContinuousConstSMulR RelaxedUnivPres.isOpenKer_famCharR
attribute [local instance] isOpenKer_alphaAt mcoefModuleX mcoefSMulCommX mcoefContinuousConstSMulX

/-! ### The torsion transport of `1 ⊗ j⁻¹` -/

section Tors

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ)

/-- `j_{S}(torsInfl z) = j_{S₀}(z)` on the full torsion. Kind: PROVED. -/
theorem compTorsEquiv_symm_infl (hW₀ : FullTorsion K S₀ W (2 ^ i)) (hW : FullTorsion K S W (2 ^ i))
    (v : HeightOneSpectrum (𝓞 K))
    (y : TorsAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) (2 ^ i)) :
    (torsInflEquiv hS W (2 ^ i) hW₀ hW).symm ((compTorsEquiv W (2 ^ i) hW v).symm y) =
      (compTorsEquiv W (2 ^ i) hW₀ v).symm y := by
  rw [eq_comm, AddEquiv.symm_apply_eq]
  change y = compTors W (2 ^ i) v ((torsInflEquiv hS W (2 ^ i) hW₀ hW).symm
    ((compTorsEquiv W (2 ^ i) hW v).symm y))
  rw [← compTors_torsInfl hS W (2 ^ i) v]
  change y = compTors W (2 ^ i) v ((torsInflEquiv hS W (2 ^ i) hW₀ hW)
    ((torsInflEquiv hS W (2 ^ i) hW₀ hW).symm ((compTorsEquiv W (2 ^ i) hW v).symm y)))
  rw [AddEquiv.apply_symm_apply]
  exact ((compTorsEquiv W (2 ^ i) hW v).apply_symm_apply y).symm

/-- **The torsion transport carries `1 ⊗ j_S⁻¹` to `1 ⊗ j_{S₀}⁻¹`.** Kind: PROVED. -/
theorem tensInfl_oneTmul (hW₀ : FullTorsion K S₀ W (2 ^ i)) (hW : FullTorsion K S W (2 ^ i))
    {G₁ G₂ : Type} [Group G₁] [Group G₂] (α₁ : G₁ →* (Acoef i)ˣ) (α₂ : G₂ →* (Acoef i)ˣ)
    (v : HeightOneSpectrum (𝓞 K))
    (y : TorsAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) (2 ^ i)) :
    tensInfl hS W i hW₀ hW (oneTmul (Acoef i) α₁ (TorsS K S W ((2 ^ i : ℕ) : ℤ))
        ((compTorsEquiv W (2 ^ i) hW v).symm y)) =
      oneTmul (Acoef i) α₂ (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ))
        ((compTorsEquiv W (2 ^ i) hW₀ v).symm y) := by
  change tensInfl hS W i hW₀ hW ((1 : Acoef i) ⊗ₜ ((compTorsEquiv W (2 ^ i) hW v).symm y)) =
    (1 : Acoef i) ⊗ₜ ((compTorsEquiv W (2 ^ i) hW₀ v).symm y)
  rw [tensInfl_tmul, compTorsEquiv_symm_infl]

end Tors

/-! ### The coefficient map at a Kummer place -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} {x : Addr F.b}
  (U : RelaxedUnivPres C D F Ψ) (s : ℕ)
  (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) [IsOpenKer αG] (hloc : U.Loc2NHypR s αG)
  (P : StagedPresentation C D F x Ψ) (hS : P.S s = U.S₀ s)
  (hW₀ : FullTorsion C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) (2 ^ s))
  (hα : alphaAt U x s αG = (P.alphaF s s).comp (inflMap C.K (hPS U s P hS)).toMonoidHom)

/-- **The coefficient map at a Kummer place** `famMR → famM P` (`famMap ∘ trLin`).
Kind: definition. -/
def TL (v : Places C.K (P.S s)) :
    ResMod (locMap C.K (U.S₀ s) v.1) (U.famMR s s) →ₗ[StageRing s]
      ResMod (locMap C.K (P.S s) v.1) (famM P s s) :=
  (famMapLoc U s αG P hS hW₀ v).comp (trLin U x s αG (plU U s P hS v))

omit [IsOpenKer αG] in
include hloc hα in
theorem TL_smul (v : Places C.K (P.S s)) (hk : v.1 ∈ U.Pk) (g : Gloc C.K v.1)
    (m : ResMod (locMap C.K (U.S₀ s) v.1) (U.famMR s s)) :
    TL U s αG P hS hW₀ v (ContinuousMonoidHom.id _ g • m) = g • TL U s αG P hS hW₀ v m := by
  change famMapLoc U s αG P hS hW₀ v (trLin U x s αG (plU U s P hS v)
      (ContinuousMonoidHom.id _ g • m)) = _
  rw [trLin_smul U x s αG hloc (plU U s P hS v) hk]
  exact famMapLoc_smul U s αG P hS hW₀ hα v g _

omit [IsOpenKer αG] in
theorem TL_bijective (v : Places C.K (P.S s)) :
    Function.Bijective (TL U s αG P hS hW₀ v) :=
  (famMap_bijective U s αG P hS hW₀).comp ⟨fun _ _ h => h, fun m => ⟨m, rfl⟩⟩

theorem ψLv_trLoc (v : Places C.K (P.S s)) (hk : v.1 ∈ U.Pk) (n : ℤ) (c) :
    (ψLv U s αG P hS hW₀ hα v).f n n rfl ((trLoc U x s αG hloc (plU U s P hS v) hk).f n n rfl c) =
      (cochMapφ (ContinuousMonoidHom.id _) (TL U s αG P hS hW₀ v)
        (TL_smul U s αG hloc P hS hW₀ hα v hk)).f n n rfl c := by
  rcases n with n | n
  · refine Subtype.ext (funext fun g => ?_)
    have e1 := contCochainsMap_apply (ContinuousMonoidHom.id (Gloc C.K v.1))
      (famMapLoc U s αG P hS hW₀ v) continuous_of_discreteTopology
      (famMapLoc_smul U s αG P hS hW₀ hα v) n
      (((contCochainsMap (ContinuousMonoidHom.id (Gloc C.K v.1)) (trLin U x s αG (plU U s P hS v))
        continuous_of_discreteTopology (trLin_smul U x s αG hloc (plU U s P hS v) hk)).f n).hom c) g
    have e2 := contCochainsMap_apply (ContinuousMonoidHom.id (Gloc C.K v.1))
      (trLin U x s αG (plU U s P hS v)) continuous_of_discreteTopology
      (trLin_smul U x s αG hloc (plU U s P hS v) hk) n c (ContinuousMonoidHom.id (Gloc C.K v.1) ∘ g)
    have e3 := contCochainsMap_apply (ContinuousMonoidHom.id (Gloc C.K v.1))
      (TL U s αG P hS hW₀ v) continuous_of_discreteTopology
      (TL_smul U s αG hloc P hS hW₀ hα v hk) n c g
    exact e1.trans ((congrArg (famMapLoc U s αG P hS hW₀ v) e2).trans e3.symm)
  · rfl

/-- The twist comparison followed by `φ_{q₂}` is `φ_{q₁}` on torsion. Kind: PROVED. -/
theorem twistTors_twτT {F' : Type} [Field F'] [CharZero F'] [DecidableEq F']
    (W' : WeierstrassCurve F') (h2 : (2 : F') ≠ 0) {h₁ h₂ : F'} {q₁ q₂ : AlgebraicClosure F'}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hqh₁ : q₁ ^ 2 = algebraMap F' (AlgebraicClosure F') h₁)
    (hqh₂ : q₂ ^ 2 = algebraMap F' (AlgebraicClosure F') h₂) (m : ℕ)
    (t : TorsAlg F' (twistK W' h₁) m) :
    twistTors W' h₂ h2 hq₂ hqh₂ m (twτT W' h2 hq₁ hq₂ hqh₁ hqh₂ m t) =
      twistTors W' h₁ h2 hq₁ hqh₁ m t :=
  Subtype.ext ((twistPt W' h₂ h2 hq₂ hqh₂).apply_symm_apply
    (twistPt W' h₁ h2 hq₁ hqh₁ (t : PtAlg F' (twistK W' h₁))))

variable (hPkS : U.Pk ⊆ P.S₀ s) (hPkP : P.Pk = U.Pk)
  (hfixP : ∀ v : Places C.K (P.S s), v.1 ∈ U.Pk →
    ∀ σ : Field.absoluteGaloisGroup (v.1.adicCompletion C.K),
      σ.toAlgHom (localSqrt (P.sh s) v.1) = localSqrt (P.sh s) v.1)

open scoped Classical in
/-- **The Kummer matches** (the hypothesis `kum` of `specFlatHom`): at the stage `0` both
conditions are full; at a positive stage the base Kummer condition of `E` and the Kummer condition
of `E^{(h_x)}` correspond under the descended twist comparison. Kind: definition. -/
def kumOf : KumMatches U s αG hloc P hS hW₀ hα := by
  intro v hk h
  refine PairMap.ofComp _ _ _ (ψLv_trLoc U s αG hloc P hS hW₀ hα v hk) _ ?_
  cases s with
  | zero =>
    exact PairMap.full _ (fun n => cochMapφ_bijective (ContinuousMonoidHom.id _)
      (ContinuousMonoidHom.id _) (fun _ => rfl) (fun _ => rfl) _ _
      (TL_bijective U 0 αG P hS hW₀ v) n)
  | succ n =>
    letI := acoefTop (n + 1)
    haveI := acoefTop_discrete (n + 1)
    letI := stageIsoA (n + 1)
    have hkP : v.1 ∈ P.Pk := hPkP ▸ hk
    haveI : (localTwist ((Ecurve ℓ).baseChange C.K) 1 v.1).IsElliptic :=
      isElliptic_localTwist _ one_ne_zero v.1
    haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1))) v.1
    have hq₁ := localSqrt_ne_zero (1 : KS C.K (U.S₀ (n + 1))) one_ne_zero v.1
    have hqh₁ := localSqrt_sq (1 : KS C.K (U.S₀ (n + 1))) (one_sq_KS _) v.1
    have hq₂ := localSqrt_ne_zero (P.sh (n + 1)) (P.hs0 (n + 1)) v.1
    have hqh₂ := localSqrt_sq (P.sh (n + 1)) (P.hs (n + 1)) v.1
    have hf₁ : ∀ σ : Field.absoluteGaloisGroup (v.1.adicCompletion C.K),
        σ.toAlgHom (localSqrt (1 : KS C.K (U.S₀ (n + 1))) v.1) =
          localSqrt (1 : KS C.K (U.S₀ (n + 1))) v.1 := fun σ => by
      rw [localSqrt, map_one, map_one]
    refine PairMap.transport _
      (congrArg (fun c : CondAt C.K (U.S₀ (n + 1)) (StageRing (n + 1)) (U.famMR (n + 1) (n + 1))
          (plU U (n + 1) P hS v) => (⟨c.U, c.i⟩ : Σ V : GCx (StageRing (n + 1)), GHom V _))
        (dite_eq_left_of_eq_true (eq_true hk)))
      (congrArg (fun c : CondAt C.K (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
          ⟨v.1, P.hS (n + 1) h⟩ => (⟨c.U, c.i⟩ : Σ V : GCx (StageRing (n + 1)), GHom V _))
        (dite_eq_left_of_eq_true (eq_true hkP))) ?_
    have hι₁ := kummerIotaS_smul (U.hS (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
      (1 : KS C.K (U.S₀ (n + 1))) (one_sq_KS _) one_ne_zero
      (alphaStage (n + 1) (1 : KS C.K (U.S₀ (n + 1))) (one_sq_KS _) one_ne_zero (U.ξ (n + 1))
        (U.ψf (n + 1) (n + 1))) (HasFullTwoTorsion.full (n + 1))
      ⟨v.1, U.hS (n + 1) (hS.le v.2)⟩
      (isLocallyQuadAt_stage (n + 1) (1 : KS C.K (U.S₀ (n + 1))) (one_sq_KS _) one_ne_zero
        (U.ξ (n + 1)) (U.ψf (n + 1) (n + 1)) (U.hΨ (n + 1) (n + 1)) v.1 hk)
    have hι₂ := kummerIotaS_smul (P.hS (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
      (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1))
      (alphaStage (n + 1) (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1)) (P.ξ (n + 1))
        (P.ψf (n + 1) (n + 1))) (HasFullTwoTorsion.full (n + 1)) ⟨v.1, P.hS (n + 1) h⟩
      (isLocallyQuadAt_stage (n + 1) (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1))
        (P.ξ (n + 1)) (P.ψf (n + 1) (n + 1)) (P.hΨ (n + 1) (n + 1)) v.1 hkP)
    refine kumPair _ _ hι₂ (TL U (n + 1) αG P hS hW₀ v) (TL_smul U (n + 1) αG hloc P hS hW₀ hα v hk)
      (twD _ two_ne_zero hq₁ hq₂ hqh₁ hqh₂ hf₁ (hfixP v hk))
      (twτT _ two_ne_zero hq₁ hq₂ hqh₁ hqh₂ (2 ^ (n + 1)))
      (twDefect _ two_ne_zero hq₁ hq₂ hqh₁ hqh₂ hf₁ (hfixP v hk) (2 ^ (n + 1)))
      (kummerFun_twD _ two_ne_zero hq₁ hq₂ hqh₁ hqh₂ hf₁ (hfixP v hk) (2 ^ (n + 1))) ?_ hι₁
      (twD_surjective _ two_ne_zero hq₁ hq₂ hqh₁ hqh₂ hf₁ (hfixP v hk))
      (TL_bijective U (n + 1) αG P hS hW₀ v)
    intro t
    exact (tensInfl_oneTmul (hPS U (n + 1) P hS) ((Ecurve ℓ).baseChange C.K) (n + 1) hW₀
        (HasFullTwoTorsion.full (n + 1)) (U.alphaR (n + 1) (n + 1)) (P.alphaF (n + 1) (n + 1))
        v.1 _).trans
      (congrArg (fun y => oneTmul (Acoef (n + 1)) (P.alphaF (n + 1) (n + 1))
          (TorsS C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (n + 1) : ℕ) : ℤ))
          ((compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ (n + 1))
            (HasFullTwoTorsion.full (n + 1)) v.1).symm y))
        (twistTors_twτT _ two_ne_zero hq₁ hq₂ hqh₁ hqh₂ (2 ^ (n + 1)) t).symm)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
