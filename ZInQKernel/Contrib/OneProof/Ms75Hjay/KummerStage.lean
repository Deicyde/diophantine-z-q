import ZInQKernel.Contrib.OneProof.Ms75Final.Post

/-!
# The field `hjay` of base zero, step H3b: the stage comparison on the Kummer cocycle of a point

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986: `z₀ = i(LmP)`), the stage comparison
(tex 3912–3916, 3933–3938).

The global coefficient map of the stage comparison (`coefModTGlob`: inflation `G_{K,S s} → G_{K,S}`
and `T₂E → M_s`, `y ↦ 1 ⊗ (y mod 2^s)`) sends the global `2`-adic Kummer cocycle `a_R` of a rational
point `P` with a global tower `R` to a cocycle of the fibre `t = 0` whose fibre class is the Kummer
class of `P`:

* `gPt_ptMap` (PROVED): the points of `E(K_S)` and of `E(K_{S'})`, `S ⊆ S'`, read in `E(K̄)`;
* `ptMap_stageTors` (PROVED): the identification `E(K_S)[2^s] ≃ E(K_{S₀ s})[2^s]` of the coefficient
  map is compatible with the inclusions into `E(K_{S s})`;
* `fibPt_famMk_one_tmul` (PROVED): the fibre point of `1 ⊗ T`;
* **`fibCochain1_coef_globalKummer`** (PROVED): the fibre cochain of the image of `a_R` is the
  coboundary of the point `R s` read in `E(K_{S s})`;
* **`fibCls_coef_globalKummer`** (PROVED): its fibre class is `fibKummer P`.

Kinds: PROVED. No new hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Hjay

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.CalPoint (IsGlobalDivTower globalKummerCochain pointToKS)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3E2.NormCochain (PtS ptMap ksIncl torsInclS)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (gPt gTors gTorsEquiv tauS stageTors famMk coefModTGlob
  stageCoef)
open ZInQ.Contrib.OneProof.Ms2Heegner (fibPt fibCochain1 fibCls fibKummer cobHom inclK kumB)
open ZInQ.Contrib.OneProof.MsHeegnerStages (stageFibreData stageSelData Rz fib0)
open Classical

attribute [local instance] ZInQ.Contrib.CloudB3E2.NormCochain.ptSAction acoefTop acoefTop_discrete
  ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA ZInQ.Contrib.CloudB3E2.NormCochain.groupRingTop

/-! ### Points over two supports, read in `E(K̄)` -/

section Points

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

/-- `K_S → K_{S'} → K̄` is `K_S → K̄`. PROVED. -/
theorem inclS_ksIncl {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') (z : KS K S) :
    inclS K S' (ksIncl h z) = inclS K S z := by
  exact ZInQ.Contrib.CloudB3E2.NormCochain.coe_ksIncl h z

/-- **`E(K_S) → E(K_{S'}) → E(K̄)` is `E(K_S) → E(K̄)`.** PROVED. -/
theorem gPt_ptMap {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S')
    (z : PtS K S W) : gPt (S := S') W (ptMap h W z) = gPt (S := S) W z := by
  rcases z with _ | ⟨x, y, hxy⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, map_zero]
  · obtain ⟨h', e⟩ := ZInQ.Contrib.CloudB3E2.NormCochain.ptMap_some h W hxy
    rw [e, ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt_some, ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt_some]
    refine congrArg _ ?_
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨inclS_ksIncl h x, inclS_ksIncl h y⟩

end Points

/-! ### The coefficient map at a stage, read on points -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)

/-- **The torsion identification of the coefficient map is compatible with the inclusions into
`E(K_{S s})`**: for `z ∈ E(K_S)[2^s]` with `S ⊆ S s`, the images of `z` and of `stageTors z` in
`E(K_{S s})` agree. PROVED. -/
theorem ptMap_stageTors (hSs : S ⊆ P.S s)
    (z : ZInQ.Manuscript.RC.LambdaCoef.Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :
    ptMap (P.hS s) ((Ecurve ℓ).baseChange C.K) (stageTors P hFull s z : PtS C.K (P.S₀ s) _) =
      ptMap hSs ((Ecurve ℓ).baseChange C.K) (z : PtS C.K S _) := by
  apply ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt_injective (S := P.S s)
  rw [gPt_ptMap, gPt_ptMap, ← ZInQ.Contrib.OneProof.Ms7Mx.E4.coe_gTors,
    ← ZInQ.Contrib.OneProof.Ms7Mx.E4.coe_gTors,
    ← ZInQ.Contrib.OneProof.Ms7Mx.E4.gTorsEquiv_apply _ _ ((P.full s).full s),
    ← ZInQ.Contrib.OneProof.Ms7Mx.E4.gTorsEquiv_apply _ _ (hFull s)]
  exact congrArg Subtype.val ((gTorsEquiv _ _ ((P.full s).full s)).apply_symm_apply _)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The fibre point of `1 ⊗ T`** is `T` read in `E(K_{S s})`. PROVED. -/
theorem fibPt_famMk_one_tmul [NeZero s]
    (T : TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :
    fibPt P s (famMk P s (TensorProduct.tmul ℤ (1 : ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) T)) =
      ptMap (P.hS s) ((Ecurve ℓ).baseChange C.K) (T : PtS C.K (P.S₀ s) _) := by
  have : Fact (1 < 2 ^ s) := ⟨Nat.one_lt_two_pow (NeZero.ne s)⟩
  have hc : (ZInQ.Contrib.OneProof.Ms2Heegner.c0 s (1 : ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s)).val
      = 1 := by
    rw [map_one]
    exact ZMod.val_one _
  have e : fibPt P s (famMk P s (TensorProduct.tmul ℤ (1 : ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) T)) =
      torsInclS (P.hS s) ((Ecurve ℓ).baseChange C.K) s
        (ZInQ.Contrib.OneProof.Ms2Heegner.fibTT ((Ecurve ℓ).baseChange C.K) s
          (1 : ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) T) := rfl
  rw [e]
  show ptMap (P.hS s) ((Ecurve ℓ).baseChange C.K)
      ((ZInQ.Contrib.OneProof.Ms2Heegner.c0 s (1 : ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s)).val • T :
        TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)).1 = _
  rw [hc, one_smul]

variable [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The fibre cochain of the stage image of the global Kummer cocycle** (tex 3912–3916): for a
global tower `R` of `P ∈ E(K)` over `K_S`, `S ⊆ S s`, the fibre cochain of `1 ⊗ c(a_R)` is the
coboundary `g ↦ g R_s − R_s` of the point `R_s` read in `E(K_{S s})`. PROVED. -/
theorem fibCochain1_coef_globalKummer [NeZero s] (hh : Fam.h x = 1) (hSs : S ⊆ P.S s)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → (((Ecurve ℓ).baseChange C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower ((Ecurve ℓ).baseChange C.K) Pt R) :
    letI := (fib0 s).toAlgebra
    fibCochain1 P s (TensorProduct.tmul (ZInQ.Manuscript.RC.Wiring.StageRing s) (1 : Rz s)
        ((coefModTGlob P hFull s hh hSs).f ((1 : ℕ) : ℤ) (globalKummerCochain hR))) =
      cobHom (GKS C.K (P.S s)) (PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K))
        (ptMap hSs ((Ecurve ℓ).baseChange C.K) (R s)) := by
  let _ := (fib0 s).toAlgebra
  have : Fact (1 < 2 ^ s) := ⟨Nat.one_lt_two_pow (NeZero.ne s)⟩
  funext g
  rw [ZInQ.Contrib.OneProof.Ms2Heegner.fibCochain1_tmul, ZInQ.Contrib.OneProof.Ms2Heegner.cobHom_apply]
  have hnu : (ZInQ.Contrib.OneProof.Ms2Heegner.nu s (1 : Rz s)).val = 1 := by
    rw [map_one]
    exact ZMod.val_one _
  rw [hnu, one_smul]
  have hg : ZInQ.Contrib.CloudB3E2.NormCochain.gval
      ((coefModTGlob P hFull s hh hSs).f ((1 : ℕ) : ℤ) (globalKummerCochain hR)) (fun _ => g) =
      stageCoef P hFull s (ZInQ.Manuscript.RC.CalPoint.globalKummerFun hR (inflMap C.K hSs g)) :=
    rfl
  rw [hg, ZInQ.Contrib.OneProof.Ms7Mx.E4.stageCoef_apply, fibPt_famMk_one_tmul,
    ptMap_stageTors P hFull s hSs]
  change ptMap hSs ((Ecurve ℓ).baseChange C.K)
      (WeierstrassCurve.Affine.Point.map (galS C.K S (inflMap C.K hSs g)).toAlgHom (R s) - R s) = _
  rw [map_sub, ← ZInQ.Contrib.CloudB3E2.NormCochain.ptMap_smul hSs]
  rfl

omit [(Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **A rational point read in `E(K_S)` and then in `E(K_{S'})`** is the point read in `E(K_{S'})`.
PROVED. -/
theorem ptMap_pointToKS {S' : Set (HeightOneSpectrum (𝓞 C.K))} (h : S ⊆ S')
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    ptMap h ((Ecurve ℓ).baseChange C.K) (pointToKS S ((Ecurve ℓ).baseChange C.K) Pt) =
      inclK ((Ecurve ℓ).baseChange C.K) S' Pt := by
  rcases Pt with _ | ⟨x, y, hxy⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, map_zero]
  · change ptMap h ((Ecurve ℓ).baseChange C.K)
        (WeierstrassCurve.Affine.Point.map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
          (Algebra.ofId C.K (KS C.K S))
          (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _ (.some x y hxy))) =
      WeierstrassCurve.Affine.Point.map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
        (Algebra.ofId C.K (KS C.K S'))
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _ (.some x y hxy))
    rw [WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some,
      WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
    obtain ⟨h', e⟩ := ZInQ.Contrib.CloudB3E2.NormCochain.ptMap_some h ((Ecurve ℓ).baseChange C.K)
      ((((Ecurve ℓ).baseChange C.K).toAffine.baseChange_nonsingular
        (Algebra.ofId C.K (KS C.K S)).injective _ _).mpr
        ((((Ecurve ℓ).baseChange C.K).toAffine.baseChange_nonsingular
          (Algebra.ofId C.K C.K).injective _ _).mp hxy))
    rw [e]
    exact ZInQ.Manuscript.RC.KummerMaps.some_eq_some ((ksIncl h).commutes x)
      ((ksIncl h).commutes y) _ _

end Stage

/-! ### The fibre class -/

section FibreClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

/-- **The fibre class of the stage image of the global Kummer cocycle is the Kummer class of the
point** (tex 3895–3986, 3912–3916): `fibCls (1 ⊗ c(a_R)) = fibKummer P`. PROVED. -/
theorem fibCls_coef_globalKummer (hh : Fam.h x = 1) (t : ℕ) (I : E2ChainInputsS P t)
    (hSs : S ⊆ P.S (t + 1)) {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
    {R : ℕ → (((Ecurve ℓ).baseChange C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower ((Ecurve ℓ).baseChange C.K) Pt R) :
    letI := (fib0 (t + 1)).toAlgebra
    fibCls P (t + 1) (TensorProduct.tmul (ZInQ.Manuscript.RC.Wiring.StageRing (t + 1))
        (1 : Rz (t + 1))
        ((coefModTGlob P hFull (t + 1) hh hSs).f ((1 : ℕ) : ℤ) (globalKummerCochain hR))) =
      fibKummer P t I Pt := by
  let _ := (fib0 (t + 1)).toAlgebra
  obtain ⟨Q, hQ⟩ := ZInQ.Contrib.OneProof.Ms2Heegner.exists_divQ t I Pt
  rw [← ZInQ.Contrib.OneProof.Ms2Heegner.fibCls_jLift t I Pt Q hQ]
  change QuotientAddGroup.mk' _ (fibCochain1 P (t + 1) _) =
    QuotientAddGroup.mk' _ (fibCochain1 P (t + 1) _)
  rw [fibCochain1_coef_globalKummer P hFull (t + 1) hh hSs hR,
    ZInQ.Contrib.OneProof.Ms2Heegner.fibCochain1_jLift t Pt Q hQ, QuotientAddGroup.mk'_eq_mk']
  set a := ptMap hSs ((Ecurve ℓ).baseChange C.K) (R (t + 1))
  set b := ptMap (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) Q
  have htors : (((2 ^ (t + 1) : ℕ) : ℤ)) • (b - a) = 0 := by
    have hb : (((2 ^ (t + 1) : ℕ) : ℤ)) • b = inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1)) Pt := by
      rw [← map_zsmul, hQ]
      exact ZInQ.Contrib.OneProof.Ms2Heegner.ptMap_inclK t Pt
    have ha : (((2 ^ (t + 1) : ℕ) : ℤ)) • a = inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1)) Pt := by
      rw [← map_zsmul, natCast_zsmul, hR.two_pow_smul (t + 1)]
      exact ptMap_pointToKS hSs Pt
    rw [smul_sub, hb, ha, sub_self]
  refine ⟨cobHom _ _ (b - a), ⟨b - a, htors, rfl⟩, ?_⟩
  rw [map_sub, add_sub_cancel]

end FibreClass

end ZInQ.Contrib.OneProof.Ms75Hjay
