import ZInQKernel.Contrib.OneProof.HPcB.TwJCycle
import ZInQKernel.Contrib.OneProof.Ms7Mx.HJ.Wiring

/-!
# The twist descent over `K_S` (hPc-B, L1: the cocycle-level twist identity)

Manuscript `diophantine_zq.tex`, the central point on the twist (tex 3893–3908) and the twisted
Kummer cocycle `g ↦ χ_h(g) g Q − Q` of (4.5) (tex 3912–3916). For `u ∈ K_S` with `u² = d`, the map
`ψ_u : E^{(d)}(K_S) → E(K_S)`, `(X, Y) ↦ (X/u², Y/u³)` (F2's `twistEmbK` over `K_S`, followed by the
base-change identification), satisfies `ψ_u(g R) = χ_d(g) · g ψ_u(R)`. Hence the χ-twisted Kummer
cocycle of `ψ_u R` is `ψ_u` of the untwisted cocycle `g ↦ g R − R` of `R` on `E^{(d)}`.

* `psiU` (definition), `psiU_some`, `psiU_neg`, `psiU_congr` (PROVED);
* **`psiU_map`** (PROVED): `ψ_u(g R) = χ_d(g) · g ψ_u(R)`;
* **`cobHomχ_psiU`** (PROVED): the twisted coboundary cocycle of `ψ_u R` is `g ↦ ψ_u(g R − R)`;
* `inclH_twistEmbK` (PROVED): `E(H_c) ⊆ E(K_S)` after `ψ_s` is `ψ_{ψ_H(s)}` over `K_S`;
* **`inclH_basePointχ_eq_psiU`** (PROVED, with F2's `HJ.twistEmbK_centralPt_eq_basePointχ`):
  `inclH(n • P^χ) = ±ψ_u(n • centralPt)` for any square root `u` of `h` in `K_S`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.HPcB

open WeierstrassCurve
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53 (qtwist)
open ZInQ.Contrib.CloudB3RC53.GenusOdd (twistVC twistVC_smul)
open ZInQ.Contrib.OneProof.Ms7Mx.HJ (twistEmbK twistEmbK_some)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (cobHomχ cobHomχ_apply)

attribute [local instance] ptSAction
attribute [local instance high] Classical.decEq

section Generic

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (E : WeierstrassCurve ℚ) (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0) (d : ℚ) {u : KS K S}
  (hu0 : u ≠ 0) (hud : u ^ 2 = algebraMap ℚ (KS K S) d)

/-- **The twist map over `K_S`** `ψ_u : E^{(d)}(K_S) → E(K_S)` (definition). -/
def psiU : ((qtwist E d).baseChange (KS K S)).toAffine.Point →+ PtS K S (E.baseChange K) :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve (KS K S) => V.toAffine.Point)
    (ZInQ.Manuscript.RC.KummerMaps.tateCurveEqS K S E).symm).toAddMonoidHom.comp
    (twistEmbK (K := KS K S) (H := KS K S) E d u (twistVC_smul E h₁ h₃ hu0 hud))

include h₁ h₃ in
/-- `ψ_u(X, Y) = (X/u², Y/u³)` (PROVED). -/
theorem psiU_some {X Y : KS K S} (h : ((qtwist E d).baseChange (KS K S)).toAffine.Nonsingular X Y) :
    ∃ h' : ((E.baseChange K).baseChange (KS K S)).toAffine.Nonsingular (X / u ^ 2) (Y / u ^ 3),
      psiU E h₁ h₃ d hu0 hud (.some X Y h) = .some _ _ h' := by
  obtain ⟨h', e⟩ := twistEmbK_some (K := KS K S) (H := KS K S) E h₁ h₃ d hu0 hud h
  have h'' : ((E.baseChange K).baseChange (KS K S)).toAffine.Nonsingular (X / u ^ 2) (Y / u ^ 3) := by
    rw [ZInQ.Manuscript.RC.KummerMaps.tateCurveEqS K S E]
    simpa using h'
  refine ⟨h'', ?_⟩
  unfold psiU
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply, e,
    AddEquiv.cast_apply]
  rw [Affine.Point.cast_some (ZInQ.Manuscript.RC.KummerMaps.tateCurveEqS K S E).symm]
  simp

include hud in
/-- `u² = d` over `K`. PROVED. -/
theorem sq_eq_algebraMap_K : u ^ 2 = algebraMap K (KS K S) (algebraMap ℚ K d) := by
  rw [← IsScalarTower.algebraMap_apply]
  exact hud

/-- The action of `G_{K,S}` on `E^{(d)}(K_S)` (definition). -/
def twAct (g : GKS K S) :
    ((qtwist E d).baseChange (KS K S)).toAffine.Point →+
      ((qtwist E d).baseChange (KS K S)).toAffine.Point :=
  Affine.Point.map (W' := (qtwist E d).toAffine) ((galS K S g).toAlgHom.restrictScalars ℚ)

/-- **`ψ_u` is `χ_d`-twisted equivariant**: `ψ_u(g R) = χ_d(g) · g ψ_u(R)` (PROVED). -/
theorem psiU_map (g : GKS K S) (R : ((qtwist E d).baseChange (KS K S)).toAffine.Point) :
    psiU E h₁ h₃ d hu0 hud (twAct E d g R) =
      ((quadChar u (sq_eq_algebraMap_K d hud) hu0 g : ℤˣ) : ℤ) • (g • psiU E h₁ h₃ d hu0 hud R) := by
  rcases R with _ | ⟨X, Y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, smul_zero, smul_zero]
  · have hg := quadChar_spec u (sq_eq_algebraMap_K d hud) hu0 g
    unfold twAct
    rw [Affine.Point.map_some, (psiU_some E h₁ h₃ d hu0 hud _).choose_spec]
    obtain ⟨h2, e2⟩ := psiU_some E h₁ h₃ d hu0 hud h
    rw [e2]
    change _ = _ • Affine.Point.map (W' := (E.baseChange K).toAffine)
      ((galS K S g : KS K S ≃ₐ[K] KS K S) : KS K S →ₐ[K] KS K S) (.some _ _ h2)
    rw [Affine.Point.map_some]
    rcases Int.units_eq_one_or (quadChar u (sq_eq_algebraMap_K d hud) hu0 g) with hχ | hχ
    · rw [hχ] at hg ⊢
      simp only [Units.val_one, one_smul] at hg ⊢
      congr 1 <;> simp [map_div₀, map_pow, hg]
    · rw [hχ] at hg ⊢
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at hg ⊢
      rw [Affine.Point.neg_some]
      congr 1
      · simp [map_div₀, map_pow, hg]
      · simp only [Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map, h₁, h₃,
          map_zero, zero_mul, sub_zero, map_div₀, map_pow]
        simp only [AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, hg]
        ring

/-- **The χ-twisted coboundary cocycle of `ψ_u R` is `ψ_u` of the untwisted one**:
`χ_d(g) · g ψ_u(R) − ψ_u(R) = ψ_u(g R − R)` (PROVED). With `2^k R = R₀ ∈ E^{(d)}(K)` this says the
twisted Kummer cocycle of `ψ_u R` is `ψ_u` of the Kummer cocycle `g ↦ g R − R` of `R₀` on
`E^{(d)}`. -/
theorem cobHomχ_psiU (R : ((qtwist E d).baseChange (KS K S)).toAffine.Point) (g : GKS K S) :
    cobHomχ (GKS K S) (PtS K S (E.baseChange K)) (quadChar u (sq_eq_algebraMap_K d hud) hu0)
        (psiU E h₁ h₃ d hu0 hud R) g =
      psiU E h₁ h₃ d hu0 hud (twAct E d g R - R) := by
  rw [cobHomχ_apply, map_sub, psiU_map]

include hud in
/-- `(-u)² = d` (PROVED). -/
theorem neg_sq_eq : (-u) ^ 2 = algebraMap ℚ (KS K S) d := by
  rw [neg_sq]
  exact hud

/-- **`ψ_{-u} = -ψ_u`** (PROVED). -/
theorem psiU_neg (R : ((qtwist E d).baseChange (KS K S)).toAffine.Point) :
    psiU E h₁ h₃ d (neg_ne_zero.mpr hu0) (neg_sq_eq d hud) R = -psiU E h₁ h₃ d hu0 hud R := by
  rcases R with _ | ⟨X, Y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, neg_zero]
  · rw [(psiU_some E h₁ h₃ d (neg_ne_zero.mpr hu0) (neg_sq_eq d hud) h).choose_spec,
      (psiU_some E h₁ h₃ d hu0 hud h).choose_spec, Affine.Point.neg_some]
    congr 1
    · rw [neg_sq]
    · simp only [Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map, h₁, h₃,
        map_zero, zero_mul, sub_zero]
      ring

end Generic

/-! ### The central point and the twisted base point -/

section Central

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53.CST (conductorOrder)
open ZInQ.Contrib.CloudB3RC53.GenusOdd (heegnerSum chiSign IsQuadRingClassChar)
open ZInQ.Contrib.OneProof.Ms7Mx.HJ (centralPt)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (basePointχ)
open ZInQ.Contrib.OneProof.MsHeegnerStages (ringField anchorPt)
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData)

attribute [local instance] ZInQ.Contrib.OneProof.Ms7Mx.GE.charZero_sub

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ} (h₁ : E.a₁ = 0)
  (h₃ : E.a₃ = 0) {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
  {D : HeegnerPointData E} (hA : FullAnchor E K p ι κ D) {c : ℕ} [NeZero c]
  (hcop : c.Coprime (D.N * D.DK.natAbs)) {h : ℤ} {χ : Pic (conductorOrder K c) →* ℂˣ}
  (hquad : IsQuadRingClassChar K c h χ) {s : ringClassField (conductorOrder K c)} (hs : s ≠ 0)
  (hsd : s ^ 2 = algebraMap ℚ (ringClassField (conductorOrder K c)) (h : ℚ))
  (hlink : ∀ σ : Gal(ringClassField (conductorOrder K c)/K),
    σ s = (chiSign χ ((ringClassArtinEquiv (conductorOrder K c)).symm σ) :
      ringClassField (conductorOrder K c)) * s)

include hsd in
/-- `s² = h` over `K` (PROVED). -/
theorem sq_eq_algebraMap_int : s ^ 2 = algebraMap K (ringField K c) ((h : ℤ) : K) := by
  rw [hsd, map_intCast, map_intCast]

variable {S : Set (HeightOneSpectrum (𝓞 K))}
  (hS : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ (conductorOrder K c).conductor → v ∈ S)

include hs in
/-- `ψ_H(s) ≠ 0` (PROVED). -/
theorem psiH_ne_zero : ZInQ.Contrib.OneProof.Ms7Mx.GE.ψH S c hS s ≠ 0 :=
  (map_ne_zero _).mpr hs

include hsd in
/-- `ψ_H(s)² = h` (PROVED). -/
theorem psiH_sq : (ZInQ.Contrib.OneProof.Ms7Mx.GE.ψH S c hS s) ^ 2 =
    algebraMap ℚ (KS K S) (h : ℚ) := by
  rw [← map_pow, hsd]
  simp

include h₁ h₃ hs hsd in
/-- **`ψ_s` over `H_c` followed by `E(H_c) ⊆ E(K_S)` is `ψ_{ψ_H(s)}` over `K_S` after
`E^{(h)}(K) ⊆ E^{(h)}(K_S)`** (PROVED). -/
theorem inclH_twistEmbK (P : ((qtwist E (h : ℚ)).baseChange K).toAffine.Point) :
    ZInQ.Contrib.OneProof.Ms7Mx.GE.inclH E S c hS
        (twistEmbK E (h : ℚ) s (twistVC_smul E h₁ h₃ hs hsd) P) =
      psiU E h₁ h₃ (h : ℚ) (psiH_ne_zero hs hS) (psiH_sq hsd hS)
        (Affine.Point.map (W' := (qtwist E (h : ℚ)).toAffine) (IsScalarTower.toAlgHom ℚ K (KS K S)) P) := by
  rcases P with _ | ⟨X, Y, hP⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
  · obtain ⟨h', e⟩ := twistEmbK_some (K := K) (H := ringClassField (conductorOrder K c)) E h₁ h₃
      (h : ℚ) hs hsd hP
    rw [e, Affine.Point.map_some, (psiU_some E h₁ h₃ (h : ℚ) (psiH_ne_zero hs hS) (psiH_sq hsd hS) _).choose_spec]
    unfold ZInQ.Contrib.OneProof.Ms7Mx.GE.inclH
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      AddEquiv.cast_apply]
    rw [Affine.Point.cast_some]
    erw [Affine.Point.map_some]
    · congr 1
    · exact (ZInQ.Contrib.OneProof.Ms7Mx.GE.bcH_eq E (ringField K c)).symm

/-- `ψ_u` depends only on `u` (PROVED). -/
theorem psiU_congr {d : ℚ} {u u' : KS K S} (hu : u = u') (hu0 : u ≠ 0)
    (hud : u ^ 2 = algebraMap ℚ (KS K S) d) (hu0' : u' ≠ 0) (hud' : u' ^ 2 = algebraMap ℚ (KS K S) d)
    (R : ((qtwist E d).baseChange (KS K S)).toAffine.Point) :
    psiU E h₁ h₃ d hu0 hud R = psiU E h₁ h₃ d hu0' hud' R := by
  subst hu
  rfl

include hA hcop hquad hlink in
/-- **The stage point is `±ψ_u` of the central point** (PROVED): for any square root `u ≠ 0` of `h`
in `K_S` and any `n`, `inclH(n • P^χ) = ±ψ_u(n • centralPt)`, the sign being that of
`ψ_H(s) = ±u`. -/
theorem inclH_basePointχ_eq_psiU {u : KS K S} (hu0 : u ≠ 0)
    (hud : u ^ 2 = algebraMap ℚ (KS K S) (h : ℚ)) (n : ℤ) :
    ∃ ε : ℤˣ, ZInQ.Contrib.OneProof.Ms7Mx.GE.inclH E S c hS
        (n • basePointχ hA hcop (sq_eq_algebraMap_int hsd) hs) =
      (ε : ℤ) • psiU E h₁ h₃ (h : ℚ) hu0 hud
        (Affine.Point.map (W' := (qtwist E (h : ℚ)).toAffine) (IsScalarTower.toAlgHom ℚ K (KS K S))
          (n • centralPt h₁ h₃ hA hcop hquad hs hsd hlink)) := by
  have key : ZInQ.Contrib.OneProof.Ms7Mx.GE.inclH E S c hS
      (n • basePointχ hA hcop (sq_eq_algebraMap_int hsd) hs) =
      psiU E h₁ h₃ (h : ℚ) (psiH_ne_zero hs hS) (psiH_sq hsd hS)
        (Affine.Point.map (W' := (qtwist E (h : ℚ)).toAffine) (IsScalarTower.toAlgHom ℚ K (KS K S))
          (n • centralPt h₁ h₃ hA hcop hquad hs hsd hlink)) := by
    rw [← ZInQ.Contrib.OneProof.Ms7Mx.HJ.twistEmbK_centralPt_eq_basePointχ h₁ h₃ hA hcop hquad hs
      hsd hlink (sq_eq_algebraMap_int hsd), ← map_zsmul, inclH_twistEmbK h₁ h₃ hs hsd hS]
  have hsq : (ZInQ.Contrib.OneProof.Ms7Mx.GE.ψH S c hS s) ^ 2 = u ^ 2 := by
    rw [psiH_sq hsd hS, hud]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · refine ⟨1, ?_⟩
    rw [key, Units.val_one, one_smul]
    exact psiU_congr h₁ h₃ he _ _ _ _ _
  · refine ⟨-1, ?_⟩
    rw [key, Units.val_neg, Units.val_one, neg_smul, one_smul,
      psiU_congr h₁ h₃ he _ _ (neg_ne_zero.mpr hu0) (neg_sq_eq (h : ℚ) hud), psiU_neg]

end Central

end ZInQ.Contrib.OneProof.HPcB
