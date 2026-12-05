import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.TraceTwistStage

/-!
# The χ-eigen point `inclH (ε • P^χ)` (hPc-B, (b′) step 2)

Manuscript `diophantine_zq.tex`, tex 3893–3916: the twisted base point `P^χ = Σ_σ χ_h(σ) σ(y_c)` of
`E(H_c)` is `χ_h`-eigen for `Gal(H_c/K)` (`galAct_basePointχ`), and its image in `E(K_{S₀})` is
`χ_h`-eigen for `G_{K,S₀}` (`smul_inclH`, `chiH_resH`).

First draft by the previous hPc-B lane (`galAct_basePointχ`, `resH`, `ψH_resH`, `chiH_resH`,
`inclH_some`); continued by lane c-B.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.HPcB

open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms7Mx.GE
open ZInQ.Contrib.CloudB3E2.NormCochain (FullAnchor CSTParam)
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

variable {c : ℕ} [NeZero c] {s : ringField K c} {a : K}

section Eigen

attribute [local instance] charZero_sub

/-- **`P^χ` is `χ_h`-eigen for `Gal(H_c/K)`** (PROVED): reindex the defining sum by `σ ↦ ρσ`. -/
theorem galAct_basePointχ (hA : FullAnchor E K p ι κ D) (hcop : c.Coprime (D.N * D.DK.natAbs))
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) (ρ : ringField K c ≃ₐ[K] ringField K c) :
    galAct E ρ (basePointχ hA hcop hs hs0) =
      ((chiH hs hs0 ρ : ℤˣ) : ℤ) • basePointχ hA hcop hs hs0 := by
  unfold basePointχ
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ (fun σ => ?_)
  rw [Equiv.coe_mulLeft, map_zsmul, ← Module.End.mul_apply, ← map_mul, smul_smul,
    map_mul (chiH hs hs0) ρ σ, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← sq, Int.units_sq,
    Units.val_one, one_mul]

end Eigen

section Incl

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3E2.NormCochain (PtS ptSAction ptS_smul_def)
open NumberField IsDedekindDomain
open WeierstrassCurve WeierstrassCurve.Affine

attribute [local instance] ptSAction

variable (S : Set (HeightOneSpectrum (𝓞 K)))
  (hS : ∀ v : HeightOneSpectrum (𝓞 K),
    v.asIdeal ∣ (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K c).conductor → v ∈ S)

/-- **The restriction `G_{K,S} → Gal(H_c/K)`** (definition). -/
def resH (g : GKS K S) : ringField K c ≃ₐ[K] ringField K c :=
  letI := (ψH S c hS).toRingHom.toAlgebra
  haveI : IsScalarTower K (ringField K c) (KS K S) :=
    IsScalarTower.of_algebraMap_eq fun x => ((ψH S c hS).commutes x).symm
  haveI : Normal K (ringField K c) := IsGalois.to_normal
  (galS K S g).restrictNormal (ringField K c)

/-- `ψ_H ∘ res_H(g) = g ∘ ψ_H` (PROVED). -/
theorem ψH_resH (g : GKS K S) (z : ringField K c) :
    ψH S c hS (resH S hS g z) = galS K S g (ψH S c hS z) := by
  let _ := (ψH S c hS).toRingHom.toAlgebra
  have : IsScalarTower K (ringField K c) (KS K S) :=
    IsScalarTower.of_algebraMap_eq fun x => ((ψH S c hS).commutes x).symm
  have : Normal K (ringField K c) := IsGalois.to_normal
  exact AlgEquiv.restrictNormal_commutes (galS K S g) (ringField K c) z

/-- **`χ_h ∘ res_H = quadChar`** (PROVED): both are the sign of `√a`. -/
theorem chiH_resH (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) {u : KS K S}
    (hu : u ^ 2 = algebraMap K (KS K S) a) (hu0 : u ≠ 0) (g : GKS K S) :
    chiH hs hs0 (resH S hS g) = quadChar u hu hu0 g := by
  have h1 := sqrtChar_spec s a hs hs0 (resH S hS g)
  have h2 := congrArg (ψH S c hS) h1
  rw [ψH_resH, map_mul, map_intCast] at h2
  have hsq : (ψH S c hS s) ^ 2 = u ^ 2 := by rw [← map_pow, hs, AlgHom.commutes, hu]
  have hψ0 : ψH S c hS s ≠ 0 := (map_ne_zero_iff _ (ψH S c hS).toRingHom.injective).mpr hs0
  have h3 : galS K S g (ψH S c hS s) = ((quadChar u hu hu0 g : ℤˣ) : ℤ) * ψH S c hS s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · rw [h, Ms7Mx.GE.quadChar_spec u hu hu0 g]
    · rw [h, map_neg, Ms7Mx.GE.quadChar_spec u hu hu0 g, mul_neg]
  have := IntermediateField.charZero (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside K S)
  exact units_eq_of_mul (ψH S c hS s) hψ0 (h2.symm.trans h3)

/-- `inclH` of an affine point is the point map along `ψ_H` (PROVED). -/
theorem inclH_some {x y : ringField K c}
    (h : (E.baseChange (ringField K c)).toAffine.Nonsingular x y) :
    ∃ h₁, inclH E S c hS (Point.some x y h) =
      Point.map (W' := (E.baseChange K).toAffine) (ψH S c hS) (Point.some x y h₁) :=
  ⟨show ((E.baseChange K).baseChange (ringField K c)).toAffine.Nonsingular x y from
    (bcH_eq (K := K) E (ringField K c)) ▸ h, by
    change Point.map (W' := (E.baseChange K).toAffine) (ψH S c hS)
      (AddEquiv.cast (M := fun V : WeierstrassCurve (ringField K c) => V.toAffine.Point)
        (bcH_eq (K := K) E (ringField K c)).symm (Point.some x y h)) = _
    rw [cast_some]⟩

/-- **`inclH` is equivariant** for any `ρ` lifting `g` along `ψ_H` (PROVED). The Galois element is a
bound variable: elaborating `galAct E (resH S hS g)` directly times out at `whnf`. -/
theorem smul_inclH_of (g : GKS K S) (ρ : ringField K c ≃ₐ[K] ringField K c)
    (hρ : ∀ z, ψH S c hS (ρ z) = galS K S g (ψH S c hS z))
    (X : (E.baseChange (ringField K c)).toAffine.Point) :
    g • inclH E S c hS X = inclH E S c hS (galAct E ρ X) := by
  rcases X with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, map_zero, map_zero, smul_zero]
    exact (map_zero _).symm
  · rw [galAct_apply, ptS_smul_def]
    obtain ⟨h₁, hl⟩ := inclH_some S hS h
    simp only [Point.map_some]
    obtain ⟨h₂, hl₂⟩ := inclH_some S hS
      ((E.toAffine.baseChange_nonsingular (AlgHom.restrictScalars ℚ
        (ρ : ringField K c →ₐ[K] ringField K c)).injective _ _).2 h)
    rw [hl, hl₂]
    simp only [Point.map_some, Point.some.injEq]
    constructor
    · exact (hρ x).symm
    · exact (hρ y).symm

/-- **`inclH` is equivariant along `res_H`** (PROVED). -/
theorem smul_inclH (g : GKS K S) (X : (E.baseChange (ringField K c)).toAffine.Point) :
    g • inclH E S c hS X = inclH E S c hS
      ((galAct E : (ringField K c ≃ₐ[K] ringField K c) →* _) (resH S hS g) X) :=
  smul_inclH_of S hS g (resH S hS g) (ψH_resH S hS g) X

/-- **`inclH (n • P^χ)` is `χ_h`-eigen for `G_{K,S}`** (PROVED): the hypothesis `hP₀` of
`exists_kummer_decompχ`, with `u` any square root of `a` in `K_S`. -/
theorem inclH_basePointχ_eigen (hA : FullAnchor E K p ι κ D)
    (hcop : c.Coprime (D.N * D.DK.natAbs)) (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0)
    {u : KS K S} (hu : u ^ 2 = algebraMap K (KS K S) a) (hu0 : u ≠ 0) (n : ℤ) (g : GKS K S) :
    g • inclH E S c hS (n • basePointχ hA hcop hs hs0) =
      ((quadChar u hu hu0 g : ℤˣ) : ℤ) • inclH E S c hS (n • basePointχ hA hcop hs hs0) := by
  rw [smul_inclH_of S hS g (resH S hS g) (ψH_resH S hS g), map_zsmul, galAct_basePointχ,
    chiH_resH S hS hs hs0 hu hu0 g, map_zsmul, map_zsmul, map_zsmul, smul_comm]

end Incl

end ZInQ.Contrib.OneProof.HPcB
