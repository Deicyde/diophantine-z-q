import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycleKummer

/-!
# The twisted Kummer decomposition at the places above `2N` (any `h_x`)

Manuscript `diophantine_zq.tex`, tex 2743–2760, 3413–3438 (the Kummer condition at the places above
`2N`), tex 3912–3916 (the fibre `t = 0`), at an address with any `h_x`.

At a place `v` above `2N` the character of the fibre module is `χ_h` on the decomposition group. Let
`P₀ ∈ E(K_{S₀})` be a `χ_h`-eigen point (`g P₀ = χ_h(g) P₀`) and `2^i Q = P₀`. Its image in
`E(K̄_v)` is a `χ_h`-eigen point, and the local twist identification `tw : B → E` (`B = E^{(h)}`
over `K_v`) carries the sign `χ_h`; so `tw⁻¹(P₀)` is fixed by `G_{K_v}` and comes from `P' ∈ B(K_v)`.
The local Kummer cocycle of `P'`, carried into the fibre module by `ι_v`, and the restriction of the
twisted global lift `σ ↦ 1 ⊗ (χ_h(σ) σ Q − Q)` differ by the coboundary of `1 ⊗ t₀`. This is main's
`Ms2Heegner.exists_kummer_decomp` without the hypothesis `χ_h = 1` on the decomposition group.

* `twKumT` (definition), `coe_twKumT` (PROVED): the twisted Kummer torsion values;
* **`exists_kummer_decompχ`** (PROVED): the twisted decomposition.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.HPcB

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.OneProof.Ms2Heegner
open Classical

attribute [local instance] ptSAction

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) [NeZero i] (s : KS K S₀) {h : K}
  (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0) (α : GKS K S₀ →* (Acoef i)ˣ)
  (hFull : FullTorsion K S₀ W (2 ^ i)) (v : HeightOneSpectrum (𝓞 K))
  (P₀ : PtS K S₀ W) (hP₀ : ∀ g : GKS K S₀, g • P₀ = ((quadChar s hs hs0 g : ℤˣ) : ℤ) • P₀)
  (Q : PtS K S₀ W) (hQ : ((2 ^ i : ℕ) : ℤ) • Q = P₀)

omit [W.IsElliptic] [NeZero i] in
include hP₀ hQ in
/-- The twisted Kummer values are `2^i`-torsion. PROVED. -/
theorem twKum_mem (g : GKS K S₀) :
    ((quadChar s hs hs0 g : ℤˣ) : ℤ) • (g • Q) - Q ∈
      AddSubgroup.torsionBy (PtS K S₀ W) ((2 ^ i : ℕ) : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← natCast_zsmul, smul_sub,
    smul_comm ((2 ^ i : ℕ) : ℤ) ((quadChar s hs hs0 g : ℤˣ) : ℤ), smul_comm ((2 ^ i : ℕ) : ℤ) g,
    hQ, hP₀ g, smul_smul, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one, one_smul, sub_self]

/-- **The twisted Kummer torsion values** `χ_h(g) g Q − Q`. Definition. -/
def twKumT (g : GKS K S₀) : TorsS K S₀ W ((2 ^ i : ℕ) : ℤ) :=
  ⟨((quadChar s hs hs0 g : ℤˣ) : ℤ) • (g • Q) - Q, twKum_mem W i s hs hs0 P₀ hP₀ Q hQ g⟩

omit [NeZero i] in
include hQ in
/-- **The twisted Kummer decomposition at a place where the character of the fibre module is
`χ_h`** (tex 3413–3438, 3912–3916; main's `exists_kummer_decomp` for any `h_x`). PROVED. -/
theorem exists_kummer_decompχ [(localTwist W h v).IsElliptic]
    (hα : ∀ σ : Gloc K v,
      α (locMap K S₀ v σ) = intUnitsTo (Acoef i) (quadChar s hs hs0 (locMap K S₀ v σ))) :
    ∃ (P' : (localTwist W h v).toAffine.Point) (t₀ : TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)),
      ∀ σ : Gloc K v,
        oneTmul (Acoef i) α (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ))
            (twKumT W i s hs hs0 P₀ hP₀ Q hQ (locMap K S₀ v σ)) =
          kummerIotaBase W i s hs hs0 α hFull v
              (kummerFun (v.adicCompletion K) (localTwist W h v) (2 ^ i) P' σ) +
            (locMap K S₀ v σ • oneTmul (Acoef i) α (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)) t₀ -
              oneTmul (Acoef i) α (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)) t₀) := by
  set F := v.adicCompletion K
  set tw := twistPt (W.baseChange F) (algebraMap K F h) two_ne_zero (localSqrt_ne_zero s hs0 v)
    (localSqrt_sq s hs v) with htw
  set PE := compPt (S := S₀) W v P₀ with hPE
  have heig : ∀ σ : Gloc K v,
      σ • PE = ((quadChar s hs hs0 (locMap K S₀ v σ) : ℤˣ) : ℤ) • PE := fun σ => by
    rw [hPE, ← compPt_smul, ← ptS_smul_def, hP₀, map_zsmul]
  have hfix : ∀ σ : Gloc K v, σ • tw.symm PE = tw.symm PE := by
    intro σ
    apply tw.injective
    rw [htw, twistPt_smul, ← htw, tw.apply_symm_apply, heig σ, smul_smul,
      twistSign_localSqrt s hs hs0 v σ, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one,
      one_smul]
  obtain ⟨P', hP'⟩ := exists_basePt_of_fixed hfix
  set Dv := divPt F (localTwist W h v) (2 ^ i) P' with hDv
  set QE := compPt (S := S₀) W v Q with hQE
  have hT : QE - tw Dv ∈ AddSubgroup.torsionBy (PtAlg F (W.baseChange F)) ((2 ^ i : ℕ) : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, ← map_nsmul, ← map_nsmul, hDv, nsmul_divPt,
      hP', tw.apply_symm_apply, ← natCast_zsmul, hQ, hPE, sub_self]
  set T : TorsAlg F (W.baseChange F) (2 ^ i) := ⟨QE - tw Dv, hT⟩ with hTdef
  set j := compTorsEquiv W (2 ^ i) hFull v with hj
  refine ⟨P', j.symm T, fun σ => ?_⟩
  set u := quadChar s hs hs0 (locMap K S₀ v σ) with hu
  rw [smul_oneTmul (Acoef i) α _ _ _ u (hα σ), kummerIotaBase_apply, ← map_zsmul, ← map_sub,
    ← map_add]
  congr 1
  apply j.injective
  rw [map_add, map_sub, map_zsmul, hj, AddEquiv.apply_symm_apply, ← compTorsEquiv_symm_smul,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, coe_smul_torsAlg,
    compTorsEquiv_apply, coe_compTors, coe_twistTors, coe_kummerFun, hTdef]
  change compPt (S := S₀) W v ((u : ℤ) • (locMap K S₀ v σ • Q) - Q) =
    tw (σ • Dv - Dv) + ((u : ℤ) • (σ • (QE - tw Dv)) - (QE - tw Dv))
  rw [map_sub, map_sub, map_zsmul, ptS_smul_def, compPt_smul, htw, twistPt_smul, ← htw,
    twistSign_localSqrt s hs hs0 v σ, ← hu, smul_sub, smul_sub, hQE]
  abel

end ZInQ.Contrib.OneProof.HPcB
