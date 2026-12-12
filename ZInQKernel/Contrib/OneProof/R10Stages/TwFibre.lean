import ZInQKernel.Contrib.OneProof.R10Stages.Fibre
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FibreKummerTwist

/-!
# The fibre `t = 0` of the no-chain complexes at a general address: the twisted class map

Manuscript `diophantine_zq.tex`, tex 2726, 2781–2783, 3912–3918, at an address with no unused prime
(tex 4150) and any `h_x`.

At `t = 0` the character `χ_{h_x}(1 + t)^{ξ_s}` of the no-chain coefficient module reduces to
`χ_{h_x}` (`ncAlphaF_reducesχ`), so the fibre global cochains map to `χ_{h_x}`-twisted Kummer
cochains (`cobHomχ`, `KumH1χ` of G-E's `Ms7Mx.GE.FibreKummerTwist`). The fibre data
(`ncFibreData`, `ncFibPt`, `ncFibCochain1`) are those of `R10Stages.Fibre`, which do not depend on
`h_x`.

* `ncChi` (definition): `χ_{h_x}` on `G_{K,S₀}`;
* `ncAlphaF_reducesχ` (PROVED): the reduction, for every `h_x`;
* `ncFibCochain1_d_const0χ` (PROVED): the comparison commutes with the twisted `d⁰`;
* `ncFibClsχ` (definition), **`ncFibCls_exactχ`** (PROVED): the twisted class map and `hexact`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 cx0)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (cobHomχ cobHomχ_apply kumBχ KumH1χ fibT_galoisχ)
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

/-- **`χ_{h_x}` on `G_{K,S₀}`** at the stage `s`. Kind: definition. -/
def ncChiS (s : ℕ) : GKS C.K (N.S₀ s) →* ℤˣ := quadChar (N.sh s) (N.hs s) (N.hs0 s)

/-- **`χ_{h_x}` on `G_{K,S₀}`, through the identity inflation** (the form the class map reads).
Kind: definition. -/
def ncChi (s : ℕ) : GKS C.K (N.S₀ s) →* ℤˣ :=
  (ncChiS N s).comp (inflMap C.K (Set.Subset.refl (N.S₀ s)))

omit [(Ecurve ℓ).IsElliptic] in
/-- **The character `χ_{h_x}(1 + t)^{ξ_s}` reduces to `χ_{h_x}` at `t = 0`**, for every `h_x`
(tex 2726, 2781–2783, 3912–3916). Kind: PROVED. -/
theorem ncAlphaF_reducesχ (s : ℕ) [NeZero s] (g : GKS C.K (N.S₀ s)) :
    c0 s (N.alphaF s s g : Acoef s) = (((ncChiS N s g : ℤˣ) : ℤ) : ZMod (2 ^ s)) := by
  have h2 : c0 s ((N.ψf s s (N.ξ s g) : (Acoef s)ˣ) : Acoef s) = 1 := by
    rw [N.hψf s]
    change c0 s (((onePlusT s) ^ (Multiplicative.toAdd (N.ξ s g)).val : (Acoef s)ˣ) : Acoef s) = 1
    rw [Units.val_pow_eq_pow_val, map_pow, c0_onePlusT, one_pow]
  change c0 s (((intUnitsTo (Acoef s)) (quadChar (N.sh s) (N.hs s) (N.hs0 s) g) *
    N.ψf s s (N.ξ s g) : (Acoef s)ˣ) : Acoef s) = _
  rw [Units.val_mul, map_mul, h2, mul_one]
  change c0 s ((intUnitsTo (Acoef s) (ncChiS N s g) : (Acoef s)ˣ) : Acoef s) = _
  rcases Int.units_eq_one_or (ncChiS N s g) with h | h <;> rw [h] <;> simp [intUnitsTo]

/-- **The comparison commutes with the twisted `d⁰`** (tex 3912–3916): the fibre of `d(const m)`
is the `χ_{h_x}`-twisted coboundary of the fibre of `m`. Kind: PROVED. -/
theorem ncFibCochain1_d_const0χ [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s]
    (m : famM0 N s s) :
    letI := (fib0 s).toAlgebra
    ncFibCochain1 N s ((ncFibreData N s).G.d 0 1 rfl ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
      (const0 m : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 0))) =
      cobHomχ (GKS C.K (N.S₀ s)) (PtS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)) (ncChi N s)
        (ncFibPt N s m) := by
  let _ := (fib0 s).toAlgebra
  funext g
  change ncFibCochain1 N s (((globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).d 0 1
    rfl).baseChange (ℤ_[2] ⧸ twoAdicStage s) ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
      (const0 m : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 0))) g = _
  rw [LinearMap.baseChange_tmul]
  erw [ncFibCochain1_tmul]
  rw [map_one, val_one_nsmul, gval_d_const0, map_sub, cobHomχ_apply]
  congr 1
  change (torsInclS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s) (fibT _ s
    (N.alphaF s s) (inflMap C.K (Set.Subset.refl (N.S₀ s)) g •
      (show Mcoef C.K (N.S₀ s) _ s (N.alphaF s s) from m))) = _
  rw [fibT_galoisχ _ s _ _ _ (ncAlphaF_reducesχ N s _), map_zsmul]
  congr 1
  exact ptMap_smul (Set.Subset.refl (N.S₀ s)) _ g
    (torsIncl C.K (N.S₀ s) _ s (fibT _ s (N.alphaF s s) m))

/-- **The twisted class map of the fibre** `cls^χ = [·] ∘ ncFibCochain1` into `KumH1χ`
(tex 3912–3916). Kind: definition. -/
def ncFibClsχ [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s] :
    (ncFibreData N s).G.X 1 →+
      KumH1χ (GKS C.K (N.S₀ s)) (PtS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)) (ncChi N s)
        (2 ^ s) :=
  (QuotientAddGroup.mk' _).comp (ncFibCochain1 N s)

/-- **`hexact` for the twisted no-chain class map** (tex 3917–3918): a cocycle of the fibre global
complex with zero twisted class is a coboundary. Kind: PROVED (from the comparison). -/
theorem ncFibCls_exactχ [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s]
    (hT : NcTorsion N s) (c : (ncFibreData N s).G.X 1)
    (_hc : (ncFibreData N s).G.d 1 2 rfl c = 0) (h0 : ncFibClsχ N s c = 0) :
    ∃ g : (ncFibreData N s).G.X 0, (ncFibreData N s).G.d 0 1 rfl g = c := by
  let _ := (fib0 s).toAlgebra
  obtain ⟨m, hm, hmc⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  obtain ⟨t, rfl⟩ := hT m hm
  set y : famM0 N s s := (CoefMod.equiv (Acoef s) (N.alphaF s s) _ ((1 : Acoef s) ⊗ₜ t) :
    Mcoef C.K (N.S₀ s) _ s (N.alphaF s s))
  have hy : ncFibPt N s y =
      torsInclS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s t := by
    change torsInclS (Set.Subset.refl (N.S₀ s)) _ s (fibT _ s (N.alphaF s s)
      (CoefMod.equiv (Acoef s) (N.alphaF s s) _ ((1 : Acoef s) ⊗ₜ t))) = _
    rw [fibT_tmul, map_one, val_one_nsmul]
  refine ⟨(1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
    (const0 y : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 0), ?_⟩
  have hd := ncFibCochain1_d_const0χ N s y
  rw [hy] at hd
  have key : ncFibCochain1 N s (c - (ncFibreData N s).G.d 0 1 rfl
      ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
        (const0 y : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 0))) = 0 := by
    rw [map_sub, hd]
    exact sub_eq_zero.2 hmc.symm
  exact (sub_eq_zero.1 (ncFibreCochainInjective N s _ key)).symm

end ZInQ.Contrib.OneProof.R10Stages
