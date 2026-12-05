import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Coef
import ZInQKernel.Contrib.OneProof.R10Stages.FibPhiP

/-!
# Rank 10, `b′` at `P₀`: the chain-stage fibre-cochain identity

Manuscript `diophantine_zq.tex`, the fibre class of the Kummer cycle (tex 3912–3918), at a staged
presentation `P` of the address `0`, stage `s = t + 1`. The P-level analogue of the no-chain BPK's
`fibPhi_fibE0` / `ncFibCochain1_eq_fibPhi`, stated over the shared coefficient identification
`fibEP` (`BP0Coef`) and the chain reading `fibPhiP` (`R10Stages/FibPhiP`); neither is redefined.

* `ptMap_trans` (PROVED): reading points along two support inclusions is reading along one;
* **`fibPt_stageTensorEquivP`** (PROVED): the stage fibre map on `1 ⊗ l` is the point `l`;
* **`fibPhiP_fibEP`** (PROVED): `fibPhiP ∘ fibEP (1 ⊗ ·) = fibPt` on `M_s`;
* **`fibCochain1_eq_fibPhiP`** (PROVED): the fibre class cochain `fibCochain1 z (g)` is `fibPhiP` of
  the value at `g` of `coefN fibEP z`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev levTop continuousSMul_lev)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (coefN coefN_tmul)
open ZInQ.Contrib.OneProof.R10Stages.ChainP0 (ptLP fibPhiP fibPhiP_equiv fibPhiP_smul)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (fibAlg0)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev fibAlg0

/-- **Reading points along two support inclusions is reading along their composite.** PROVED. -/
theorem ptMap_trans {K : Type} [Field K] [NumberField K] {S₀ S₁ S₂ : Set (HeightOneSpectrum (𝓞 K))}
    (h₁ : S₀ ⊆ S₁) (h₂ : S₁ ⊆ S₂) (W : WeierstrassCurve K) (P : PtS K S₀ W) :
    ptMap h₂ W (ptMap h₁ W P) = ptMap (h₁.trans h₂) W P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg (ptMap h₂ W) (map_zero (ptMap h₁ W))).trans
      ((map_zero (ptMap h₂ W)).trans (map_zero (ptMap (h₁.trans h₂) W)).symm)
  · change WeierstrassCurve.Affine.Point.map (ksIncl h₂)
        (WeierstrassCurve.Affine.Point.map (ksIncl h₁)
          (WeierstrassCurve.Affine.Point.some x y hxy)) =
      WeierstrassCurve.Affine.Point.map (ksIncl (h₁.trans h₂))
        (WeierstrassCurve.Affine.Point.some x y hxy)
    rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.map_some]
    have e : ∀ z : KS K S₀, ksIncl h₂ (ksIncl h₁ z) = ksIncl (h₁.trans h₂) z := fun z => by
      unfold ksIncl
      exact Subtype.ext ((IntermediateField.coe_inclusion _ _).trans
        ((IntermediateField.coe_inclusion _ z).trans (IntermediateField.coe_inclusion _ z).symm))
    exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨e x, e y⟩

section Fib

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam x Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (t : ℕ)
  (hPkS₀ : P.Pk ⊆ P.S₀ (t + 1))

/-- **The stage fibre map on `1 ⊗ l`** is the point `l`, read along `Pk ⊆ S₀ ⊆ S`. PROVED. -/
theorem fibPt_stageTensorEquivP (l : Lev C.K P.Pk ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    fibPt P (t + 1) (stageTensorEquivP P hFull (t + 1) ((1 : StageRing (t + 1)) ⊗ₜ[ℤ] l)) =
      ptLP (hPkS₀.trans (P.hS (t + 1))) t l := by
  change torsInclS (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1)
      (fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (P.alphaF (t + 1) (t + 1))
        (ZInQ.Contrib.OneProof.Ms7Mx.E4.famMk P (t + 1)
          (ZInQ.Manuscript.RC.Limits.stageEquiv (t + 1) 1 ⊗ₜ[ℤ]
            ZInQ.Contrib.OneProof.Ms7Mx.E4.stageTors P hFull (t + 1) l))) = _
  rw [map_one]
  change torsInclS (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1)
      (fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (P.alphaF (t + 1) (t + 1))
        (ZInQ.Manuscript.RC.KummerMaps.oneTmul _ (P.alphaF (t + 1) (t + 1)) _
          (ZInQ.Contrib.OneProof.Ms7Mx.E4.stageTors P hFull (t + 1) l))) = _
  rw [fibT_oneTmul, torsInclS_apply]
  have e : ((ZInQ.Contrib.OneProof.Ms7Mx.E4.stageTors P hFull (t + 1) l :
      TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) :
      PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K)) =
      ptMap hPkS₀ ((Ecurve ℓ).baseChange C.K) (l : PtS C.K P.Pk ((Ecurve ℓ).baseChange C.K)) :=
    ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.coe_tauS_eq _ (2 ^ (t + 1)) hPkS₀
      (hFull (t + 1)) ((P.full (t + 1)).full (t + 1)) l
  rw [e, ptMap_trans]

variable [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The coefficient identification read in `E(K_S)` is the fibre map of `M_s`.** PROVED. -/
theorem fibPhiP_fibEP (m : famM P (t + 1) (t + 1)) :
    fibPhiP (hPkS₀.trans (P.hS (t + 1))) t
        (show LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (t + 1) from
          fibEP P hFull (t + 1) (hPkS₀.trans (P.hS (t + 1))) (1 ⊗ₜ m)) =
      fibPt P (t + 1) m := by
  obtain ⟨z, rfl⟩ := (stageTensorEquivP P hFull (t + 1)).surjective m
  induction z using TensorProduct.inductionOn with
  | tmul a l =>
    have e1 : fibEP P hFull (t + 1) (hPkS₀.trans (P.hS (t + 1)))
        (1 ⊗ₜ stageTensorEquivP P hFull (t + 1) (a ⊗ₜ[ℤ] l)) =
        CoefMod.equiv (Rz (t + 1)) 1 _ ((1 * fib0 (t + 1) a) ⊗ₜ[ℤ] l) :=
      ZInQ.Contrib.OneProof.Ms3StageInverse.D3G.fibreLevEquivG_tmul (t + 1)
        (stageTensorEquivP P hFull (t + 1)) 1 a l
    have e2 : a ⊗ₜ[ℤ] l = a • ((1 : StageRing (t + 1)) ⊗ₜ[ℤ] l) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change fibPhiP (hPkS₀.trans (P.hS (t + 1))) t (fibEP P hFull (t + 1)
      (hPkS₀.trans (P.hS (t + 1))) (1 ⊗ₜ stageTensorEquivP P hFull (t + 1) (a ⊗ₜ[ℤ] l))) = _
    rw [e1, fibPhiP_equiv, one_mul, nu_fib0, e2, map_smul, fibPt_smul,
      fibPt_stageTensorEquivP P hFull t hPkS₀]
  | add z z' hz hz' =>
    rw [map_add, TensorProduct.tmul_add, map_add, map_add, ← hz, ← hz']
    exact map_add (fibPhiP (hPkS₀.trans (P.hS (t + 1))) t) _ _

/-- **The fibre class cochain through the coefficient identification** (the chain-stage
fibre-cochain identity): `fibCochain1 z (g)` is `fibPhiP` of the value at `g` of `coefN fibEP z`.
The P-level analogue of the no-chain `ncFibCochain1_eq_fibPhi`. PROVED. -/
theorem fibCochain1_eq_fibPhiP (hh : Fam.h x = 1)
    (z : (ZInQ.Contrib.OneProof.MsHeegnerStages.bcCx (Rz (t + 1))
      (natCx (contCochains (StageRing (t + 1)) (GKS C.K (P.S (t + 1)))
        (famM P (t + 1) (t + 1))))).X 1)
    (g : GKS C.K (P.S (t + 1))) :
    fibCochain1 P (t + 1) z g = fibPhiP (hPkS₀.trans (P.hS (t + 1))) t
      (show LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (t + 1) from
        cfun (k := Rz (t + 1)) (G := GKS C.K (P.S (t + 1)))
          (M := InflMod (hPkS₀.trans (P.hS (t + 1)))
            (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (t + 1))) (n := 1)
          ((coefN (Rz (t + 1)) (fibEP P hFull (t + 1) (hPkS₀.trans (P.hS (t + 1))))
            (fibEP_smul P hFull (t + 1) (hPkS₀.trans (P.hS (t + 1))) hh)).f 1 1 rfl z)
          (fun _ => g)) := by
  induction z using TensorProduct.inductionOn with
  | tmul b c =>
    erw [fibCochain1_tmul, coefN_tmul]
    change _ = fibPhiP (hPkS₀.trans (P.hS (t + 1))) t
      (b • fibEP P hFull (t + 1) (hPkS₀.trans (P.hS (t + 1))) (1 ⊗ₜ cfun c (fun _ => g)))
    exact ((fibPhiP_smul _ t b _).trans
      (congrArg (fun Q => (nu (t + 1) b).val • Q) (fibPhiP_fibEP P hFull t hPkS₀ _))).symm
  | add z z' hz hz' =>
    erw [map_add, Pi.add_apply, hz, hz', map_add]
    exact (map_add (fibPhiP (hPkS₀.trans (P.hS (t + 1))) t) _ _).symm

end Fib

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
