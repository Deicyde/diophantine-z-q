import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPMain

/-!
# Rank 10, no-chain `b′`: `noChainBPrime`

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342), at a no-chain presentation `N` of the
address `0` and the stage `s = n + 1`, with the Kummer support `S = {v ∣ 2N} ⊆ S₀(s)`.

* `bL0_res`, `bL0_ι` (PROVED): `b′_L ∘ res = res ∘ b′_G` and `b′_L ∘ ι = ι ∘ b′_U`;
* **`noChainBPrime`** (definition): `selCx movDpFull → selCx (fibData (no-chain stage data))`,
  assembled by `StageSupport.selHom`;
* **`noChainBPrime_bijective`** (PROVED): it is bijective in every degree;
* **`noChainBPrime_quasiIso`** (PROVED): it is a quasi-isomorphism.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom GHom.toCC)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (fib0_algebraMap fib0_t bcSl_square)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (sumJoin piBcInv piBcEquiv piBcEquiv_piBcInv
  gLamQI_one_of_bijective quasiIso_of_gLamQI_one)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev fibAlg0

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 Ψ)
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hS : S ⊆ N.S₀ (n + 1)) [Fintype (Places C.K (N.S₀ (n + 1)))]

/-- **`b′_L ∘ res = res ∘ b′_G`.** PROVED. -/
theorem bL0_res (i : ℤ) (a : (MdD0 N hFull n hS).G.X i) :
    (bL0 N hFull n hS).f i i rfl ((MdD0 N hFull n hS).res.f i i rfl a) =
      (StD0 N n).res.f i i rfl ((bG0 N hFull n hS).f i i rfl a) := by
  let _ : DecidableEq (StIdx0 N n) := Classical.decEq _
  apply (piBcEquiv (Rz (n + 1)) (CL0 N n) i).injective
  refine (piBcEquiv_piBcInv (Rz (n + 1)) (CL0 N n) i _).trans ?_
  refine Eq.trans ?_ (piBcEquiv_bcHom_piLift (Rz (n + 1)) (CL0 N n) _ i _).symm
  funext w
  rcases w with v₀ | ⟨⟨⟩, _⟩
  by_cases h : v₀.1 ∈ S
  · exact (bLw0_inl_pos N hFull n hS v₀ h i _).trans (bLoc0_res N hFull n hS v₀.1 i a)
  · exact (bLw0_inl_neg N hFull n hS v₀ h i _).trans (bLoc0_res N hFull n hS v₀.1 i a)

variable (hPk : placesTwoN C.K ℓ ⊆ S)

/-- **`b′_L ∘ ι = ι ∘ b′_U`.** PROVED. -/
theorem bL0_ι (i : ℤ) (u : (MdD0 N hFull n hS).U.X i) :
    (bL0 N hFull n hS).f i i rfl ((MdD0 N hFull n hS).ι.f i i rfl u) =
      (StD0 N n).ι.f i i rfl ((bU0 N hFull n hS hPk).f i i rfl u) := by
  let _ : DecidableEq (StIdx0 N n) := Classical.decEq _
  have hU : piBcEquiv (Rz (n + 1)) (CU0 N n) i ((bU0 N hFull n hS hPk).f i i rfl u) =
      (piLift (bUw0 N hFull n hS hPk)).f i i rfl
        ((sumJoin (AU0 hFull n) (BL0 N n hS)).f i i rfl u) :=
    piBcEquiv_piBcInv (Rz (n + 1)) (CU0 N n) i _
  apply (piBcEquiv (Rz (n + 1)) (CL0 N n) i).injective
  refine (piBcEquiv_piBcInv (Rz (n + 1)) (CL0 N n) i _).trans ?_
  refine Eq.trans ?_ (piBcEquiv_bcHom_piMap (Rz (n + 1)) (CL0 N n) _ i _).symm
  rw [hU]
  funext w
  rcases w with v₀ | ⟨⟨⟩, _⟩
  by_cases h : v₀.1 ∈ S
  · refine (bLw0_inl_pos N hFull n hS v₀ h i _).trans ?_
    refine (bLoc0_oldΔ N hFull n hS ⟨v₀.1, h⟩ i _).trans ?_
    refine Eq.trans ?_
      (congrArg _ (bUw0_inl_pos N hFull n hS hPk v₀ h i _).symm)
    exact (bcSl_square (algebraMap ℤ_[2] (StageRing (n + 1))) (fib0_algebraMap (n + 1))
      (fib0_t (n + 1)) _ _ _ _ ((oldCondMap0 N hFull n hS v₀).hι i) _).symm
  · refine (bLw0_inl_neg N hFull n hS v₀ h i _).trans ?_
    refine Eq.trans ?_
      (congrArg _ (bUw0_inl_neg N hFull n hS hPk v₀ h i _).symm)
    refine Eq.trans ?_ (bcHom_condCast_i (Rz (n + 1))
      (famCond0_full N n v₀ fun hP => h (hPk hP)) i _).symm
    exact (bcHom_id_apply (Rz (n + 1)) _ i _).symm

/-- **The no-chain `b′`** `selCx movDpFull → selCx (fibData (no-chain stage data))`
(tex 5315–5342). Definition. -/
def noChainBPrime : GHom (selCx (MdD0 N hFull n hS)) (selCx (StD0 N n)) :=
  StageSupport.selHom (bG0 N hFull n hS) (bU0 N hFull n hS hPk) (bL0 N hFull n hS)
    (fun i a => bL0_res N hFull n hS i a) (fun i u => bL0_ι N hFull n hS hPk i u)

/-- **`b′` is bijective in every degree** (at `S = {v ∣ 2N}`). PROVED. -/
theorem noChainBPrime_bijective (hSPk : S ⊆ placesTwoN C.K ℓ) (i : ℤ) :
    Function.Bijective ((noChainBPrime N hFull n hS hPk).f i i rfl) := by
  have hG := ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota.coefNInv_bijective (Rz (n + 1))
    (fibE0 N hFull n hS) (fibE0_smul N hFull n hS) i
  have hU := bU0_bijective N hFull n hS hPk hSPk i
  have hL := bL0_bijective N hFull n hS (i - 1)
  have e : ⇑((noChainBPrime N hFull n hS hPk).f i i rfl) =
      Prod.map ((bG0 N hFull n hS).f i i rfl)
        (Prod.map ((bU0 N hFull n hS hPk).f i i rfl) ((bL0 N hFull n hS).f (i - 1) (i - 1) rfl)) :=
    rfl
  rw [e]
  exact hG.prodMap (hU.prodMap hL)

/-- **`b′` is a quasi-isomorphism** (at `S = {v ∣ 2N}`). PROVED. -/
theorem noChainBPrime_quasiIso (hSPk : S ⊆ placesTwoN C.K ℓ) :
    QuasiIso (GHom.toCC (noChainBPrime N hFull n hS hPk)) :=
  quasiIso_of_gLamQI_one _
    (gLamQI_one_of_bijective _ (noChainBPrime_bijective N hFull n hS hPk hSPk))

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP
