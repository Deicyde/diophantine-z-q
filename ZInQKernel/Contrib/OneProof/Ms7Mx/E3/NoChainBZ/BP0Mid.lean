import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.ResTower
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Pl
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Cond

/-!
# Rank 10, b′ at `P₀`: the middle map `bpMid` (components)

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342), with the unramified condition at the places
of the chain (tex 3470–3498), at a staged presentation `P` of the address `0` and the stage
`s = n + 1`, on the fibre `t = 0`. The model, D1's support change `Pk ⊆ S₀(s) ⊆ S(s)` with
coefficients `T/2^s`, maps to the fibre of the intermediate stage data place by place through the
coefficient identification `fibEP` (`ℤ/2^s ⊗ M_s ≅ T/2^s`):

* on the global cochains (`G_{K,S(s)}`), at every place of `S(s)` (decomposition groups), and on the
  unramified cochains at the places of the chain (`Gal(K_w^ur/K_w)`): the inverse of `fibEP` on
  cochains, bijective in every degree.

Kinds: definitions and PROVED. Curve: hard-wired (E_ℓ).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev levTop continuousSMul_lev)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (coefNInv coefNInv_bijective)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (fibAlg0)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (piProj oldCondMap coefModTLoc fib0_algebraMap fib0_t family_h_zero)
open ZInQ.Contrib.OneProof.Ms3StageInverse (gcomp)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (sumJoin sumJoin_bijective piBcInv
  piBcInv_bijective piLift_bijective_of_equiv' coefN coefN_tmul coefNInv_eq_of coefN_coefNInv
  piBcEquiv piBcEquiv_piBcInv)
open ZInQ.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy (midΔg plSrc)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.ResTower (resEquiv inflTowerEquiv
  inflTowerEquiv_smul)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev fibAlg0 TopRep.distribMulAction
  TopRep.smulCommClass discreteTopology_Rz finite_Rz injective_Rz

/-! ### The unramified factorizations -/

section Ur

variable {K : Type} [Field K] [NumberField K]

/-- **The unramified factorizations through two supports agree after the inflation.** PROVED. -/
theorem urFactor_inflMap {S₁ S₂ T₁ T₂ : Set (HeightOneSpectrum (𝓞 K))} (h : S₁ ⊆ S₂)
    (v : HeightOneSpectrum (𝓞 K)) (hv₁ : v ∈ T₁) (hv₂ : v ∈ T₂) (h₁ : v ∉ S₁) (h₂ : v ∉ S₂)
    (γ : GUr K v) :
    urFactor K (newPlace (⟨v, hv₁⟩ : Places K T₁) h₁) γ =
      inflMap K h (urFactor K (newPlace (⟨v, hv₂⟩ : Places K T₂) h₂) γ) := by
  obtain ⟨g, rfl⟩ := urRes_surjective K v γ
  exact (urFactor_spec K (newPlace (⟨v, hv₁⟩ : Places K T₁) h₁) g).symm.trans
    ((locMap_compat K h v g).symm.trans
      (congrArg (inflMap K h) (urFactor_spec K (newPlace (⟨v, hv₂⟩ : Places K T₂) h₂) g)))

end Ur

/-! ### The components -/

section Mid

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam 0 Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (h₁ : P.Pk ⊆ P.S₀ (n + 1))

omit [(Ecurve ℓ).IsElliptic] in
/-- `h_0 = 1`. PROVED. -/
theorem hh0 : Fam.h (0 : Addr Fam.b) = 1 := ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam

/-- The model coefficients `T/2^s` over `G_{K,S(s)}`, after `Pk ⊆ S₀(s) ⊆ S(s)`. Abbreviation. -/
abbrev LevG : Type :=
  InflMod (P.hS (n + 1)) (InflMod h₁ (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)))

omit [(Ecurve ℓ).IsElliptic] in
/-- The scalar action on the model coefficients is continuous (discrete). PROVED. -/
theorem levG_continuousConstSMul : ContinuousConstSMul (Rz (n + 1)) (LevG P n h₁) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- The global action on the stage coefficients commutes with the stage ring. PROVED. -/
theorem famMglob_smulComm : SMulCommClass (GKS C.K (P.S (n + 1))) (StageRing (n + 1))
    (famM P (n + 1) (n + 1)) :=
  ⟨fun g r m => smul_comm (inflMap C.K (P.hS (n + 1)) g) r
    (@id (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
      (P.alphaF (n + 1) (n + 1))) m)⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- The decomposition group action on the stage coefficients commutes with the stage ring.
PROVED. -/
theorem famMloc_smulComm (w : Places C.K (P.S (n + 1))) :
    SMulCommClass (Gloc C.K w.1) (StageRing (n + 1))
      (ResMod (locMap C.K (P.S (n + 1)) w.1) (famM P (n + 1) (n + 1))) :=
  ⟨fun g r m => smul_comm (inflMap C.K (P.hS (n + 1)) (locMap C.K (P.S (n + 1)) w.1 g)) r
    (@id (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
      (P.alphaF (n + 1) (n + 1))) m)⟩

attribute [local instance] levG_continuousConstSMul famMglob_smulComm famMloc_smulComm

/-- The single to the twice-inflated model coefficients (`ResTower`). Abbreviation. -/
abbrev levGEquiv : InflMod (h₁.trans (P.hS (n + 1)))
    (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)) ≃ₗ[Rz (n + 1)] LevG P n h₁ :=
  inflTowerEquiv h₁ (P.hS (n + 1)) (Rz (n + 1)) (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))

/-- The coefficient identification at `P` onto the twice-inflated model coefficients. -/
abbrev fibEG : Rz (n + 1) ⊗[StageRing (n + 1)] famM P (n + 1) (n + 1) ≃ₗ[Rz (n + 1)]
    LevG P n h₁ :=
  (fibEP P hFull (n + 1) (h₁.trans (P.hS (n + 1)))).trans (levGEquiv P n h₁)

omit [(Ecurve ℓ).IsElliptic] in
/-- The action on the singly inflated model coefficients, unfolded. PROVED (definitional). -/
theorem levI_smul_def (g : GKS C.K (P.S (n + 1)))
    (z : InflMod (h₁.trans (P.hS (n + 1))) (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))) :
    @Eq (InflMod (h₁.trans (P.hS (n + 1))) (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)))
      (g • z) (inflMap C.K (h₁.trans (P.hS (n + 1))) g •
        @id (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)) z) := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- The action on the twice inflated model coefficients, unfolded. PROVED (definitional). -/
theorem levG_smul_def (g : GKS C.K (P.S (n + 1))) (z : LevG P n h₁) :
    @Eq (LevG P n h₁) (g • z) (inflMap C.K h₁ (inflMap C.K (P.hS (n + 1)) g) •
      @id (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)) z) := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- The local action on the twice inflated model coefficients, unfolded. PROVED (definitional). -/
theorem levGloc_smul_def (w : Places C.K (P.S (n + 1))) (g : Gloc C.K w.1)
    (z : ResMod (locMap C.K (P.S (n + 1)) w.1) (LevG P n h₁)) :
    @Eq (ResMod (locMap C.K (P.S (n + 1)) w.1) (LevG P n h₁)) (g • z)
      (inflMap C.K h₁ (inflMap C.K (P.hS (n + 1)) (locMap C.K (P.S (n + 1)) w.1 g)) •
        @id (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)) z) := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- The global action on the stage coefficients, unfolded. PROVED (definitional). -/
theorem famM_smul_def (g : GKS C.K (P.S (n + 1))) (m : famM P (n + 1) (n + 1)) :
    @Eq (famM P (n + 1) (n + 1)) (g • m) (inflMap C.K (P.hS (n + 1)) g •
      @id (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
        (P.alphaF (n + 1) (n + 1))) m) := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- The local action on the stage coefficients, unfolded. PROVED (definitional). -/
theorem famMloc_smul_def (w : Places C.K (P.S (n + 1))) (g : Gloc C.K w.1)
    (m : ResMod (locMap C.K (P.S (n + 1)) w.1) (famM P (n + 1) (n + 1))) :
    @Eq (ResMod (locMap C.K (P.S (n + 1)) w.1) (famM P (n + 1) (n + 1))) (g • m)
      (inflMap C.K (P.hS (n + 1)) (locMap C.K (P.S (n + 1)) w.1 g) •
        @id (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
          (P.alphaF (n + 1) (n + 1))) m) := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- `levGEquiv` is `G_{K,S(s)}`-equivariant. PROVED. -/
theorem levGEquiv_smul (g : GKS C.K (P.S (n + 1)))
    (z : InflMod (h₁.trans (P.hS (n + 1))) (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))) :
    levGEquiv P n h₁ (g • z) = g • levGEquiv P n h₁ z :=
  inflTowerEquiv_smul h₁ (P.hS (n + 1)) (Rz (n + 1)) _ g z

/-- **`fibEG` is `G_{K,S(s)}`-equivariant.** PROVED. -/
theorem fibEG_smul (g : GKS C.K (P.S (n + 1))) (m : famM P (n + 1) (n + 1)) :
    fibEG P hFull n h₁ (1 ⊗ₜ (g • m)) = g • fibEG P hFull n h₁ (1 ⊗ₜ m) :=
  (congrArg (levGEquiv P n h₁)
    (fibEP_smul P hFull (n + 1) (h₁.trans (P.hS (n + 1))) (hh0 (Fam := Fam)) g m)).trans
    (levGEquiv_smul P n h₁ g _)

/-- The coefficient identification at a place `w`, between the restricted modules. Definition. -/
def eLoc (w : Places C.K (P.S (n + 1))) :
    Rz (n + 1) ⊗[StageRing (n + 1)] ResMod (locMap C.K (P.S (n + 1)) w.1) (famM P (n + 1) (n + 1))
      ≃ₗ[Rz (n + 1)] ResMod (locMap C.K (P.S (n + 1)) w.1) (LevG P n h₁) :=
  (LinearEquiv.baseChange (StageRing (n + 1)) (Rz (n + 1)) _ _
    (resEquiv (locMap C.K (P.S (n + 1)) w.1) (StageRing (n + 1)) (famM P (n + 1) (n + 1)))).trans
    ((fibEG P hFull n h₁).trans
      (resEquiv (locMap C.K (P.S (n + 1)) w.1) (Rz (n + 1)) (LevG P n h₁)).symm)

/-- **`eLoc` is equivariant for the decomposition group.** PROVED. -/
theorem eLoc_smul (w : Places C.K (P.S (n + 1))) (g : Gloc C.K w.1)
    (m : ResMod (locMap C.K (P.S (n + 1)) w.1) (famM P (n + 1) (n + 1))) :
    eLoc P hFull n h₁ w (1 ⊗ₜ (g • m)) = g • eLoc P hFull n h₁ w (1 ⊗ₜ m) := by
  have h := fibEG_smul P hFull n h₁ (locMap C.K (P.S (n + 1)) w.1 g)
    (resEquiv (locMap C.K (P.S (n + 1)) w.1) (StageRing (n + 1)) (famM P (n + 1) (n + 1)) m)
  rw [famM_smul_def, levG_smul_def] at h
  rw [eLoc, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    famMloc_smul_def P n w g m, levGloc_smul_def P n h₁ w g]
  exact congrArg (resEquiv (locMap C.K (P.S (n + 1)) w.1) (Rz (n + 1)) (LevG P n h₁)).symm h

/-- **`bpMid` on the global cochains.** Definition. -/
def bG : GHom (natCx (contCochains (Rz (n + 1)) (GKS C.K (P.S (n + 1))) (LevG P n h₁)))
    (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
      (famM P (n + 1) (n + 1))))) :=
  coefNInv (Rz (n + 1)) (fibEG P hFull n h₁) (fibEG_smul P hFull n h₁)

theorem bG_bijective (i : ℤ) : Function.Bijective ((bG P hFull n h₁).f i i rfl) :=
  coefNInv_bijective (Rz (n + 1)) (fibEG P hFull n h₁) (fibEG_smul P hFull n h₁) i

/-- **`bpMid` at a place `w` of `S(s)`.** Definition. -/
def bLoc (w : Places C.K (P.S (n + 1))) :
    GHom (natCx (contCochains (Rz (n + 1)) (Gloc C.K w.1)
        (ResMod (locMap C.K (P.S (n + 1)) w.1) (LevG P n h₁))))
      (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (Gloc C.K w.1)
        (ResMod (locMap C.K (P.S (n + 1)) w.1) (famM P (n + 1) (n + 1)))))) :=
  coefNInv (Rz (n + 1)) (eLoc P hFull n h₁ w) (eLoc_smul P hFull n h₁ w)

theorem bLoc_bijective (w : Places C.K (P.S (n + 1))) (i : ℤ) :
    Function.Bijective ((bLoc P hFull n h₁ w).f i i rfl) :=
  coefNInv_bijective (Rz (n + 1)) (eLoc P hFull n h₁ w) (eLoc_smul P hFull n h₁ w) i

/-! ### The places of the chain -/

/-- The new place of `S(s)` over `S₀(s)` at a place of the chain. Abbreviation. -/
abbrev qpl (j : P.ι × Bool) : NewPlaces C.K (P.S₀ (n + 1)) (P.S (n + 1)) :=
  newPlace (P.place (n + 1) j) (P.hwp (n + 1) j)

/-- The model's unramified representation at a place of the chain (D1's form). Abbreviation. -/
abbrev LevUr (j : P.ι × Bool) : Type :=
  ResMod (urFactor C.K (qpl P n j)) (InflMod h₁ (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)))

omit [(Ecurve ℓ).IsElliptic] in
/-- The unramified action on the stage representation, unfolded. PROVED (definitional). -/
theorem famX_smul_def (j : P.ι × Bool) (γ : GUr C.K (qpl P n j).1) (m : (famX P (n + 1) (n + 1) j).V) :
    @Eq (famX P (n + 1) (n + 1) j).V (γ • m) (urFactor C.K (qpl P n j) γ •
      @id (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
        (P.alphaF (n + 1) (n + 1))) m) := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- The unramified action on the model, unfolded. PROVED (definitional). -/
theorem levUr_smul_def (j : P.ι × Bool) (γ : GUr C.K (qpl P n j).1) (z : LevUr P n h₁ j) :
    @Eq (LevUr P n h₁ j) (γ • z) (inflMap C.K h₁ (urFactor C.K (qpl P n j) γ) •
      @id (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)) z) := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- The unramified action on the stage representation commutes with the stage ring. PROVED. -/
theorem famX_smulComm (j : P.ι × Bool) :
    SMulCommClass (GUr C.K (qpl P n j).1) (StageRing (n + 1)) (famX P (n + 1) (n + 1) j).V :=
  ⟨fun γ r m => smul_comm (urFactor C.K (qpl P n j) γ) r
    (@id (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
      (P.alphaF (n + 1) (n + 1))) m)⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- The model's unramified representations are discrete modules. PROVED. -/
theorem levUr_continuousSMul (j : P.ι × Bool) :
    ContinuousSMul (GUr C.K (qpl P n j).1) (LevUr P n h₁ j) :=
  instContinuousSMulResMod _ _

omit [(Ecurve ℓ).IsElliptic] in
/-- The scalar action on the model's unramified representations is continuous (discrete). PROVED. -/
theorem levUr_continuousConstSMul (j : P.ι × Bool) :
    ContinuousConstSMul (Rz (n + 1)) (LevUr P n h₁ j) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

attribute [local instance] famX_smulComm levUr_continuousSMul levUr_continuousConstSMul

/-- The stage representation at a place of the chain is the stage coefficients. Definition. -/
def famXEquiv (j : P.ι × Bool) :
    (famX P (n + 1) (n + 1) j).V ≃ₗ[StageRing (n + 1)] famM P (n + 1) (n + 1) where
  toFun z := z
  invFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- `famXEquiv` carries the unramified action to the decomposition group action. PROVED. -/
theorem famXEquiv_smul (j : P.ι × Bool) (g : Gloc C.K (qpl P n j).1)
    (m : (famX P (n + 1) (n + 1) j).V) :
    famXEquiv P n j (urRes C.K (qpl P n j).1 g • m) =
      locMap C.K (P.S (n + 1)) (qpl P n j).1 g • famXEquiv P n j m := by
  rw [famX_smul_def P n j, ← urFactor_spec C.K (qpl P n j) g,
    famM_smul_def P n (locMap C.K (P.S (n + 1)) (qpl P n j).1 g),
    locMap_compat C.K (P.hS (n + 1))]
  rfl

/-- The single to the unramified model coefficients at a place of the chain. Definition. -/
def urChain (j : P.ι × Bool) :
    InflMod (h₁.trans (P.hS (n + 1))) (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))
      ≃ₗ[Rz (n + 1)] LevUr P n h₁ j :=
  (resEquiv (inflMap C.K (h₁.trans (P.hS (n + 1)))) (Rz (n + 1))
    (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))).trans
    ((resEquiv (inflMap C.K h₁) (Rz (n + 1))
      (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))).symm.trans
      (resEquiv (urFactor C.K (qpl P n j)) (Rz (n + 1))
        (InflMod h₁ (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)))).symm)

/-- The coefficient identification at a place of the chain. Definition. -/
def ePl (j : P.ι × Bool) :
    Rz (n + 1) ⊗[StageRing (n + 1)] (famX P (n + 1) (n + 1) j).V ≃ₗ[Rz (n + 1)] LevUr P n h₁ j :=
  (LinearEquiv.baseChange (StageRing (n + 1)) (Rz (n + 1)) _ _ (famXEquiv P n j)).trans
    ((fibEP P hFull (n + 1) (h₁.trans (P.hS (n + 1)))).trans (urChain P n h₁ j))

/-- `ePl` on pure tensors. PROVED. -/
theorem ePl_apply (j : P.ι × Bool) (x : (famX P (n + 1) (n + 1) j).V) :
    ePl P hFull n h₁ j (1 ⊗ₜ x) =
      urChain P n h₁ j (fibEP P hFull (n + 1) (h₁.trans (P.hS (n + 1))) (1 ⊗ₜ famXEquiv P n j x)) := by
  rw [ePl, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]

omit [(Ecurve ℓ).IsElliptic] in
/-- `urChain` carries the decomposition group action to the unramified action. PROVED. -/
theorem urChain_smul (j : P.ι × Bool) (g : Gloc C.K (qpl P n j).1)
    (y : InflMod (h₁.trans (P.hS (n + 1))) (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))) :
    urChain P n h₁ j (locMap C.K (P.S (n + 1)) (qpl P n j).1 g • y) =
      urRes C.K (qpl P n j).1 g • urChain P n h₁ j y := by
  rw [levI_smul_def, levUr_smul_def, ← urFactor_spec C.K (qpl P n j) g, locMap_compat,
    locMap_compat]
  · rfl
  · exact h₁

/-- **`ePl` is `Gal(K_w^ur/K_w)`-equivariant.** PROVED. -/
theorem ePl_smul (j : P.ι × Bool) (γ : GUr C.K (qpl P n j).1) (m : (famX P (n + 1) (n + 1) j).V) :
    ePl P hFull n h₁ j (1 ⊗ₜ (γ • m)) = γ • ePl P hFull n h₁ j (1 ⊗ₜ m) := by
  obtain ⟨g, rfl⟩ := urRes_surjective C.K (qpl P n j).1 γ
  exact (ePl_apply P hFull n h₁ j _).trans
    ((congrArg (fun x => urChain P n h₁ j
        (fibEP P hFull (n + 1) (h₁.trans (P.hS (n + 1))) (1 ⊗ₜ x)))
      (famXEquiv_smul P n j g m)).trans
    ((congrArg (urChain P n h₁ j)
        (fibEP_smul P hFull (n + 1) (h₁.trans (P.hS (n + 1))) (hh0 (Fam := Fam))
          (locMap C.K (P.S (n + 1)) (qpl P n j).1 g) (famXEquiv P n j m))).trans
    ((urChain_smul P n h₁ j g _).trans
      (congrArg (urRes C.K (qpl P n j).1 g • ·) (ePl_apply P hFull n h₁ j m).symm))))

/-- **`bpMid` on the unramified cochains at a place of the chain.** Definition. -/
def bPl (j : P.ι × Bool) :
    GHom (MdMidUpl h₁ (k := Rz (n + 1)) (M := LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)) (qpl P n j))
      (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (GUr C.K (qpl P n j).1)
        (famX P (n + 1) (n + 1) j).V))) :=
  coefNInv (Rz (n + 1)) (ePl P hFull n h₁ j) (ePl_smul P hFull n h₁ j)

theorem bPl_bijective (j : P.ι × Bool) (i : ℤ) :
    Function.Bijective ((bPl P hFull n h₁ j).f i i rfl) :=
  coefNInv_bijective (Rz (n + 1)) (ePl P hFull n h₁ j) (ePl_smul P hFull n h₁ j) i

/-! ### The local complexes -/

/-- The places of the model: the old places `S₀(s)` and the new places `S(s) ∖ S₀(s)`. -/
abbrev MdIdx : Type := Places C.K (P.S₀ (n + 1)) ⊕ NewPlaces C.K (P.S₀ (n + 1)) (P.S (n + 1))

/-- The places of the stage: `S₀(s)` and the places of the chain. -/
abbrev StIdx : Type := Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)

/-- **The matching of the places** (tex 5315–5318). Definition. -/
def srcIdx : StIdx P n → MdIdx P n
  | .inl v₀ => .inl v₀
  | .inr j => .inr (qpl P n j)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The matching is a bijection** (for injective chain places; `S(s) = S₀(s) ∪ range pl`).
PROVED. -/
theorem srcIdx_bijective (hpl : Function.Injective P.pl) : Function.Bijective (srcIdx P n) := by
  refine ⟨?_, ?_⟩
  · rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Sum.inl.inj hab)
    · exact absurd hab Sum.inl_ne_inr
    · exact absurd hab.symm Sum.inl_ne_inr
    · exact congrArg Sum.inr (hpl (congrArg Subtype.val (Sum.inr.inj hab)))
  · rintro (v | ⟨q, hq, hq0⟩)
    · exact ⟨.inl v, rfl⟩
    · obtain ⟨j, rfl⟩ := hq.resolve_left hq0
      exact ⟨.inr j, rfl⟩

/-- The model's local complexes at the old places. -/
abbrev AL : Places C.K (P.S₀ (n + 1)) → GCx (Rz (n + 1)) := fun v =>
  localCx (Rz (n + 1)) (GKS C.K (P.S (n + 1))) (fun v : Places C.K (P.S₀ (n + 1)) => Gloc C.K v.1)
    (fun v => locMap C.K (P.S (n + 1)) v.1) (LevG P n h₁) v

/-- The model's local complexes at the new places. -/
abbrev BL : NewPlaces C.K (P.S₀ (n + 1)) (P.S (n + 1)) → GCx (Rz (n + 1)) := fun q =>
  natCx (contCochains (Rz (n + 1)) (Gloc C.K q.1)
    (ResMod (locMap C.K (P.S (n + 1)) q.1) (LevG P n h₁)))

/-- The stage's local complexes. -/
abbrev CL : StIdx P n → GCx (StageRing (n + 1)) := fun w =>
  localCx (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
    (presGv C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)))
    (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1))) (famM P (n + 1) (n + 1)) w

/-- **The components of `bpMid_L`.** Definition. -/
def bLw : (w : StIdx P n) →
    GHom (piCx (Sum.elim (AL P n h₁) (BL P n h₁))) (bcCx (Rz (n + 1)) (CL P n w))
  | .inl v₀ => gcomp (bLoc P hFull n h₁ ⟨v₀.1, Or.inl v₀.2⟩)
      (piProj (Sum.elim (AL P n h₁) (BL P n h₁)) (.inl v₀))
  | .inr j => gcomp (bLoc P hFull n h₁ (P.place (n + 1) j))
      (piProj (Sum.elim (AL P n h₁) (BL P n h₁)) (.inr (qpl P n j)))

variable [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι]

/-- **`bpMid_L`.** Definition. -/
def bL : GHom (prodCx (piCx (AL P n h₁)) (piCx (BL P n h₁))) (bcCx (Rz (n + 1)) (piCx (CL P n))) :=
  letI : DecidableEq (StIdx P n) := Classical.decEq _
  gcomp (piBcInv (Rz (n + 1)) (CL P n))
    (gcomp (piLift (bLw P hFull n h₁)) (sumJoin (AL P n h₁) (BL P n h₁)))

/-- **`bpMid_L` is bijective in every degree.** PROVED. -/
theorem bL_bijective (hpl : Function.Injective P.pl) (i : ℤ) :
    Function.Bijective ((bL P hFull n h₁).f i i rfl) := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  refine (piBcInv_bijective _ _ i).comp ((piLift_bijective_of_equiv' _
    (Equiv.ofBijective _ (srcIdx_bijective P n hpl)) i ?_).comp (sumJoin_bijective _ _ i))
  rintro (v₀ | j)
  · exact ⟨.inl v₀, rfl, _, bLoc_bijective P hFull n h₁ ⟨v₀.1, Or.inl v₀.2⟩ i, fun _ => rfl⟩
  · exact ⟨.inr (qpl P n j), rfl, _, bLoc_bijective P hFull n h₁ (P.place (n + 1) j) i,
      fun _ => rfl⟩

/-! ### The restriction square -/

omit [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] in
/-- The coefficient identification commutes with the restriction to a place. PROVED. -/
theorem bLoc_res' (w : Places C.K (P.S (n + 1))) (i : ℤ)
    (z : (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
      (famM P (n + 1) (n + 1))))).X i) :
    (bLoc P hFull n h₁ w).f i i rfl
        ((natHom (resCochains (k := Rz (n + 1)) (M := LevG P n h₁)
          (locMap C.K (P.S (n + 1)) w.1))).f i i rfl
          ((coefN (Rz (n + 1)) (fibEG P hFull n h₁) (fibEG_smul P hFull n h₁)).f i i rfl z)) =
      (bcHom (Rz (n + 1)) (natHom (resCochains (k := StageRing (n + 1))
        (M := famM P (n + 1) (n + 1)) (locMap C.K (P.S (n + 1)) w.1)))).f i i rfl z := by
  refine coefNInv_eq_of (Rz (n + 1)) _ _ i _ _ ?_
  cases i with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m =>
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      rw [ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.bcHom_tmul]
      refine (coefN_tmul (Rz (n + 1)) _ _ _ b _).trans ?_
      refine Eq.trans ?_ (congrArg _ (coefN_tmul (Rz (n + 1)) _ _ _ b c).symm)
      refine Eq.trans ?_ (LinearMap.map_smul _ b _).symm
      rfl
    | add x y hx hy =>
      have e1 := congrArg₂ (· + ·) hx hy
      simp only [← map_add] at e1
      convert e1 using 2 <;> exact map_add _ _ _

omit [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] in
/-- **`bpMid` commutes with the restriction to a place.** PROVED. -/
theorem bLoc_res (w : Places C.K (P.S (n + 1))) (i : ℤ)
    (a : (natCx (contCochains (Rz (n + 1)) (GKS C.K (P.S (n + 1))) (LevG P n h₁))).X i) :
    (bLoc P hFull n h₁ w).f i i rfl
        ((natHom (resCochains (k := Rz (n + 1)) (M := LevG P n h₁)
          (locMap C.K (P.S (n + 1)) w.1))).f i i rfl a) =
      (bcHom (Rz (n + 1)) (natHom (resCochains (k := StageRing (n + 1))
        (M := famM P (n + 1) (n + 1)) (locMap C.K (P.S (n + 1)) w.1)))).f i i rfl
        ((bG P hFull n h₁).f i i rfl a) := by
  conv_lhs => rw [← coefN_coefNInv (Rz (n + 1)) (fibEG P hFull n h₁) (fibEG_smul P hFull n h₁) i a]
  exact bLoc_res' P hFull n h₁ w i _

attribute [local instance] ZInQ.Contrib.OneProof.Ms3StageInverseD1.finite_levMod famX_injective

/-- The model: D1's support change `S₀(s) ⊆ S(s)` of the Kummer data (`MdMid`). -/
abbrev MdM : SelData (Rz (n + 1)) :=
  MdMid h₁ (P.hS (n + 1)) (ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerCondsMod
    ((Ecurve ℓ).baseChange C.K) hFull (n + 1))

/-- The intermediate stage data (`midΔg`, the source of the switch at the chain places). -/
abbrev StΔ :=
  midΔg C.K (P.S (n + 1)) (P.S₀ (n + 1)) (famConds P (n + 1) (n + 1)) (P.place (n + 1))
      (famX P (n + 1) (n + 1))
      (fun j => urId (P.hS (n + 1)) (StageRing (n + 1))
        (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1) (P.alphaF (n + 1) (n + 1)))
        (newPlace (P.place (n + 1) j) (P.hwp (n + 1) j)))
      (fun j => urId_compat (P.hS (n + 1)) (StageRing (n + 1))
        (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1) (P.alphaF (n + 1) (n + 1)))
        (P.place (n + 1) j) (P.hwp (n + 1) j))
abbrev StSel : SelData (StageRing (n + 1)) :=
  selData (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
    (presGv C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)))
    (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1))) (famM P (n + 1) (n + 1)) (StΔ P n)

/-- **`bpMid_L ∘ res = res ∘ bpMid_G`.** PROVED. -/
theorem bL_res (i : ℤ) (a : (MdM P hFull n h₁).G.X i) :
    (bL P hFull n h₁).f i i rfl ((MdM P hFull n h₁).res.f i i rfl a) =
      (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.fibData (StSel P n)).res.f i i rfl
        ((bG P hFull n h₁).f i i rfl a) := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  apply (piBcEquiv (Rz (n + 1)) (CL P n) i).injective
  refine (piBcEquiv_piBcInv (Rz (n + 1)) (CL P n) i _).trans ?_
  refine Eq.trans ?_ (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.piBcEquiv_bcHom_piLift
    (Rz (n + 1)) (CL P n) _ i _).symm
  funext w
  rcases w with v₀ | j
  · exact bLoc_res P hFull n h₁ ⟨v₀.1, Or.inl v₀.2⟩ i a
  · exact bLoc_res P hFull n h₁ (P.place (n + 1) j) i a

/-! ### The conditions -/

omit [(Ecurve ℓ).IsElliptic] [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] in
/-- D1's compatibility of the localizations along `S₀(s) ⊆ S(s)`. PROVED. -/
theorem hlocP (v : Places C.K (P.S₀ (n + 1))) (g : Gloc C.K v.1) :
    inflMap C.K (P.hS (n + 1)) (locMap C.K (P.S (n + 1)) v.1 g) = locMap C.K (P.S₀ (n + 1)) v.1 g :=
  locMap_compat C.K (P.hS (n + 1)) v.1 g

/-- The model's and the stage's condition complexes. -/
abbrev AU : Places C.K (P.S₀ (n + 1)) → GCx (Rz (n + 1)) := fun v₀ => (mdOld P hFull n h₁ v₀).U
abbrev BU : NewPlaces C.K (P.S₀ (n + 1)) (P.S (n + 1)) → GCx (Rz (n + 1)) := fun q =>
  MdMidUpl h₁ (k := Rz (n + 1)) (M := LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)) q
abbrev CU : StIdx P n → GCx (StageRing (n + 1)) := (StΔ P n).U

open scoped Classical in
/-- **`bpMid_U` at an old place**: main's Kummer map at `Pk`, `bLoc` through D1's transport off it. -/
def bUold (v₀ : Places C.K (P.S₀ (n + 1))) :
    GHom (AU P hFull n h₁ v₀) (bcCx (Rz (n + 1)) (CU P n (.inl v₀))) :=
  if hv : v₀.1 ∈ P.Pk then bUoldK P hFull n h₁ v₀ hv
  else bUoldF P hFull n h₁ (hlocP P n) v₀ hv (bLoc P hFull n h₁ ⟨v₀.1, Or.inl v₀.2⟩)

/-- **The components of `bpMid_U`.** Definition. -/
def bUw : (w : StIdx P n) →
    GHom (piCx (Sum.elim (AU P hFull n h₁) (BU P n h₁))) (bcCx (Rz (n + 1)) (CU P n w))
  | .inl v₀ => gcomp (bUold P hFull n h₁ v₀) (piProj (Sum.elim (AU P hFull n h₁) (BU P n h₁)) (.inl v₀))
  | .inr j => gcomp (bPl P hFull n h₁ j) (piProj (Sum.elim (AU P hFull n h₁) (BU P n h₁)) (.inr (qpl P n j)))

/-- **`bpMid_U`.** Definition. -/
def bU : GHom (MdM P hFull n h₁).U (bcCx (Rz (n + 1)) (StSel P n).U) :=
  letI : DecidableEq (StIdx P n) := Classical.decEq _
  gcomp (piBcInv (Rz (n + 1)) (CU P n))
    (gcomp (piLift (bUw P hFull n h₁)) (sumJoin (AU P hFull n h₁) (BU P n h₁)))

omit [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] in
/-- `bLoc` at an old place, read with BP0Cond's `LmdOld`/`LstOld`, is bijective. PROVED. -/
theorem bLocO_bijective (v₀ : Places C.K (P.S₀ (n + 1))) (i : ℤ) : Function.Bijective
    ((bLoc P hFull n h₁ ⟨v₀.1, Or.inl v₀.2⟩ : GHom (LmdOld P n h₁ v₀) (LstOld P n v₀)).f i i rfl) :=
  bLoc_bijective P hFull n h₁ _ i

/-- **`bpMid_U` is bijective**, given main's Kummer-branch bijectivity (BP0Bij's export). PROVED. -/
theorem bU_bijective (hpl : Function.Injective P.pl)
    (hbij : ∀ v₀, v₀.1 ∈ P.Pk → ∀ i, Function.Bijective (((oldCondMap P hFull n (family_h_zero Fam)
      (h₁.trans (P.hS (n + 1))) (kummerPkInput_addr0 P hFull n) v₀).F.bc (fib0_algebraMap (n + 1))
        (fib0_t (n + 1))).f i i rfl)) (i : ℤ) :
    Function.Bijective ((bU P hFull n h₁).f i i rfl) := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  refine (piBcInv_bijective _ _ i).comp ((piLift_bijective_of_equiv' _
    (Equiv.ofBijective _ (srcIdx_bijective P n hpl)) i ?_).comp (sumJoin_bijective _ _ i))
  rintro (v₀ | j)
  · refine ⟨.inl v₀, rfl, _, ?_, fun _ => rfl⟩
    by_cases hv : v₀.1 ∈ P.Pk
    · simp only [bUold, hv, ↓reduceDIte]; exact bUoldK_bijective P hFull n h₁ v₀ hv i (hbij v₀ hv i)
    · simp only [bUold, hv, ↓reduceDIte]
      exact bUoldF_bijective P hFull n h₁ (hlocP P n) v₀ hv _ (bLocO_bijective P hFull n h₁ v₀) i
  · exact ⟨.inr (qpl P n j), rfl, _, bPl_bijective P hFull n h₁ j i, fun _ => rfl⟩

omit [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] in
/-- `eLoc` on main's stage coefficients is the Kummer reduction (`fibEP_stageCoef`). PROVED. -/
theorem eLoc_stageCoef (w : Places C.K (P.S (n + 1)))
    (y : ResMod (locMap C.K P.Pk w.1) (ZInQ.Manuscript.RC.LambdaCoef.TateS C.K P.Pk ((Ecurve ℓ).baseChange C.K))) :
    eLoc P hFull n h₁ w (1 ⊗ₜ ZInQ.Contrib.OneProof.Ms7Mx.E4.stageCoefLoc P hFull (n + 1) w.1 y) =
      (resEquiv (locMap C.K (P.S (n + 1)) w.1) (Rz (n + 1)) (LevG P n h₁)).symm (levGEquiv P n h₁
        (ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerRed (n + 1) y)) := by
  rw [eLoc, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.trans_apply]
  exact congrArg (fun z => (resEquiv _ (Rz (n + 1)) (LevG P n h₁)).symm (levGEquiv P n h₁ z))
    ((congrArg (fun m => fibEP P hFull (n + 1) (h₁.trans (P.hS (n + 1))) (1 ⊗ₜ m))
      (ZInQ.Contrib.OneProof.Ms7Mx.E4.stageCoefLoc_apply P hFull (n + 1) w.1 y)).trans
      (fibEP_stageCoef P hFull (n + 1) (h₁.trans (P.hS (n + 1))) y))

open scoped Classical in
/-- The Kummer-place square for `bLoc` (b′'s `bLoc0_oldΔ`, the `hβ` of `bUoldK_ι`). Named hypothesis: its pointwise
proof is with BP0PlSq's builder (the statement elaborates; the proof times out at a presentation). -/
def HβK : Prop := ∀ (v₀ : Places C.K (P.S₀ (n + 1))) (hv : v₀.1 ∈ P.Pk) (i : ℤ) y,
    (bLoc P hFull n h₁ ⟨v₀.1, Or.inl v₀.2⟩ : GHom (LmdOld P n h₁ v₀) (LstOld P n v₀)).f i i rfl
      ((natHom (oldPairMap (hlocP P n) v₀)).f i i rfl
        (((ZInQ.Contrib.OneProof.Ms3StageInverseD2.oldΔ C.K h₁ (Rz (n + 1)) _ (ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerCondsMod
          ((Ecurve ℓ).baseChange C.K) hFull (n + 1))).i ⟨v₀.1, hv⟩).f i i rfl y)) =
      ((coefModTLoc P hFull (n + 1) (family_h_zero Fam) (h₁.trans (P.hS (n + 1))) v₀.1).bc
        (fib0_algebraMap (n + 1)) (fib0_t (n + 1))).f i i rfl
        ((bcHom (Rz (n + 1)) (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerConditionι
          ((Ecurve ℓ).baseChange C.K) hFull v₀.1)).f i i rfl y)

/-- The square at the places of the chain (BP0PlSq's `plSq` at `eLoc`, `ePl`). Named hypothesis. -/
def HSq : Prop := ∀ (j : P.ι × Bool) (i : ℤ) a,
    (bLoc P hFull n h₁ (P.place (n + 1) j)).f i i rfl ((MdMidUr h₁ (P.hS (n + 1)) (k := Rz (n + 1))
      (M := LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)) (qpl P n j)).f i i rfl a) =
    (bcHom (Rz (n + 1)) ((StΔ P n).i (.inr j))).f i i rfl ((bPl P hFull n h₁ j).f i i rfl a)

/-- **`bpMid_L ∘ ι = ι ∘ bpMid_U`**, given the pointwise squares `HβK` and `HSq`. PROVED. -/
theorem bL_ι (hβK : HβK P hFull n h₁) (hsq : HSq P hFull n h₁) (i : ℤ) (u : (MdM P hFull n h₁).U.X i) :
    (bL P hFull n h₁).f i i rfl ((MdM P hFull n h₁).ι.f i i rfl u) =
      (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.fibData (StSel P n)).ι.f i i rfl ((bU P hFull n h₁).f i i rfl u) := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  have hU : piBcEquiv (Rz (n + 1)) (CU P n) i ((bU P hFull n h₁).f i i rfl u) =
      (piLift (bUw P hFull n h₁)).f i i rfl ((sumJoin (AU P hFull n h₁) (BU P n h₁)).f i i rfl u) :=
    piBcEquiv_piBcInv (Rz (n + 1)) (CU P n) i _
  apply (piBcEquiv (Rz (n + 1)) (CL P n) i).injective
  refine (piBcEquiv_piBcInv (Rz (n + 1)) (CL P n) i _).trans ?_
  refine Eq.trans ?_ (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.piBcEquiv_bcHom_piMap (Rz (n + 1)) (CL P n) _ i _).symm
  rw [hU]
  funext w
  rcases w with v₀ | j
  · by_cases hv : v₀.1 ∈ P.Pk
    · have e : (bUold P hFull n h₁ v₀).f i i rfl = (bUoldK P hFull n h₁ v₀ hv).f i i rfl := by
        simp only [bUold, hv, ↓reduceDIte]
      exact (bUoldK_ι P hFull n h₁ (hlocP P n) v₀ hv _ (hβK v₀ hv) i _).trans (congrArg _ (LinearMap.congr_fun e _).symm)
    · have e : (bUold P hFull n h₁ v₀).f i i rfl = (bUoldF P hFull n h₁ (hlocP P n) v₀ hv
          (bLoc P hFull n h₁ ⟨v₀.1, Or.inl v₀.2⟩)).f i i rfl := by simp only [bUold, hv, ↓reduceDIte]
      exact (bUoldF_ι P hFull n h₁ (hlocP P n) v₀ hv _ i _).trans (congrArg _ (LinearMap.congr_fun e _).symm)
  · exact hsq j i _

end Mid

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
