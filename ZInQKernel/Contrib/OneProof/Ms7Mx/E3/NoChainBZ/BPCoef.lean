import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPFib
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.OldCondPkCoef

/-!
# Rank 10, no-chain `b′`: the coefficient map `T₂E → M_s` at a no-chain presentation

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986) and (5.7c) (tex 5315–5324), at a
no-chain presentation `N` of the address `0` (so `h_0 = 1`), with the module `famM0 N s s` over
`G_{K,S₀(s)}` and a smaller support `S ⊆ S₀(s)` with full `2`-power torsion.

* `stageTors0`, `famMk0`, `smul_famMk0`: `E(K_S)[2^s] ≃ E(K_{S₀(s)})[2^s]` and the elements of
  `M_s = (E[2^s] ⊗ A_s)(α)`;
* `stageCoef0`, `stageCoefLoc0` (with continuity), `stageCoef0_defect`, `stageCoefLoc0_defect`:
  `y ↦ 1 ⊗ (y mod 2^s)`, with action defect in `t • M_s`;
* `alphaF0_locMap_two` and `stageCoefLoc0_smul_two`: the stage character is trivial on the
  decomposition groups above `2N`, where the local coefficient map is equivariant;
* `stageTensorEquiv0`, `stageTensorEquivLoc0`, `stageCoefLoc0_eq_tensor`: `A_s ⊗ E(K_S)[2^s] ≃ M_s`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP

open NumberField IsDedekindDomain WeierstrassCurve
open scoped TensorProduct
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (tauS tauS_infl algebraMap_stageRing
  stageEquiv_t family_h_zero)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 Ψ)
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)

omit [(Ecurve ℓ).IsElliptic] in
/-- `h_0 = 1`, in the form the presentation's `√h` carries. PROVED. -/
theorem h0_cast : (((F.h 0 : ℤ) : C.K)) = 1 := by
  rw [family_h_zero F]
  push_cast
  rfl

/-- **`E(K_S)[2^s] ≃ E(K_{S₀(s)})[2^s]`.** Definition. -/
def stageTors0 : Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃+
    TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) :=
  tauS ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) ((N.full s).full s)

/-- `stageTors0` intertwines the inflations from `G_{K,S₀(s)}`. PROVED. -/
theorem stageTors0_infl (hS : S ⊆ N.S₀ s) (g : GKS C.K (N.S₀ s))
    (z : Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :
    stageTors0 N hFull s (inflMap C.K hS g • z) =
      inflMap C.K (Set.Subset.refl (N.S₀ s)) g • stageTors0 N hFull s z :=
  tauS_infl ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) ((N.full s).full s) hS
    (Set.Subset.refl (N.S₀ s)) g z

/-- An element of `A_s ⊗ E(K_{S₀(s)})[2^s]` as an element of `M_s`. Definition. -/
def famMk0 (z : Acoef s ⊗[ℤ] TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :
    famM0 N s s :=
  CoefMod.equiv (Acoef s) (N.alphaF s s) _ z

omit [(Ecurve ℓ).IsElliptic] in
theorem famMk0_add (a b : Acoef s ⊗[ℤ] TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)
    ((2 ^ s : ℕ) : ℤ)) : famMk0 N s (a + b) = famMk0 N s a + famMk0 N s b :=
  map_add (CoefMod.equiv (Acoef s) (N.alphaF s s) _) a b

omit [(Ecurve ℓ).IsElliptic] in
theorem famMk0_sub (a b : Acoef s ⊗[ℤ] TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)
    ((2 ^ s : ℕ) : ℤ)) : famMk0 N s (a - b) = famMk0 N s a - famMk0 N s b :=
  map_sub (CoefMod.equiv (Acoef s) (N.alphaF s s) _) a b

omit [(Ecurve ℓ).IsElliptic] in
theorem famMk0_nsmul (n : ℕ) (a : Acoef s ⊗[ℤ] TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)
    ((2 ^ s : ℕ) : ℤ)) : famMk0 N s (n • a) = n • famMk0 N s a :=
  map_nsmul (CoefMod.equiv (Acoef s) (N.alphaF s s) _) n a

omit [(Ecurve ℓ).IsElliptic] in
theorem famMk0_smul (r : Acoef s) (a : Acoef s ⊗[ℤ] TorsS C.K (N.S₀ s)
    ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :
    famMk0 N s (r • a) = r • famMk0 N s a :=
  map_smul (CoefMod.equiv (Acoef s) (N.alphaF s s) _) r a

omit [(Ecurve ℓ).IsElliptic] in
/-- The Galois action on `M_s`. PROVED. -/
theorem smul_famMk0 (g : GKS C.K (N.S₀ s)) (a : Acoef s)
    (y : TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :
    g • famMk0 N s (a ⊗ₜ[ℤ] y) = famMk0 N s
      ((((N.alphaF s s (inflMap C.K (Set.Subset.refl (N.S₀ s)) g) : (Acoef s)ˣ) : Acoef s) * a)
        ⊗ₜ[ℤ] (inflMap C.K (Set.Subset.refl (N.S₀ s)) g • y)) :=
  CoefMod.smul_tmul (Acoef s) (N.alphaF s s) _ (inflMap C.K (Set.Subset.refl (N.S₀ s)) g) a y

omit [(Ecurve ℓ).IsElliptic] in
/-- The stage ring acts on `M_s` through `stageEquiv`. PROVED. -/
theorem smul_famM0 (r : StageRing s) (m : famM0 N s s) :
    r • m = (ZInQ.Manuscript.RC.Limits.stageEquiv s r : Acoef s) • m :=
  rfl

/-- **The coefficient map `T₂E → M_s`**: `y ↦ 1 ⊗ (y mod 2^s)`. Definition. -/
def stageCoef0 : TateS C.K S ((Ecurve ℓ).baseChange C.K) →ₛₗ[algebraMap ℤ_[2] (StageRing s)]
    famM0 N s s where
  toFun y := famMk0 N s ((1 : Acoef s) ⊗ₜ[ℤ] stageTors0 N hFull s (projLev s y))
  map_add' y y' := by
    simp only [map_add, TensorProduct.tmul_add, famMk0_add]
  map_smul' a y := by
    rw [ZInQ.Contrib.OneProof.Ms7Mx.E4.projLev_padicSmul, map_nsmul,
      show (1 : Acoef s) ⊗ₜ[ℤ] (resN s a • stageTors0 N hFull s (projLev s y)) =
        resN s a • ((1 : Acoef s) ⊗ₜ[ℤ] stageTors0 N hFull s (projLev s y)) from
        map_nsmul (TensorProduct.mk ℤ (Acoef s) _ (1 : Acoef s)) _ _,
      famMk0_nsmul, algebraMap_stageRing, Nat.cast_smul_eq_nsmul]

theorem stageCoef0_apply (y : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    stageCoef0 N hFull s y =
      famMk0 N s ((1 : Acoef s) ⊗ₜ[ℤ] stageTors0 N hFull s (projLev s y)) :=
  rfl

/-- The coefficient map is continuous. PROVED. -/
theorem continuous_stageCoef0 : Continuous (stageCoef0 N hFull s) := by
  let _ : TopologicalSpace (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) := ⊥
  have _ : DiscreteTopology (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun z : Lev C.K S ((Ecurve ℓ).baseChange C.K) s =>
    famMk0 N s ((1 : Acoef s) ⊗ₜ[ℤ] stageTors0 N hFull s z))).comp (continuous_projLev s)

omit [(Ecurve ℓ).IsElliptic] in
/-- **`α(g) − 1` is divisible by `t`.** PROVED. -/
theorem alphaF0_sub_one (g : GKS C.K (N.S₀ s)) :
    ((N.alphaF s s g : (Acoef s)ˣ) : Acoef s) - 1 =
      tA s * ∑ i ∈ Finset.range (Multiplicative.toAdd (N.ξ s g)).val, (1 + tA s) ^ i := by
  rw [alphaStage_val_of_one s (N.sh s) (N.hs s) (N.hs0 s) (h0_cast (F := F)) (N.ξ s)
    (N.ψf s s) (N.hψf s) g]
  have hg := geom_sum_mul (1 + tA s) (Multiplicative.toAdd (N.ξ s g)).val
  rw [add_sub_cancel_left] at hg
  linear_combination (-1 : Acoef s) * hg

/-- **The action defect of the coefficient map lies in `t • M_s`.** PROVED. -/
theorem stageCoef0_defect (hS : S ⊆ N.S₀ s) (g : GKS C.K (N.S₀ s))
    (y : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    ∃ z : famM0 N s s, g • stageCoef0 N hFull s y - stageCoef0 N hFull s (inflMap C.K hS g • y) =
      stageMk s PowerSeries.X • z := by
  refine ⟨famMk0 N s
    ((∑ i ∈ Finset.range
      (Multiplicative.toAdd (N.ξ s (inflMap C.K (Set.Subset.refl (N.S₀ s)) g))).val,
      (1 + tA s) ^ i) ⊗ₜ[ℤ]
        (inflMap C.K (Set.Subset.refl (N.S₀ s)) g • stageTors0 N hFull s (projLev s y))), ?_⟩
  rw [stageCoef0_apply, stageCoef0_apply, smul_famMk0, projLev_smul,
    stageTors0_infl N hFull s hS, mul_one, ← famMk0_sub, ← TensorProduct.sub_tmul,
    alphaF0_sub_one N s, smul_famM0, stageEquiv_t, ← famMk0_smul, TensorProduct.smul_tmul']
  rfl

/-- **Where the stage character is trivial, the coefficient map is equivariant.** PROVED. -/
theorem stageCoef0_smul_of_alpha (hS : S ⊆ N.S₀ s) (g : GKS C.K (N.S₀ s))
    (hα : ((N.alphaF s s (inflMap C.K (Set.Subset.refl (N.S₀ s)) g) : (Acoef s)ˣ) : Acoef s) = 1)
    (y : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    g • stageCoef0 N hFull s y = stageCoef0 N hFull s (inflMap C.K hS g • y) := by
  rw [stageCoef0_apply, stageCoef0_apply, smul_famMk0, projLev_smul, stageTors0_infl N hFull s hS,
    hα, mul_one]

omit [(Ecurve ℓ).IsElliptic] in
/-- **The stage character is trivial on the decomposition groups above `2N`.** PROVED. -/
theorem alphaF0_locMap_two {v : HeightOneSpectrum (𝓞 C.K)} (hv : v ∈ placesTwoN C.K ℓ)
    (σ : Gloc C.K v) :
    ((N.alphaF s s (inflMap C.K (Set.Subset.refl (N.S₀ s)) (locMap C.K (N.S₀ s) v σ)) :
      (Acoef s)ˣ) : Acoef s) = 1 := by
  rw [locMap_compat]
  change ((charMul ((intUnitsTo (Acoef s)).comp (quadChar (N.sh s) (N.hs s) (N.hs0 s)))
    ((N.ψf s s).comp (N.ξ s)) (locMap C.K (N.S₀ s) v σ) : (Acoef s)ˣ) : Acoef s) = 1
  rw [charMul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    quadChar_eq_one_of_one (N.sh s) (N.hs s) (N.hs0 s) (h0_cast (F := F)),
    map_one, one_mul, N.hΨ s s v hv σ, Units.val_one]

/-- **The coefficient map at a place `v`.** Definition. -/
def stageCoefLoc0 (v : HeightOneSpectrum (𝓞 C.K)) :
    ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))
      →ₛₗ[algebraMap ℤ_[2] (StageRing s)] ResMod (locMap C.K (N.S₀ s) v) (famM0 N s s) :=
  stageCoef0 N hFull s

theorem stageCoefLoc0_apply (v : HeightOneSpectrum (𝓞 C.K))
    (y : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) :
    stageCoefLoc0 N hFull s v y = stageCoef0 N hFull s y :=
  rfl

theorem continuous_stageCoefLoc0 (v : HeightOneSpectrum (𝓞 C.K)) :
    Continuous (stageCoefLoc0 N hFull s v) :=
  continuous_stageCoef0 N hFull s

/-- **The local action defect lies in `t • M_s`.** PROVED. -/
theorem stageCoefLoc0_defect (hS : S ⊆ N.S₀ s) (v : HeightOneSpectrum (𝓞 C.K))
    (σ : Gloc C.K v) (y : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) :
    ∃ z : ResMod (locMap C.K (N.S₀ s) v) (famM0 N s s),
      σ • stageCoefLoc0 N hFull s v y - stageCoefLoc0 N hFull s v (σ • y) =
        stageMk s PowerSeries.X • z := by
  obtain ⟨z, hz⟩ := stageCoef0_defect N hFull s hS (locMap C.K (N.S₀ s) v σ) y
  refine ⟨z, ?_⟩
  change locMap C.K (N.S₀ s) v σ • stageCoef0 N hFull s y -
    stageCoef0 N hFull s (locMap C.K S v σ •
      (show TateS C.K S ((Ecurve ℓ).baseChange C.K) from y)) = _
  rw [← locMap_compat C.K hS v σ]
  exact hz

/-- **Above `2N` the local coefficient map is equivariant.** PROVED. -/
theorem stageCoefLoc0_smul_two (hS : S ⊆ N.S₀ s) {v : HeightOneSpectrum (𝓞 C.K)}
    (hv : v ∈ placesTwoN C.K ℓ) (σ : Gloc C.K v)
    (y : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) :
    σ • stageCoefLoc0 N hFull s v y = stageCoefLoc0 N hFull s v (σ • y) := by
  change locMap C.K (N.S₀ s) v σ • stageCoef0 N hFull s y =
    stageCoef0 N hFull s (locMap C.K S v σ •
      (show TateS C.K S ((Ecurve ℓ).baseChange C.K) from y))
  rw [← locMap_compat C.K hS v σ]
  exact stageCoef0_smul_of_alpha N hFull s hS _ (alphaF0_locMap_two N s hv σ) y

/-- `A_s ⊗_ℤ E(K_S)[2^s] ≃ A_s ⊗_ℤ E(K_{S₀(s)})[2^s]`. Definition. -/
def stageTensorEquivZ0 :
    StageRing s ⊗[ℤ] Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃ₗ[ℤ]
      Acoef s ⊗[ℤ] TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) :=
  TensorProduct.congr (ZInQ.Manuscript.RC.Limits.stageEquiv s).toAddEquiv.toIntLinearEquiv
    (stageTors0 N hFull s).toIntLinearEquiv

/-- **`A_s ⊗_ℤ E(K_S)[2^s] ≃ M_s`**, `A_s`-linear. Definition. -/
def stageTensorEquiv0 :
    StageRing s ⊗[ℤ] Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃ₗ[StageRing s] famM0 N s s where
  toFun z := famMk0 N s (stageTensorEquivZ0 N hFull s z)
  invFun m := (stageTensorEquivZ0 N hFull s).symm
    ((CoefMod.equiv (Acoef s) (N.alphaF s s) _).symm
      (show CoefMod (Acoef s) (N.alphaF s s)
        (TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) from m))
  map_add' z z' := by rw [map_add, famMk0_add]
  map_smul' r z := by
    induction z using TensorProduct.inductionOn with
    | tmul a y =>
      rw [TensorProduct.smul_tmul', RingHom.id_apply, smul_famM0]
      change famMk0 N s ((ZInQ.Manuscript.RC.Limits.stageEquiv s (r • a)) ⊗ₜ[ℤ]
          stageTors0 N hFull s y) =
        (ZInQ.Manuscript.RC.Limits.stageEquiv s r : Acoef s) •
          famMk0 N s ((ZInQ.Manuscript.RC.Limits.stageEquiv s a) ⊗ₜ[ℤ] stageTors0 N hFull s y)
      rw [← famMk0_smul, smul_eq_mul, map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add z z' hz hz' =>
      rw [smul_add, map_add, famMk0_add, hz, hz', map_add, famMk0_add, smul_add]
  left_inv z := by
    change (stageTensorEquivZ0 N hFull s).symm
      ((CoefMod.equiv (Acoef s) (N.alphaF s s) _).symm
        ((CoefMod.equiv (Acoef s) (N.alphaF s s) _) (stageTensorEquivZ0 N hFull s z))) = z
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv m := by
    change (CoefMod.equiv (Acoef s) (N.alphaF s s) _)
      (stageTensorEquivZ0 N hFull s ((stageTensorEquivZ0 N hFull s).symm
        ((CoefMod.equiv (Acoef s) (N.alphaF s s) _).symm
          (show CoefMod (Acoef s) (N.alphaF s s)
            (TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) from m)))) = m
    rw [LinearEquiv.apply_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _

/-- The same equivalence after restriction to a decomposition group. Definition. -/
def stageTensorEquivLoc0 (v : HeightOneSpectrum (𝓞 C.K)) :
    StageRing s ⊗[ℤ] ResMod (locMap C.K S v) (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) ≃ₗ[
      StageRing s] ResMod (locMap C.K (N.S₀ s) v) (famM0 N s s) :=
  stageTensorEquiv0 N hFull s

/-- **The local coefficient map is `y ↦ 1 ⊗ (y mod 2^s)`** through `stageTensorEquivLoc0`.
PROVED. -/
theorem stageCoefLoc0_eq_tensor (v : HeightOneSpectrum (𝓞 C.K))
    (t : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) :
    stageCoefLoc0 N hFull s v t = stageTensorEquivLoc0 N hFull s v
      ((1 : StageRing s) ⊗ₜ[ℤ]
        ZInQ.Contrib.RC53Assist.Finiteness.projLevRes (locMap C.K S v) s t) := by
  have h1 : stageTensorEquivLoc0 N hFull s v ((1 : StageRing s) ⊗ₜ[ℤ]
      ZInQ.Contrib.RC53Assist.Finiteness.projLevRes (locMap C.K S v) s t) =
      famMk0 N s ((ZInQ.Manuscript.RC.Limits.stageEquiv s 1) ⊗ₜ[ℤ] stageTors0 N hFull s
        (ZInQ.Contrib.RC53Assist.Finiteness.projLevRes (locMap C.K S v) s t)) :=
    rfl
  rw [h1, map_one]
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP
