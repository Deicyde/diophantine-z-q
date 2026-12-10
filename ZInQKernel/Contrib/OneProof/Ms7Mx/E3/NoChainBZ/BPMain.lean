import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPGlue

/-!
# Rank 10, no-chain `b′`: `noChainBPrime` and its bijectivity

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342), at a no-chain presentation `N` of the
address `0` and the stage `s = n + 1`.

* `bL0_res`, `bL0_ι` (PROVED): `b′_L ∘ res = res ∘ b′_G` and `b′_L ∘ ι = ι ∘ b′_U`;
* `oldCond0_bc_bijective` (PROVED): at an old place above `2N`, the base change of `oldCondMap0`
  is bijective in every degree (the generic D3 core at the no-chain coefficient map, and the
  vanishing outside degrees `0`, `1`);
* **`noChainBPrime`** (definition): `selCx movDpFull → selCx (fibre of the no-chain stage data)`;
* **`noChainBPrime_bijective`**, **`noChainBPrime_quasiIso`** (PROVED): it is bijective in every
  degree, hence a quasi-isomorphism.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerLocalConditions tateKummerCondition)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom SelData.bc)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (fib0_algebraMap fib0_t piProj ModTHom ModTHom.bc_f_tmul
  bcSl_square)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod kummerRed)
open ZInQ.Contrib.OneProof.Ms3StageInverse (gcomp condMapTo_dite_bc_bijective
  bcSl_bijective_of_extendScalars)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (coefN coefN_tmul coefNInv coefNInv_eq_of
  coefN_coefNInv coefNInv_bijective sumJoin sumJoin_bijective piBcInv piBcEquiv piBcEquiv_tmul
  piBcEquiv_piBcInv piBcInv_bijective piLift_bijective_of_equiv' gLamQI_one_of_bijective
  quasiIso_of_gLamQI_one)
open ZInQ.Contrib.OneProof.Ms3StageInverse.D3G (kummerPkMapG kummerPkMapG_zero_bijective
  kummerPkMapG_one_bijective sub_mem_of_add_d_eq)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev fibAlg0

/-! ### Generic facts -/

section Generic

variable {R : Type} [CommRing R] (B : Type) [CommRing B] [Algebra R B]

theorem bcHom_tmul {X Y : GCx R} (f : GHom X Y) (n : ℤ) (b : B) (x : X.X n) :
    (bcHom B f).f n n rfl (b ⊗ₜ[R] x) = b ⊗ₜ[R] f.f n n rfl x :=
  rfl

theorem bcHom_id_apply (X : GCx R) (n : ℤ) (z : (bcCx B X).X n) :
    (bcHom B (idGHom X)).f n n rfl z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul b u => rfl
  | add x y hx hy =>
    exact (((bcHom B (idGHom X)).f n n rfl).map_add x y).trans (congrArg₂ (· + ·) hx hy)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- `B ⊗ ∏` of a map into a product, componentwise. PROVED. -/
theorem piBcEquiv_bcHom_piLift {X : GCx R} (Cc : J → GCx R) (Fw : ∀ w, GHom X (Cc w)) (n : ℤ)
    (z : (bcCx B X).X n) :
    piBcEquiv B Cc n ((bcHom B (piLift Fw)).f n n rfl z) =
      fun w => (bcHom B (Fw w)).f n n rfl z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [bcHom_tmul, piBcEquiv_tmul]
    rfl
  | add x y hx hy =>
    exact (congrArg (piBcEquiv B Cc n) (((bcHom B (piLift Fw)).f n n rfl).map_add x y)).trans
      (((piBcEquiv B Cc n).map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (funext fun w => (((bcHom B (Fw w)).f n n rfl).map_add x y).symm)))

/-- `B ⊗ ∏` of a product of maps, componentwise. PROVED. -/
theorem piBcEquiv_bcHom_piMap {X : J → GCx R} (Cc : J → GCx R) (G : ∀ w, GHom (X w) (Cc w))
    (n : ℤ) (z : (bcCx B (piCx X)).X n) :
    piBcEquiv B Cc n ((bcHom B (piMap G)).f n n rfl z) =
      fun w => (bcHom B (G w)).f n n rfl (piBcEquiv B X n z w) := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [bcHom_tmul, piBcEquiv_tmul, piBcEquiv_tmul]
    rfl
  | add x y hx hy =>
    exact (congrArg (piBcEquiv B Cc n) (((bcHom B (piMap G)).f n n rfl).map_add x y)).trans
      (((piBcEquiv B Cc n).map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (funext fun w => ((congrArg ((bcHom B (G w)).f n n rfl)
          (congrFun ((piBcEquiv B X n).map_add x y) w)).trans
          (((bcHom B (G w)).f n n rfl).map_add _ _)).symm)))

/-- A tensor with a vanishing factor vanishes. PROVED. -/
theorem tensor_eq_zero_of_subsingleton' {A M₁ M₂ : Type} [CommRing A] [AddCommGroup M₁]
    [Module A M₁] [AddCommGroup M₂] [Module A M₂] [Subsingleton M₂] (z : M₁ ⊗[A] M₂) : z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The base change of a vanishing module vanishes. PROVED. -/
theorem bc_subsingleton {A : Type} [CommRing A] [Algebra A B] (X : GCx A) (i : ℤ)
    [Subsingleton (X.X i)] : Subsingleton ((bcCx B X).X i) :=
  ⟨fun a b => (tensor_eq_zero_of_subsingleton' a).trans (tensor_eq_zero_of_subsingleton' b).symm⟩

end Generic

/-- A condition complex of cocycles vanishes outside the degrees `0` and `1`. PROVED. -/
theorem cocycleCondition_subsingleton {k : Type} [CommRing k] {G : Type} [Group G]
    [TopologicalSpace G] [ContinuousMul G] {M : Type} [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul k M] [ContinuousSMul G M] (Z : Submodule k (contCochain k G M 1))
    (hZ : ∀ z ∈ Z, contD k G M 1 z = 0) (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    Subsingleton ((cocycleCondition Z hZ).X i) := by
  rcases i with (_ | _ | m) | m
  · exact absurd rfl h0
  · exact absurd rfl h1
  · show Subsingleton ↥(⊥ : Submodule k (contCochain k G M (m + 2)))
    infer_instance
  · show Subsingleton PUnit
    infer_instance

/-- A map between vanishing modules is bijective. PROVED. -/
theorem bijective_of_subsingleton {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Subsingleton M] [Subsingleton M'] (f : M →ₗ[R] M') :
    Function.Bijective f :=
  ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

section CastFacts

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M] {w : Places K S'}
  (B : Type) [CommRing B] [Algebra k B]

theorem bcHom_condCast_i {c c' : CondAt K S' k M w} (h : c = c') (n : ℤ) (z : (bcCx B c.U).X n) :
    (bcHom B c'.i).f n n rfl ((bcHom B (condCast h)).f n n rfl z) = (bcHom B c.i).f n n rfl z := by
  subst h
  exact congrArg ((bcHom B c.i).f n n rfl) (bcHom_id_apply B c.U n z)

/-- The base change of a transport of conditions is bijective. PROVED. -/
theorem bcHom_condCast_bijective {c c' : CondAt K S' k M w} (h : c = c') (n : ℤ) :
    Function.Bijective ((bcHom B (condCast h)).f n n rfl) := by
  subst h
  have e : ∀ z, (bcHom B (condCast (rfl : c = c))).f n n rfl z = z := fun z =>
    bcHom_id_apply B c.U n z
  exact ⟨fun a b hab => by rwa [e, e] at hab, fun b => ⟨b, e b⟩⟩

end CastFacts

/-! ### The stage -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 Ψ)
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hS : S ⊆ N.S₀ (n + 1))

/-- The full model of the moving switch at the stage (D2's `movDpFull`). -/
abbrev MdD0 : SelData (Rz (n + 1)) :=
  ZInQ.Contrib.OneProof.Ms3StageInverseD2.movDpFull C.K hS (Rz (n + 1))
    (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
    (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))

/-- The no-chain stage data on the fibre `t = 0`. -/
abbrev StD0 : SelData (Rz (n + 1)) :=
  fibData (suppDataS C.K (N.S₀ (n + 1)) (N.S₀ (n + 1)) (StageRing (n + 1))
    (famM0 N (n + 1) (n + 1)) (famConds0 N (n + 1) (n + 1)) (placeE N (n + 1))
    (famXE N (n + 1) (n + 1)) (famEUE N (n + 1) (n + 1)) ∅)

theorem bLoc0_bijective (v : HeightOneSpectrum (𝓞 C.K)) (i : ℤ) :
    Function.Bijective ((bLoc0 N hFull n hS v).f i i rfl) :=
  coefNInv_bijective (Rz (n + 1)) _ _ i

/-- The coefficient identification commutes with the restriction to a place. PROVED. -/
theorem bLoc0_res' (v : HeightOneSpectrum (𝓞 C.K)) (i : ℤ)
    (z : (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (GKS C.K (N.S₀ (n + 1)))
      (famM0 N (n + 1) (n + 1))))).X i) :
    (bLoc0 N hFull n hS v).f i i rfl
        ((natHom (resCochains (k := Rz (n + 1)) (M := LevI0 N n hS)
          (locMap C.K (N.S₀ (n + 1)) v))).f i i rfl
          ((coefN (Rz (n + 1)) (fibE0 N hFull n hS) (fibE0_smul N hFull n hS)).f i i rfl z)) =
      (bcHom (Rz (n + 1)) (natHom (resCochains (k := StageRing (n + 1))
        (M := famM0 N (n + 1) (n + 1)) (locMap C.K (N.S₀ (n + 1)) v)))).f i i rfl z := by
  refine coefNInv_eq_of (Rz (n + 1)) _ _ i _ _ ?_
  cases i with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m =>
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      rw [bcHom_tmul]
      refine (coefN_tmul (Rz (n + 1)) _ _ _ b _).trans ?_
      refine Eq.trans ?_ (congrArg _ (coefN_tmul (Rz (n + 1)) _ _ _ b c).symm)
      refine Eq.trans ?_ (LinearMap.map_smul _ b _).symm
      rfl
    | add x y hx hy =>
      have e1 := congrArg₂ (· + ·) hx hy
      simp only [← map_add] at e1
      convert e1 using 2 <;> exact map_add _ _ _

/-- **`b′` commutes with the restriction to a place.** PROVED. -/
theorem bLoc0_res (v : HeightOneSpectrum (𝓞 C.K)) (i : ℤ)
    (a : (natCx (contCochains (Rz (n + 1)) (GKS C.K (N.S₀ (n + 1))) (LevI0 N n hS))).X i) :
    (bLoc0 N hFull n hS v).f i i rfl
        ((natHom (resCochains (k := Rz (n + 1)) (M := LevI0 N n hS)
          (locMap C.K (N.S₀ (n + 1)) v))).f i i rfl a) =
      (bcHom (Rz (n + 1)) (natHom (resCochains (k := StageRing (n + 1))
        (M := famM0 N (n + 1) (n + 1)) (locMap C.K (N.S₀ (n + 1)) v)))).f i i rfl
        ((bG0 N hFull n hS).f i i rfl a) := by
  conv_lhs => rw [← coefN_coefNInv (Rz (n + 1)) (fibE0 N hFull n hS) (fibE0_smul N hFull n hS) i a]
  exact bLoc0_res' N hFull n hS v i _

/-- **At a place of `S`, `b′` on the inflated old conditions is the base change of the stage
coefficient map.** PROVED. -/
theorem bLoc0_oldΔ (v : Places C.K S) (i : ℤ)
    (y : (bcCx (Rz (n + 1))
      ((tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U v)).X i) :
    (bLoc0 N hFull n hS v.1).f i i rfl
        (((ZInQ.Contrib.OneProof.Ms3StageInverseD2.oldΔ C.K hS (Rz (n + 1))
          (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
          (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))).i v).f i i rfl y) =
      ((coefModTLoc0 N hFull (n + 1) hS v.1).bc (fib0_algebraMap (n + 1))
        (fib0_t (n + 1))).f i i rfl
        ((bcHom (Rz (n + 1))
          ((tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).i v)).f i i rfl y) := by
  refine coefNInv_eq_of (Rz (n + 1)) _ _ i _ _ ?_
  cases i with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m =>
    induction y using TensorProduct.inductionOn with
    | tmul b c =>
      rw [bcHom_tmul, ModTHom.bc_f_tmul]
      refine (coefN_tmul (Rz (n + 1)) _ _ _ b _).trans ?_
      apply Subtype.ext
      funext g
      exact congrArg (b • ·) (fibE0_stageCoef N hFull n hS _)
    | add x y hx hy =>
      have e1 := congrArg₂ (· + ·) hx hy
      simp only [← map_add] at e1
      convert e1 using 3 <;> exact map_add _ _ _

/-! ### Vanishing outside degrees `0`, `1` and D3 -/

open scoped Classical in
/-- The Kummer condition vanishes outside the degrees `0` and `1`. PROVED. -/
theorem tateKummer_subsingleton0 (v : HeightOneSpectrum (𝓞 C.K)) (i : ℤ) (h0 : i ≠ 0)
    (h1 : i ≠ 1) :
    Subsingleton ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).X i) :=
  cocycleCondition_subsingleton _ _ i h0 h1

open scoped Classical in
/-- The stage condition above `2N` vanishes outside the degrees `0` and `1`. PROVED. -/
theorem famCond0_subsingleton (v₀ : Places C.K (N.S₀ (n + 1))) (hv : v₀.1 ∈ placesTwoN C.K ℓ)
    (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) : Subsingleton ((famCond0 N n v₀).U.X i) := by
  unfold famCond0 ZInQ.Contrib.CloudB3E2.NormCochain.condK
  split
  · exact cocycleCondition_subsingleton _ _ i h0 h1
  · contradiction

/-- The generator hypothesis of the D3 core at the no-chain coefficient map. PROVED. -/
theorem hgen0 {v : HeightOneSpectrum (𝓞 C.K)} (hv0 : v ∈ N.S₀ (n + 1))
    (hv : v ∈ placesTwoN C.K ℓ) [DecidableEq (v.adicCompletion C.K)]
    [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
      ((F.h 0 : ℤ) : C.K) v).IsElliptic]
    (Q' : (ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
      ((F.h 0 : ℤ) : C.K) v).toAffine.Point) :
    ∃ Q, ZInQ.Contrib.OneProof.Ms7Mx.E4.coefCochain (algebraMap ℤ_[2] (StageRing (n + 1)))
      (ContinuousMonoidHom.id (Gloc C.K v)) (stageCoefLoc0 N hFull (n + 1) v)
      (continuous_stageCoefLoc0 N hFull (n + 1) v) 1
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerCocycle ((Ecurve ℓ).baseChange C.K)
        hFull v Q) - kummerCocycleIn (iota0 N (n + 1) hv0) (1 : StageRing (n + 1)) Q' ∈
      contB1 (StageRing (n + 1)) (Gloc C.K v)
        (ResMod (locMap C.K (N.S₀ (n + 1)) v) (famM0 N (n + 1) (n + 1))) := by
  have h1 := exists_point_of_twist0 N (n + 1) Q'
  obtain ⟨Q, hQ'⟩ := h1
  have h2 := stageCoef0_kummer_eq N (n + 1) hFull hv0 hv Q Q' hQ'
  exact ⟨Q, sub_mem_of_add_d_eq _ _ _ h2⟩

open scoped Classical in
/-- **D3 on the fibre, degree one.** PROVED. -/
theorem oldCond0_bc_one (v₀ : Places C.K (N.S₀ (n + 1))) (hv : v₀.1 ∈ placesTwoN C.K ℓ) :
    Function.Bijective (((oldCondMap0 N hFull n hS v₀).F.bc (fib0_algebraMap (n + 1))
      (fib0_t (n + 1))).f 1 1 rfl) := by
  have _ := ZInQ.Manuscript.RC.KummerMaps.isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ZInQ.Manuscript.RC.KummerMaps.ne_zero_of_sqrt (N.sh (n + 1)) (N.hs (n + 1)) (N.hs0 (n + 1)))
    (v₀ : HeightOneSpectrum (𝓞 C.K))
  unfold oldCondMap0
  refine condMapTo_dite_bc_bijective _ _ _ _ hv 1 ?_
  exact bcSl_bijective_of_extendScalars (algebraMap ℤ_[2] (StageRing (n + 1)))
    (fib0_algebraMap (n + 1)) _
    ((kummerPkMapG hFull (n + 1) v₀.1 (stageCoefLoc0 N hFull (n + 1) v₀.1)
      (continuous_stageCoefLoc0 N hFull (n + 1) v₀.1)
      (fun g t => stageCoefLoc0_smul_two N hFull (n + 1) hS hv g t) (iota0 N (n + 1) v₀.2)
      (iota0_smul N (n + 1) v₀.2 hv)
      (fun Q => stageCoef0_kummer_mem N (n + 1) hFull v₀.2 hv Q)).extend.f 1)
    (fun _ _ => rfl)
    (kummerPkMapG_one_bijective hFull (n + 1) v₀.1 (stageCoefLoc0 N hFull (n + 1) v₀.1)
      (continuous_stageCoefLoc0 N hFull (n + 1) v₀.1)
      (fun g t => stageCoefLoc0_smul_two N hFull (n + 1) hS hv g t) (iota0 N (n + 1) v₀.2)
      (iota0_smul N (n + 1) v₀.2 hv)
      (fun Q => stageCoef0_kummer_mem N (n + 1) hFull v₀.2 hv Q)
      (stageTensorEquivLoc0 N hFull (n + 1) v₀.1) (stageCoefLoc0_eq_tensor N hFull (n + 1) v₀.1)
      (hgen0 N hFull n v₀.2 hv))

open scoped Classical in
/-- **D3 on the fibre, degree zero.** PROVED. -/
theorem oldCond0_bc_zero (v₀ : Places C.K (N.S₀ (n + 1))) (hv : v₀.1 ∈ placesTwoN C.K ℓ) :
    Function.Bijective (((oldCondMap0 N hFull n hS v₀).F.bc (fib0_algebraMap (n + 1))
      (fib0_t (n + 1))).f 0 0 rfl) := by
  have _ := ZInQ.Manuscript.RC.KummerMaps.isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ZInQ.Manuscript.RC.KummerMaps.ne_zero_of_sqrt (N.sh (n + 1)) (N.hs (n + 1)) (N.hs0 (n + 1)))
    (v₀ : HeightOneSpectrum (𝓞 C.K))
  unfold oldCondMap0
  refine condMapTo_dite_bc_bijective _ _ _ _ hv 0 ?_
  exact bcSl_bijective_of_extendScalars (algebraMap ℤ_[2] (StageRing (n + 1)))
    (fib0_algebraMap (n + 1)) _
    ((kummerPkMapG hFull (n + 1) v₀.1 (stageCoefLoc0 N hFull (n + 1) v₀.1)
      (continuous_stageCoefLoc0 N hFull (n + 1) v₀.1)
      (fun g t => stageCoefLoc0_smul_two N hFull (n + 1) hS hv g t) (iota0 N (n + 1) v₀.2)
      (iota0_smul N (n + 1) v₀.2 hv)
      (fun Q => stageCoef0_kummer_mem N (n + 1) hFull v₀.2 hv Q)).extend.f 0)
    (fun _ _ => rfl)
    (kummerPkMapG_zero_bijective hFull (n + 1) v₀.1 (stageCoefLoc0 N hFull (n + 1) v₀.1)
      (continuous_stageCoefLoc0 N hFull (n + 1) v₀.1)
      (fun g t => stageCoefLoc0_smul_two N hFull (n + 1) hS hv g t) (iota0 N (n + 1) v₀.2)
      (iota0_smul N (n + 1) v₀.2 hv)
      (fun Q => stageCoef0_kummer_mem N (n + 1) hFull v₀.2 hv Q)
      (stageTensorEquivLoc0 N hFull (n + 1) v₀.1) (stageCoefLoc0_eq_tensor N hFull (n + 1) v₀.1))

open scoped Classical in
/-- **D3 in every degree.** PROVED. -/
theorem oldCond0_bc_bijective (v₀ : Places C.K (N.S₀ (n + 1))) (hv : v₀.1 ∈ placesTwoN C.K ℓ)
    (i : ℤ) :
    Function.Bijective (((oldCondMap0 N hFull n hS v₀).F.bc (fib0_algebraMap (n + 1))
      (fib0_t (n + 1))).f i i rfl) := by
  by_cases h0 : i = 0
  · subst h0
    exact oldCond0_bc_zero N hFull n hS v₀ hv
  by_cases h1 : i = 1
  · subst h1
    exact oldCond0_bc_one N hFull n hS v₀ hv
  have := tateKummer_subsingleton0 hFull v₀.1 i h0 h1
  have := famCond0_subsingleton N n v₀ hv i h0 h1
  have := bc_subsingleton (Rz (n + 1))
    (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v₀.1) i
  have := bc_subsingleton (Rz (n + 1)) (famCond0 N n v₀).U i
  exact bijective_of_subsingleton _

/-! ### The places -/

omit [(Ecurve ℓ).IsElliptic] in
open scoped Classical in
theorem srcIdx0_inl_pos (v₀ : Places C.K (N.S₀ (n + 1))) (h : v₀.1 ∈ S) :
    srcIdx0 (S := S) N n (.inl v₀) = .inl ⟨v₀.1, h⟩ := by
  simp only [srcIdx0, h, ↓reduceDIte]

omit [(Ecurve ℓ).IsElliptic] in
open scoped Classical in
theorem srcIdx0_inl_neg (v₀ : Places C.K (N.S₀ (n + 1))) (h : v₀.1 ∉ S) :
    srcIdx0 (S := S) N n (.inl v₀) = .inr ⟨v₀.1, v₀.2, h⟩ := by
  simp only [srcIdx0, h, ↓reduceDIte]

omit [(Ecurve ℓ).IsElliptic] in
include hS in
/-- **The matching of the places is a bijection** (`S ⊆ S₀(s)`; no chain place). PROVED. -/
theorem srcIdx0_bijective : Function.Bijective (srcIdx0 (S := S) N n) := by
  refine ⟨?_, ?_⟩
  · rintro (a | ⟨⟨⟩, _⟩) (b | ⟨⟨⟩, _⟩) hab
    by_cases ha : a.1 ∈ S <;> by_cases hb : b.1 ∈ S
    · rw [srcIdx0_inl_pos N n a ha, srcIdx0_inl_pos N n b hb] at hab
      have e := Sum.inl.inj hab
      exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj e))
    · rw [srcIdx0_inl_pos N n a ha, srcIdx0_inl_neg N n b hb] at hab
      exact absurd hab Sum.inl_ne_inr
    · rw [srcIdx0_inl_neg N n a ha, srcIdx0_inl_pos N n b hb] at hab
      exact absurd hab.symm Sum.inl_ne_inr
    · rw [srcIdx0_inl_neg N n a ha, srcIdx0_inl_neg N n b hb] at hab
      have e := Sum.inr.inj hab
      exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj e))
  · rintro (v | q)
    · exact ⟨.inl ⟨v.1, hS v.2⟩, srcIdx0_inl_pos N n ⟨v.1, hS v.2⟩ v.2⟩
    · exact ⟨.inl ⟨q.1, q.2.1⟩, srcIdx0_inl_neg N n ⟨q.1, q.2.1⟩ q.2.2⟩

open scoped Classical in
theorem bLw0_inl_pos (v₀ : Places C.K (N.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (z : (piCx (Sum.elim (AL0 N n hS) (BL0 N n hS))).X i) :
    (bLw0 N hFull n hS (.inl v₀)).f i i rfl z =
      (bLoc0 N hFull n hS v₀.1).f i i rfl (z (.inl ⟨v₀.1, h⟩)) := by
  simp only [bLw0, h, ↓reduceDIte]
  rfl

open scoped Classical in
theorem bLw0_inl_neg (v₀ : Places C.K (N.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (z : (piCx (Sum.elim (AL0 N n hS) (BL0 N n hS))).X i) :
    (bLw0 N hFull n hS (.inl v₀)).f i i rfl z =
      (bLoc0 N hFull n hS v₀.1).f i i rfl (z (.inr ⟨v₀.1, v₀.2, h⟩)) := by
  simp only [bLw0, h, ↓reduceDIte]
  rfl

variable (hPk : placesTwoN C.K ℓ ⊆ S)

open scoped Classical in
theorem bUw0_inl_pos (v₀ : Places C.K (N.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (z : (piCx (Sum.elim (AU0 hFull n) (BL0 N n hS))).X i) :
    (bUw0 N hFull n hS hPk (.inl v₀)).f i i rfl z =
      ((oldCondMap0 N hFull n hS v₀).F.bc (fib0_algebraMap (n + 1))
        (fib0_t (n + 1))).f i i rfl (z (.inl ⟨v₀.1, h⟩)) := by
  simp only [bUw0, h, ↓reduceDIte]
  rfl

open scoped Classical in
theorem bUw0_inl_neg (v₀ : Places C.K (N.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (z : (piCx (Sum.elim (AU0 hFull n) (BL0 N n hS))).X i) :
    (bUw0 N hFull n hS hPk (.inl v₀)).f i i rfl z =
      (gcomp (bcHom (Rz (n + 1)) (condCast (famCond0_full N n v₀ fun hP => h (hPk hP))))
        (bLoc0 N hFull n hS v₀.1)).f i i rfl (z (.inr ⟨v₀.1, v₀.2, h⟩)) := by
  simp only [bUw0, h, ↓reduceDIte]
  rfl

variable [Fintype (Places C.K (N.S₀ (n + 1)))]

/-- **`b′_L` is bijective in every degree.** PROVED. -/
theorem bL0_bijective (i : ℤ) : Function.Bijective ((bL0 N hFull n hS).f i i rfl) := by
  let _ : DecidableEq (StIdx0 N n) := Classical.decEq _
  refine (piBcInv_bijective _ _ i).comp ((piLift_bijective_of_equiv' _
    (Equiv.ofBijective _ (srcIdx0_bijective N n hS)) i ?_).comp (sumJoin_bijective _ _ i))
  rintro (v₀ | ⟨⟨⟩, _⟩)
  by_cases h : v₀.1 ∈ S
  · exact ⟨.inl ⟨v₀.1, h⟩, srcIdx0_inl_pos N n v₀ h, _,
      bLoc0_bijective N hFull n hS v₀.1 i, fun z => bLw0_inl_pos N hFull n hS v₀ h i z⟩
  · exact ⟨.inr ⟨v₀.1, v₀.2, h⟩, srcIdx0_inl_neg N n v₀ h, _,
      bLoc0_bijective N hFull n hS v₀.1 i, fun z => bLw0_inl_neg N hFull n hS v₀ h i z⟩

/-- **`b′_U` is bijective in every degree.** PROVED. -/
theorem bU0_bijective (hSPk : S ⊆ placesTwoN C.K ℓ) (i : ℤ) :
    Function.Bijective ((bU0 N hFull n hS hPk).f i i rfl) := by
  let _ : DecidableEq (StIdx0 N n) := Classical.decEq _
  refine (piBcInv_bijective _ _ i).comp ((piLift_bijective_of_equiv' _
    (Equiv.ofBijective _ (srcIdx0_bijective N n hS)) i ?_).comp (sumJoin_bijective _ _ i))
  rintro (v₀ | ⟨⟨⟩, _⟩)
  by_cases h : v₀.1 ∈ S
  · exact ⟨.inl ⟨v₀.1, h⟩, srcIdx0_inl_pos N n v₀ h, _,
      oldCond0_bc_bijective N hFull n hS v₀ (hSPk h) i,
      fun z => bUw0_inl_pos N hFull n hS hPk v₀ h i z⟩
  · exact ⟨.inr ⟨v₀.1, v₀.2, h⟩, srcIdx0_inl_neg N n v₀ h, _,
      (bcHom_condCast_bijective (Rz (n + 1)) _ i).comp (bLoc0_bijective N hFull n hS v₀.1 i),
      fun z => bUw0_inl_neg N hFull n hS hPk v₀ h i z⟩

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP
