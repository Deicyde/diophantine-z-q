import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaHr

/-!
# si · `sm_ι_factor`: the factorization of the stage map, pieces

The components of `b′ ∘ σ′ ∘ (supportMap ∘ supportSourceReduction)` on pure tensors, compared with
E4's stage map:

* `bG_infl` (PROVED): `b′_G ∘ infl ∘ (reduction) = bc(coefModTGlob)`;
* `bLoc_lam` (PROVED): at a place of `S`, `b′_v ∘ (old pair) ∘ (reduction) = bc(coefModTLoc v)`;
* `bLoc_dpCond` (PROVED): at an old place `v₀ ∉ S`, `b′_{v₀} ∘ dpCond ∘ res_ψ ∘ (reduction) =
  bc(oldRes v₀)` (E4's correction `κ`);
* `kappa_ofEq_F`, `oldKappa_F` (PROVED): E4's correction at `v₀ ∉ S` is the transported `oldRes`.

Kinds: PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (oldCondMap KummerPkInput ChainInput fib0_algebraMap fib0_t
  coefModTGlob coefModTLoc oldRes oldKappa KappaTo ModTHom ModTHom.bc_f_tmul famCond)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod kummerRed continuous_kummerRed
  kummerRed_galois globalRed localRed coefGHom)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms3StageInverseChain.fibAlg

section Kappa

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M] {w : Places K S'}
  {A : Type} [CommRing A] {σ : A →+* k} {t : k} {G : GCx A}
  {r : ModTHom σ t G (locAt K S' k M w)}

/-- A transported correction is the transport of the correction. PROVED. -/
theorem kappa_ofEq_F {c c' : CondAt K S' k M w} (h : c = c') (m : KappaTo σ t r c) (i : ℤ)
    (x : G.X i) :
    (KappaTo.ofEq h m).F.f i x = (condCast h).f i i rfl (m.F.f i x) := by
  subst h
  rfl

end Kappa

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))

/-- **E4's correction at an old place outside `S` is the transported restriction.** PROVED. -/
theorem oldKappa_F (hPk : P.Pk ⊆ S) (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    (oldKappa P hFull n hh hSs hPk v₀ h).F.f i a =
      (condCast (famCond_full P n v₀ fun hP => h (hPk hP))).f i i rfl
        ((oldRes P hFull n hh hSs v₀).f i a) := by
  unfold ZInQ.Contrib.OneProof.Ms7Mx.E4.oldKappa ZInQ.Contrib.OneProof.Ms7Mx.E4.KappaTo.dite
  split
  · rename_i hP
    exact absurd (hPk hP) h
  · exact kappa_ofEq_F _ _ i a

/-- **`b′_G` after the inflation of the reduction is the stage coefficient map.** PROVED. -/
theorem bG_infl (j : ℤ) (b : Rz (n + 1))
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X j) :
    (bG P hFull n hh hSs).f j j rfl
        ((natHom (resCochains (k := Rz (n + 1))
          (M := LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) (inflMap C.K hSs))).f j j rfl
          ((coefGHom (Rz (n + 1)) (globalRed (Rz (n + 1))
            (kummerRed (K := C.K) (S := S) (W := (Ecurve ℓ).baseChange C.K) (n + 1))
            (continuous_kummerRed (n + 1)) (kummerRed_galois (n + 1)))).f j j rfl (b ⊗ₜ a))) =
      ((coefModTGlob P hFull (n + 1) hh hSs).bc (fib0_algebraMap (n + 1))
        (fib0_t (n + 1))).f j j rfl (b ⊗ₜ a) := by
  refine coefNInv_eq_of (Rz (n + 1)) _ _ j _ _ ?_
  cases j with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m =>
    rw [ModTHom.bc_f_tmul]
    refine (coefN_tmul (Rz (n + 1)) _ _ _ b _).trans ?_
    apply Subtype.ext
    funext g
    exact congrArg (b • ·) (fibE_stageCoef P hFull n hSs _)

/-- **`b′` at a place of `S` after the old pair of the reduction is the stage coefficient map
there.** PROVED. -/
theorem bLoc_lam (v : Places C.K S) (j : ℤ) (b : Rz (n + 1))
    (c : (localCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K)) v).X j) :
    (bLoc P hFull n hh hSs v.1).f j j rfl
        ((natHom (oldPairMap (infl := inflMap C.K hSs)
          (loc := fun v : Places C.K S => locMap C.K S v.1)
          (loc' := fun v : Places C.K S => locMap C.K (P.S (n + 1)) v.1)
          (M := LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
          (fun v g => locMap_compat C.K hSs v.1 g) v)).f j j rfl
          ((coefGHom (Rz (n + 1)) (localRed (Rz (n + 1))
            (kummerRed (K := C.K) (S := S) (W := (Ecurve ℓ).baseChange C.K) (n + 1))
            (continuous_kummerRed (n + 1)) (kummerRed_galois (n + 1)) v)).f j j rfl (b ⊗ₜ c))) =
      ((coefModTLoc P hFull (n + 1) hh hSs v.1).bc (fib0_algebraMap (n + 1))
        (fib0_t (n + 1))).f j j rfl (b ⊗ₜ c) := by
  refine coefNInv_eq_of (Rz (n + 1)) _ _ j _ _ ?_
  cases j with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m =>
    rw [ModTHom.bc_f_tmul]
    refine (coefN_tmul (Rz (n + 1)) _ _ _ b _).trans ?_
    apply Subtype.ext
    funext g
    exact congrArg (b • ·) (fibE_stageCoef P hFull n hSs _)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The switch of the restriction along `ψ` is the restriction of the inflation**
(`hψ`, `locMap_compat`). PROVED. -/
theorem dpCond_res (q : NewPlaces C.K S (P.S (n + 1))) (j : ℤ)
    (X : (natCx (contCochains (Rz (n + 1)) (GKS C.K S)
      (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)))).X j) :
    (natHom (ZInQ.Contrib.OneProof.Ms3StageInverseD2.dpCond C.K hSs (Rz (n + 1))
        (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) q)).f j j rfl
        ((natHom (resCochains (k := Rz (n + 1))
          (M := LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) (urFactor C.K q))).f j j rfl X) =
      (natHom (resCochains (k := Rz (n + 1)) (M := LevI P n hSs)
        (locMap C.K (P.S (n + 1)) q.1))).f j j rfl
        ((natHom (resCochains (k := Rz (n + 1))
          (M := LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) (inflMap C.K hSs))).f j j rfl X) := by
  cases j with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m =>
    apply Subtype.ext
    funext g
    exact congrArg (asFun (Rz (n + 1)) (GKS C.K S)
      (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) X.1)
      (funext fun r => (urFactor_spec C.K q (g r)).symm.trans (locMap_compat C.K hSs q.1 (g r)).symm)

/-- **`b′` at an old place `v₀ ∉ S` after the switch of the inflated restriction of the reduction
is E4's restriction there.** PROVED. -/
theorem bLoc_dpCond (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (j : ℤ) (b : Rz (n + 1))
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X j) :
    (bLoc P hFull n hh hSs v₀.1).f j j rfl
        ((natHom (ZInQ.Contrib.OneProof.Ms3StageInverseD2.dpCond C.K hSs (Rz (n + 1))
          (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩)).f
          j j rfl
          ((natHom (resCochains (k := Rz (n + 1))
            (M := LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
            (urFactor C.K ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩))).f j j rfl
            ((coefGHom (Rz (n + 1)) (globalRed (Rz (n + 1))
              (kummerRed (K := C.K) (S := S) (W := (Ecurve ℓ).baseChange C.K) (n + 1))
              (continuous_kummerRed (n + 1)) (kummerRed_galois (n + 1)))).f j j rfl (b ⊗ₜ a)))) =
      ((oldRes P hFull n hh hSs v₀).bc (fib0_algebraMap (n + 1)) (fib0_t (n + 1))).f j j rfl
        (b ⊗ₜ a) := by
  rw [dpCond_res P n hSs _ j]
  refine coefNInv_eq_of (Rz (n + 1)) _ _ j _ _ ?_
  cases j with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m =>
    refine (coefN_tmul (Rz (n + 1)) _ _ _ b ((oldRes P hFull n hh hSs v₀).f (Int.ofNat m) a)).trans
      ?_
    apply Subtype.ext
    funext g
    exact congrArg (b • ·) (fibE_stageCoef P hFull n hSs _)

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
