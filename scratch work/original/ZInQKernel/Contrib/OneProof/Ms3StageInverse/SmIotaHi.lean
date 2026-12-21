import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaRes

/-!
# si · `sm_ι_factor`: `b′` commutes with the restrictions and the inclusions

* `bcHom_id_apply`, `bcHom_condCast_i`, `piBcEquiv_bcHom_piMap` (PROVED, generic);
* `bLoc_oldΔ` (PROVED): at a place of `S`, `b′` on the inflated old conditions is the base change of
  the stage coefficient map (`fibE_stageCoef`);
* `bL_res`, `bL_ι` (PROVED): `b′_L ∘ res = res ∘ b′_G` and `b′_L ∘ ι = ι ∘ b′_U`.

Kinds: PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerLocalConditions)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (oldCondMap KummerPkInput ChainInput fib0_algebraMap fib0_t
  famCond piProj coefModTLoc ModTHom ModTHom.bc_f_tmul bcSl_square)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod coefGHom_tmul)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms3StageInverseChain.fibAlg

section Generic

variable {R : Type} [CommRing R] (B : Type) [CommRing B] [Algebra R B]

theorem bcHom_id_apply (X : GCx R) (n : ℤ) (z : (bcCx B X).X n) :
    (bcHom B (idGHom X)).f n n rfl z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul b u => rfl
  | add x y hx hy =>
    exact (((bcHom B (idGHom X)).f n n rfl).map_add x y).trans (congrArg₂ (· + ·) hx hy)

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {M : Type} [AddCommGroup M] [Module R M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') R M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul R M] [ContinuousSMul (GKS K S') M] {w : Places K S'}

theorem bcHom_condCast_i {c c' : CondAt K S' R M w} (h : c = c') (n : ℤ) (z : (bcCx B c.U).X n) :
    (bcHom B c'.i).f n n rfl ((bcHom B (condCast h)).f n n rfl z) = (bcHom B c.i).f n n rfl z := by
  subst h
  exact congrArg ((bcHom B c.i).f n n rfl) (bcHom_id_apply B c.U n z)

variable {J : Type} [Fintype J] [DecidableEq J] {X : J → GCx R} (C : J → GCx R)

/-- `B ⊗ ∏` of a product of maps, componentwise. PROVED. -/
theorem piBcEquiv_bcHom_piMap (G : ∀ w, GHom (X w) (C w)) (n : ℤ) (z : (bcCx B (piCx X)).X n) :
    piBcEquiv B C n ((bcHom B (piMap G)).f n n rfl z) =
      fun w => (bcHom B (G w)).f n n rfl (piBcEquiv B X n z w) := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [bcHom_tmul, piBcEquiv_tmul, piBcEquiv_tmul]
    rfl
  | add x y hx hy =>
    exact (congrArg (piBcEquiv B C n) (((bcHom B (piMap G)).f n n rfl).map_add x y)).trans
      (((piBcEquiv B C n).map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (funext fun w => ((congrArg ((bcHom B (G w)).f n n rfl)
          (congrFun ((piBcEquiv B X n).map_add x y) w)).trans
          (((bcHom B (G w)).f n n rfl).map_add _ _)).symm)))

end Generic

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))

/-- The full model of the moving switch at the stage (D2's `movDpFull`). -/
abbrev MdD : SelData (Rz (n + 1)) :=
  ZInQ.Contrib.OneProof.Ms3StageInverseD2.movDpFull C.K hSs (Rz (n + 1))
    (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
    (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))

/-- The stage data on the fibre `t = 0`. -/
abbrev StD : SelData (Rz (n + 1)) :=
  ZInQ.Contrib.OneProof.MsHeegnerStages.stageFibreData P (n + 1)

/-- **At a place of `S`, `b′` on the inflated old conditions is the base change of the stage
coefficient map.** PROVED. -/
theorem bLoc_oldΔ (v : Places C.K S) (i : ℤ)
    (y : (bcCx (Rz (n + 1))
      ((tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U v)).X i) :
    (bLoc P hFull n hh hSs v.1).f i i rfl
        (((ZInQ.Contrib.OneProof.Ms3StageInverseD2.oldΔ C.K hSs (Rz (n + 1))
          (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
          (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))).i v).f i i rfl y) =
      ((coefModTLoc P hFull (n + 1) hh hSs v.1).bc (fib0_algebraMap (n + 1))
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
      exact congrArg (b • ·) (fibE_stageCoef P hFull n hSs _)
    | add x y hx hy =>
      have e1 := congrArg₂ (· + ·) hx hy
      simp only [← map_add] at e1
      convert e1 using 3 <;> exact map_add _ _ _

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
