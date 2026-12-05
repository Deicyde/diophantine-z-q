import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaBnd

/-!
# si · `sm_ι_factor`: `b′` commutes with the restrictions

* `bcHom_tmul`, `piBcEquiv_bcHom_piLift` (PROVED, generic);
* `bLoc_res'`, `bLoc_res` (PROVED): the coefficient identification commutes with the
  restriction to a place.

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
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms3StageInverseChain.fibAlg

section Generic

variable {R : Type} [CommRing R] (B : Type) [CommRing B] [Algebra R B]

theorem bcHom_tmul {X Y : GCx R} (f : GHom X Y) (n : ℤ) (b : B) (x : X.X n) :
    (bcHom B f).f n n rfl (b ⊗ₜ[R] x) = b ⊗ₜ[R] f.f n n rfl x :=
  rfl

variable {J : Type} [Fintype J] [DecidableEq J] {X : GCx R} (C : J → GCx R)

/-- `B ⊗ ∏` of a map into a product, componentwise. PROVED. -/
theorem piBcEquiv_bcHom_piLift (F : ∀ w, GHom X (C w)) (n : ℤ) (z : (bcCx B X).X n) :
    piBcEquiv B C n ((bcHom B (piLift F)).f n n rfl z) = fun w => (bcHom B (F w)).f n n rfl z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [bcHom_tmul, piBcEquiv_tmul]
    rfl
  | add x y hx hy =>
    exact (congrArg (piBcEquiv B C n) (((bcHom B (piLift F)).f n n rfl).map_add x y)).trans
      (((piBcEquiv B C n).map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (funext fun w => (((bcHom B (F w)).f n n rfl).map_add x y).symm)))

end Generic

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))

/-- **The coefficient identification commutes with the restriction to a place** (in the form
`b′_v ∘ res_v ∘ coefN = bc(res_v)`). PROVED. -/
theorem bLoc_res' (v : HeightOneSpectrum (𝓞 C.K)) (i : ℤ)
    (z : (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
      (famM P (n + 1) (n + 1))))).X i) :
    (bLoc P hFull n hh hSs v).f i i rfl
        ((natHom (resCochains (k := Rz (n + 1)) (M := LevI P n hSs)
          (locMap C.K (P.S (n + 1)) v))).f i i rfl
          ((coefN (Rz (n + 1)) (fibE P hFull n hSs) (fibE_smul P hFull n hh hSs)).f i i rfl z)) =
      (bcHom (Rz (n + 1)) (natHom (resCochains (k := StageRing (n + 1))
        (M := famM P (n + 1) (n + 1)) (locMap C.K (P.S (n + 1)) v)))).f i i rfl z := by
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
theorem bLoc_res (v : HeightOneSpectrum (𝓞 C.K)) (i : ℤ)
    (a : (natCx (contCochains (Rz (n + 1)) (GKS C.K (P.S (n + 1))) (LevI P n hSs))).X i) :
    (bLoc P hFull n hh hSs v).f i i rfl
        ((natHom (resCochains (k := Rz (n + 1)) (M := LevI P n hSs)
          (locMap C.K (P.S (n + 1)) v))).f i i rfl a) =
      (bcHom (Rz (n + 1)) (natHom (resCochains (k := StageRing (n + 1))
        (M := famM P (n + 1) (n + 1)) (locMap C.K (P.S (n + 1)) v)))).f i i rfl
        ((bG P hFull n hh hSs).f i i rfl a) := by
  conv_lhs => rw [← coefN_coefNInv (Rz (n + 1)) (fibE P hFull n hSs) (fibE_smul P hFull n hh hSs) i a]
  exact bLoc_res' P hFull n hh hSs v i _

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
