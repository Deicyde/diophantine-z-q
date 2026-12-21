import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaF

/-!
# si · `sm_ι_factor`: the factorization `ι_s = b′ ∘ σ′ ∘ (supportMap ∘ supportSourceReduction)`

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData tateKummerLocalConditions)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (supportMap)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (oldCondMap KummerPkInput ChainInput fib0_algebraMap fib0_t
  coefModTGlob coefModTLoc oldRes oldKappa ModTHom ModTHom.bc_f_tmul ModTHom.piLift_f stageHom
  selBcGHom stageLocW stageLocW_inl_pos stageLocW_inl_neg stageLocW_inr stageCondW_inl_pos
  stageCondW_inl_neg stageKappaW_inl_pos stageKappaW_inl_neg)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod supportSourceReduction)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms3StageInverseChain.fibAlg

section Zero

variable {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

theorem tmul_add_tmul_zero (b : M) (p : N) : b ⊗ₜ[R] p + b ⊗ₜ[R] (0 : N) = b ⊗ₜ[R] p := by
  rw [TensorProduct.tmul_zero, add_zero]

theorem tmul_zero_add_tmul (b : M) (p : N) : b ⊗ₜ[R] (0 : N) + b ⊗ₜ[R] p = b ⊗ₜ[R] p := by
  rw [TensorProduct.tmul_zero, zero_add]

end Zero

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1)) (hpl : ∀ j, P.pl j ∈ S)
  [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι]
  (hPk : P.Pk ⊆ S) (hkum : KummerPkInput P hFull n) (ch : ChainInput P hFull n hh hSs)

/-- E4's stage map `ι_s` at the stage `n + 1`. -/
abbrev iE4 :=
  ZInQ.Contrib.OneProof.Ms7Mx.E4.SelDataHom.ghComp
    (stageHom P hFull n hh hSs hpl hPk hkum ch).toGHom
    (selBcGHom (Rz (n + 1)) (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull))

/-- D1's half of the factorization: the support change after the reduction. -/
abbrev alphaS :=
  gcomp (supportMap (galoisSupportData C.K hSs (Rz (n + 1))
      (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) (urFactor C.K) (urFactor_spec C.K)
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))))
    (supportSourceReduction ((Ecurve ℓ).baseChange C.K) hFull hSs (n + 1))

/-- The factorization `b′ ∘ σ′ ∘ α`. -/
abbrev factS :=
  gcomp (bP P hFull n hh hSs hpl hPk hkum ch)
    (gcomp (ZInQ.Contrib.OneProof.Ms3StageInverseD2.dpSw C.K hSs (Rz (n + 1))
      (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
      (alphaS P hFull n hSs))

/-- **The factorization on pure tensors, global component.** PROVED. -/
theorem hf_G (i : ℤ) (b : Rz (n + 1))
    (z : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X i) :
    ((iE4 P hFull n hh hSs hpl hPk hkum ch).f i i rfl (b ⊗ₜ z)).1 =
      ((factS P hFull n hh hSs hpl hPk hkum ch).f i i rfl (b ⊗ₜ z)).1 :=
  (bG_infl P hFull n hh hSs i b z.1).symm

/-- **The factorization on pure tensors, local component.** PROVED. -/
theorem hf_L (i : ℤ) (b : Rz (n + 1))
    (z : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X i) :
    ((iE4 P hFull n hh hSs hpl hPk hkum ch).f i i rfl (b ⊗ₜ z)).2.2 =
      ((factS P hFull n hh hSs hpl hPk hkum ch).f i i rfl (b ⊗ₜ z)).2.2 := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  apply (piBcEquiv (Rz (n + 1)) (CL P n) (i - 1)).injective
  refine Eq.trans ?_ (piBcEquiv_piBcInv (Rz (n + 1)) (CL P n) (i - 1) _).symm
  refine (congrArg _ (ModTHom.bc_f_tmul (fib0_algebraMap (n + 1)) (fib0_t (n + 1)) _ _ b
    z.2.2)).trans ?_
  refine (piBcEquiv_tmul (Rz (n + 1)) (CL P n) (i - 1) b _).trans ?_
  funext w
  rcases w with v₀ | j
  · by_cases h : v₀.1 ∈ S
    · refine Eq.trans ?_ (bLw_inl_pos P hFull n hh hSs hpl v₀ h (i - 1) _).symm
      refine Eq.trans ?_ (bLoc_lam P hFull n hh hSs ⟨v₀.1, h⟩ (i - 1) b _).symm
      rw [ModTHom.bc_f_tmul]
      exact congrArg _ (stageLocW_inl_pos P hFull n hh hSs hpl v₀ h (i - 1) z.2.2)
    · refine Eq.trans ?_ (bLw_inl_neg P hFull n hh hSs hpl v₀ h (i - 1) _).symm
      refine (congrArg _ (stageLocW_inl_neg P hFull n hh hSs hpl v₀ h (i - 1) z.2.2)).trans ?_
      exact (TensorProduct.tmul_zero _ _).trans (map_zero _).symm
  · refine Eq.trans ?_ (bLoc_lam P hFull n hh hSs ⟨P.pl j, hpl j⟩ (i - 1) b _).symm
    rw [ModTHom.bc_f_tmul]
    exact congrArg _ (stageLocW_inr P hFull n hh hSs hpl j (i - 1) z.2.2)

omit [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] in
/-- The model's condition component at an old place of `S`. PROVED. -/
theorem dpA_old (i : ℤ) (b : Rz (n + 1))
    (z : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X i) (v : Places C.K S) :
    ((gcomp (ZInQ.Contrib.OneProof.Ms3StageInverseD2.dpSw C.K hSs (Rz (n + 1))
        (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
        (alphaS P hFull n hSs)).f i i rfl (b ⊗ₜ z)).2.1.1 v = b ⊗ₜ (z.2.1 v) := by
  refine (show (b • (1 : Rz (n + 1))) ⊗ₜ[ℤ_[2]] z.2.1 v = b ⊗ₜ z.2.1 v by
    rw [smul_eq_mul, mul_one])

omit [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] in
/-- The model's condition component at a new place. PROVED. -/
theorem dpA_new (i : ℤ) (b : Rz (n + 1))
    (z : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X i)
    (q : NewPlaces C.K S (P.S (n + 1))) :
    ((gcomp (ZInQ.Contrib.OneProof.Ms3StageInverseD2.dpSw C.K hSs (Rz (n + 1))
        (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
        (alphaS P hFull n hSs)).f i i rfl (b ⊗ₜ z)).2.1.2 q =
      (natHom (ZInQ.Contrib.OneProof.Ms3StageInverseD2.dpCond C.K hSs (Rz (n + 1))
          (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) q)).f i i rfl
        ((natHom (resCochains (k := Rz (n + 1))
          (M := LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) (urFactor C.K q))).f i i rfl
          ((ZInQ.Contrib.OneProof.Ms3StageInverseD1.coefGHom (Rz (n + 1))
            (ZInQ.Contrib.OneProof.Ms3StageInverseD1.globalRed (Rz (n + 1))
              (ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerRed (K := C.K) (S := S)
                (W := (Ecurve ℓ).baseChange C.K) (n + 1))
              (ZInQ.Contrib.OneProof.Ms3StageInverseD1.continuous_kummerRed (n + 1))
              (ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerRed_galois (n + 1)))).f i i rfl
            (b ⊗ₜ z.1))) :=
  congrArg _ (zero_add _)

/-- **The factorization on pure tensors, condition component.** PROVED. -/
theorem hf_U (i : ℤ) (b : Rz (n + 1))
    (z : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X i) :
    ((iE4 P hFull n hh hSs hpl hPk hkum ch).f i i rfl (b ⊗ₜ z)).2.1 =
      ((factS P hFull n hh hSs hpl hPk hkum ch).f i i rfl (b ⊗ₜ z)).2.1 := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  apply (piBcEquiv (Rz (n + 1)) (CU P n) i).injective
  refine Eq.trans ?_ (piBcEquiv_piBcInv (Rz (n + 1)) (CU P n) i _).symm
  refine (map_add (piBcEquiv (Rz (n + 1)) (CU P n) i) _ _).trans ?_
  refine (congrArg₂ (· + ·)
    (congrArg _ (ModTHom.bc_f_tmul (fib0_algebraMap (n + 1)) (fib0_t (n + 1)) _ _ b z.2.1))
    (congrArg _ (ModTHom.bc_f_tmul (fib0_algebraMap (n + 1)) (fib0_t (n + 1)) _ _ b z.1))).trans ?_
  refine (congrArg₂ (· + ·) (piBcEquiv_tmul (Rz (n + 1)) (CU P n) i b _)
    (piBcEquiv_tmul (Rz (n + 1)) (CU P n) i b _)).trans ?_
  funext w
  rcases w with v₀ | j
  · by_cases h : v₀.1 ∈ S
    · refine (congrArg₂ (fun p q => b ⊗ₜ[StageRing (n + 1)] p + b ⊗ₜ[StageRing (n + 1)] q)
        (stageCondW_inl_pos P hFull n hh hSs hpl hkum ch v₀ h i z.2.1)
        (stageKappaW_inl_pos P hFull n hh hSs hPk v₀ h i z.1)).trans ?_
      refine (tmul_add_tmul_zero _ _).trans ?_
      refine Eq.trans ?_ (bUw_inl_pos P hFull n hh hSs hkum hpl hPk ch v₀ h i _).symm
      refine Eq.trans ?_ (congrArg _ (dpA_old P hFull n hSs i b z ⟨v₀.1, h⟩)).symm
      exact (ModTHom.bc_f_tmul (fib0_algebraMap (n + 1)) (fib0_t (n + 1)) _ _ b _).symm
    · refine (congrArg₂ (fun p q => b ⊗ₜ[StageRing (n + 1)] p + b ⊗ₜ[StageRing (n + 1)] q)
        (stageCondW_inl_neg P hFull n hh hSs hpl hkum ch v₀ h i z.2.1)
        ((stageKappaW_inl_neg P hFull n hh hSs hPk v₀ h i z.1).trans
          (oldKappa_F P hFull n hh hSs hPk v₀ h i z.1))).trans ?_
      refine (tmul_zero_add_tmul _ _).trans ?_
      refine Eq.trans ?_ (bUw_inl_neg P hFull n hh hSs hkum hpl hPk ch v₀ h i _).symm
      refine Eq.trans ?_ (congrArg (fun t => ((gcomp (bcHom (Rz (n + 1))
        (condCast (famCond_full P n v₀ fun hP => h (hPk hP)))) (bLoc P hFull n hh hSs v₀.1)).f
          i i rfl t)) (dpA_new P hFull n hSs i b z
            ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩)).symm
      refine Eq.trans ?_ (congrArg (fun t => (bcHom (Rz (n + 1))
        (condCast (famCond_full P n v₀ fun hP => h (hPk hP)))).f i i rfl t)
          (bLoc_dpCond P hFull n hh hSs v₀ h i b z.1)).symm
      refine Eq.trans ?_ (congrArg (fun t => (bcHom (Rz (n + 1))
        (condCast (famCond_full P n v₀ fun hP => h (hPk hP)))).f i i rfl t)
          (ModTHom.bc_f_tmul (fib0_algebraMap (n + 1)) (fib0_t (n + 1)) _ _ b z.1)).symm
      exact (bcHom_tmul (Rz (n + 1)) _ i b _).symm
  · refine (congrArg₂ (fun p q => b ⊗ₜ[StageRing (n + 1)] p + b ⊗ₜ[StageRing (n + 1)] q)
      (ZInQ.Contrib.OneProof.Ms7Mx.E4.stageCondW_inr P hFull n hh hSs hpl hkum ch j i z.2.1)
      (ZInQ.Contrib.OneProof.Ms7Mx.E4.stageKappaW_inr P hFull n hh hSs hPk j i z.1)).trans ?_
    refine (tmul_add_tmul_zero _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => ((ch.F j).bc (fib0_algebraMap (n + 1))
      (fib0_t (n + 1))).f i i rfl t) (dpA_old P hFull n hSs i b z ⟨P.pl j, hpl j⟩)).symm
    exact (ModTHom.bc_f_tmul (fib0_algebraMap (n + 1)) (fib0_t (n + 1)) _ _ b _).symm

/-- **The factorization on pure tensors.** PROVED. -/
theorem hf_tmul (i : ℤ) (b : Rz (n + 1))
    (z : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X i) :
    (iE4 P hFull n hh hSs hpl hPk hkum ch).f i i rfl (b ⊗ₜ z) =
      (factS P hFull n hh hSs hpl hPk hkum ch).f i i rfl (b ⊗ₜ z) :=
  Prod.ext (hf_G P hFull n hh hSs hpl hPk hkum ch i b z)
    (Prod.ext (hf_U P hFull n hh hSs hpl hPk hkum ch i b z)
      (hf_L P hFull n hh hSs hpl hPk hkum ch i b z))

/-- **`hf`: E4's stage map factors as `b′ ∘ σ′ ∘ (supportMap ∘ supportSourceReduction)`**,
componentwise (tex 5315–5342). PROVED. -/
theorem hf (i : ℤ)
    (z : (bcCx (Rz (n + 1)) (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull))).X i) :
    (iE4 P hFull n hh hSs hpl hPk hkum ch).f i i rfl z =
      (factS P hFull n hh hSs hpl hPk hkum ch).f i i rfl z := by
  induction z using TensorProduct.inductionOn with
  | tmul b y => exact hf_tmul P hFull n hh hSs hpl hPk hkum ch i b y
  | add x y hx hy =>
    exact (((iE4 P hFull n hh hSs hpl hPk hkum ch).f i i rfl).map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans
        (((factS P hFull n hh hSs hpl hPk hkum ch).f i i rfl).map_add x y).symm)

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
