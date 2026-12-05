import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaHi

/-!
# si · `sm_ι_factor`: the stage map `b′ : selCx movDpFull → selCx (stageFibreData P s)`

* `bL_res`, `bL_ι` (PROVED): `b′_L ∘ res = res ∘ b′_G`, `b′_L ∘ ι = ι ∘ b′_U`;
* `bP` (definition): `b′`, assembled by main's `StageSupport.selHom`;
* `bP_gLamQI` (PROVED): `b′` has bound `μ_c²`, `μ_c = ∏_j μ_j` (five lemma `gLamQI_selMap`).

Kinds: definitions and PROVED. No inputs.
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
  bcSl_square)
open ZInQ.Contrib.OneProof.Ms3StageInverseChain (chainMu)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms3StageInverseChain.fibAlg

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1)) (hpl : ∀ j, P.pl j ∈ S)
  [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι]

theorem bL_f (i : ℤ) (z : (prodCx (piCx (AL P n hSs)) (piCx (BL P n hSs))).X i) :
    (bL P hFull n hh hSs hpl).f i i rfl z =
      letI : DecidableEq (StIdx P n) := Classical.decEq _
      (piBcInv (Rz (n + 1)) (CL P n)).f i i rfl ((piLift (bLw P hFull n hh hSs hpl)).f i i rfl
        ((sumJoin (AL P n hSs) (BL P n hSs)).f i i rfl z)) :=
  rfl

/-- **`b′_L ∘ res = res ∘ b′_G`.** PROVED. -/
theorem bL_res (i : ℤ) (a : (MdD P hFull n hSs).G.X i) :
    (bL P hFull n hh hSs hpl).f i i rfl ((MdD P hFull n hSs).res.f i i rfl a) =
      (StD P n).res.f i i rfl ((bG P hFull n hh hSs).f i i rfl a) := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  apply (piBcEquiv (Rz (n + 1)) (CL P n) i).injective
  refine (piBcEquiv_piBcInv (Rz (n + 1)) (CL P n) i _).trans ?_
  refine Eq.trans ?_ (piBcEquiv_bcHom_piLift (Rz (n + 1)) (CL P n) _ i _).symm
  funext w
  rcases w with v₀ | j
  · by_cases h : v₀.1 ∈ S
    · exact (bLw_inl_pos P hFull n hh hSs hpl v₀ h i _).trans
        (bLoc_res P hFull n hh hSs v₀.1 i a)
    · exact (bLw_inl_neg P hFull n hh hSs hpl v₀ h i _).trans
        (bLoc_res P hFull n hh hSs v₀.1 i a)
  · exact bLoc_res P hFull n hh hSs (P.pl j) i a

variable (hPk : P.Pk ⊆ S) (hkum : KummerPkInput P hFull n) (ch : ChainInput P hFull n hh hSs)

theorem bU_f (i : ℤ)
    (z : (prodCx (piCx (AU hFull n)) (piCx (BL P n hSs))).X i) :
    (bU P hFull n hh hSs hpl hPk hkum ch).f i i rfl z =
      letI : DecidableEq (StIdx P n) := Classical.decEq _
      (piBcInv (Rz (n + 1)) (CU P n)).f i i rfl
        ((piLift (bUw P hFull n hh hSs hpl hPk hkum ch)).f i i rfl
        ((sumJoin (AU hFull n) (BL P n hSs)).f i i rfl z)) :=
  rfl

/-- **`b′_L ∘ ι = ι ∘ b′_U`.** PROVED. -/
theorem bL_ι (i : ℤ) (u : (MdD P hFull n hSs).U.X i) :
    (bL P hFull n hh hSs hpl).f i i rfl ((MdD P hFull n hSs).ι.f i i rfl u) =
      (StD P n).ι.f i i rfl ((bU P hFull n hh hSs hpl hPk hkum ch).f i i rfl u) := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  have hU : piBcEquiv (Rz (n + 1)) (CU P n) i ((bU P hFull n hh hSs hpl hPk hkum ch).f i i rfl u) =
      (piLift (bUw P hFull n hh hSs hpl hPk hkum ch)).f i i rfl
        ((sumJoin (AU hFull n) (BL P n hSs)).f i i rfl u) :=
    piBcEquiv_piBcInv (Rz (n + 1)) (CU P n) i _
  apply (piBcEquiv (Rz (n + 1)) (CL P n) i).injective
  refine (piBcEquiv_piBcInv (Rz (n + 1)) (CL P n) i _).trans ?_
  refine Eq.trans ?_ (piBcEquiv_bcHom_piMap (Rz (n + 1)) (CL P n) _ i _).symm
  rw [hU]
  funext w
  rcases w with v₀ | j
  · by_cases h : v₀.1 ∈ S
    · refine (bLw_inl_pos P hFull n hh hSs hpl v₀ h i _).trans ?_
      refine (bLoc_oldΔ P hFull n hh hSs ⟨v₀.1, h⟩ i _).trans ?_
      refine Eq.trans ?_
        (congrArg _ (bUw_inl_pos P hFull n hh hSs hkum hpl hPk ch v₀ h i _).symm)
      exact (bcSl_square (algebraMap ℤ_[2] (StageRing (n + 1))) (fib0_algebraMap (n + 1))
        (fib0_t (n + 1)) _ _ _ _ ((oldCondMap P hFull n hh hSs hkum v₀).hι i) _).symm
    · refine (bLw_inl_neg P hFull n hh hSs hpl v₀ h i _).trans ?_
      refine Eq.trans ?_
        (congrArg _ (bUw_inl_neg P hFull n hh hSs hkum hpl hPk ch v₀ h i _).symm)
      refine Eq.trans ?_ (bcHom_condCast_i (Rz (n + 1))
        (famCond_full P n v₀ fun hP => h (hPk hP)) i _).symm
      exact (bcHom_id_apply (Rz (n + 1)) _ i _).symm
  · refine (bLoc_oldΔ P hFull n hh hSs ⟨P.pl j, hpl j⟩ i _).trans ?_
    exact (bcSl_square (algebraMap ℤ_[2] (StageRing (n + 1))) (fib0_algebraMap (n + 1))
      (fib0_t (n + 1)) _ _ _ _ (ch.hι j i) _).symm

/-- **`b′ : selCx movDpFull → selCx (stageFibreData P s)`** (tex 5315–5342). Definition. -/
def bP : GHom (selCx (MdD P hFull n hSs)) (selCx (StD P n)) :=
  StageSupport.selHom (bG P hFull n hh hSs) (bU P hFull n hh hSs hpl hPk hkum ch)
    (bL P hFull n hh hSs hpl) (fun i a => bL_res P hFull n hh hSs hpl i a)
    (fun i u => bL_ι P hFull n hh hSs hpl hPk hkum ch i u)

/-- **`b′` has bound `μ_c²`** (`μ_c = ∏_j μ_j`, D4 at the places of the chain). PROVED. -/
theorem bP_gLamQI
    (hSPk : ∀ v₀ : Places C.K (P.S₀ (n + 1)), v₀.1 ∈ S → v₀.1 ∈ P.Pk)
    (hleaf : ZInQ.Contrib.OneProof.Ms7Mx.E4.ChainKummerUnramified P hFull)
    (hsrc : Function.Bijective (srcIdx P n hpl)) :
    GLamQI (bP P hFull n hh hSs hpl hPk hkum ch)
      ((∏ j : P.ι × Bool, algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) *
        ∏ j : P.ι × Bool, algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) Set.univ :=
  gLamQI_selMap (bP P hFull n hh hSs hpl hPk hkum ch) (bG P hFull n hh hSs)
    (bU P hFull n hh hSs hpl hPk hkum ch) (bL P hFull n hh hSs hpl) (fun _ _ => rfl)
    (fun i j h a => by subst h; exact bL_res P hFull n hh hSs hpl i a)
    (fun i j h u => by subst h; exact bL_ι P hFull n hh hSs hpl hPk hkum ch i u)
    (fun i => coefNInv_bijective (Rz (n + 1)) _ _ i)
    (fun i => bL_bijective P hFull n hh hSs hpl hsrc i)
    (bU_gLamQI P hFull n hh hSs hkum hpl hPk ch hSPk hleaf hsrc)

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
