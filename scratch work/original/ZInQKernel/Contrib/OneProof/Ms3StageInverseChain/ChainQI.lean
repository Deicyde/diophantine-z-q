import ZInQKernel.Contrib.OneProof.Ms3StageInverseChain.ChainLift

/-!
# The chain places of the stage comparison: the exact form

At a place `q = P.pl j` of the chain above `p ∤ 6ℓ`, the base change along `fib0 : A_s → ℤ/2^s`
of the chain map `(E4.chainInput_of …).F j` from the `2`-adic Kummer condition to the unramified
condition of the stage is a quasi-isomorphism in degree `0` and injective on `H¹`.

* `coefT_eq_zero_iff`, `chnIn0_bc_injective`, `chnIn1_bc_injective` (PROVED).
* `mem_sup_ur` (elements of `Z_q ⊔ B¹` are unramified cocycles), `div_mem_sup` (division by `2^s`
  inside `Z_q ⊔ B¹`, from the key lemma `hKEY`) (PROVED).
* **`h0_injective`, `h0_surjective`** (`H⁰` is an isomorphism) and **`h1_injective`** (PROVED), with
  the key lemma as the hypothesis `hKEY` (discharged by `ChainLift.mem_kummer_sup_of_ur`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseChain

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcCx_d Rz fib0)
open ZInQ.Contrib.OneProof.Ms3StageInverse (GLamQI)
open scoped PowerSeries.WithPiTopology
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr frob eUr rel01)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnFrob chn_inertia_tate TateKummerUnramifiedAt chnToX
  stageCoefLoc chnIn0 chnIn1 chn_d_In0 chnEv0 chnEv1 chnEv1_d chnF0 chnF1 chnF0_apply chnF1_apply
  chn_iso_inv_hom famMk stageTors chn_cocycle)

attribute [local instance] levTop fibAlg

section QI

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

include hFull in
/-- **The coefficient map after the base change detects the level `s`.** PROVED. -/
theorem coefT_eq_zero_iff (s : ℕ) (j : P.ι × Bool)
    (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    coefT P hFull s j u = 0 ↔
      (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
        Lev C.K S ((Ecurve ℓ).baseChange C.K) s) u = 0 := by
  have h0 : coefLev P hFull s j 0 = 0 := by
    have h1 : (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
        Lev C.K S ((Ecurve ℓ).baseChange C.K) s) 0 = 0 := map_zero _
    rw [← h1]
    exact (coefLev_projLev P hFull s j 0).symm.trans (map_zero (coefT P hFull s j))
  constructor
  · intro h
    exact coefLev_injective P hFull s j
      ((show coefLev P hFull s j (projLev s u) = 0 from h).trans h0.symm)
  · intro h
    show coefLev P hFull s j (projLev s u) = 0
    exact (congrArg (coefLev P hFull s j) h).trans h0

omit [(Ecurve ℓ).IsElliptic] in
/-- `chnIn0` has a left inverse. PROVED. -/
theorem exists_leftInv_chnIn0 (s : ℕ) (j : P.ι × Bool) :
    ∃ g : (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 0 →ₗ[StageRing s]
      famX P s s j, ∀ w, g (chnIn0 P s j w) = w := by
  let e := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom
    (frob (eUr C.K (P.place s j).1) (famX P s s j) - 1)) rel01
  exact ⟨e.hom.hom, fun w => chn_iso_inv_hom e w⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- `chnIn0` stays injective after the base change. PROVED. -/
theorem chnIn0_bc_injective (s : ℕ) (j : P.ι × Bool) :
    Function.Injective ((chnIn0 P s j).baseChange (Rz s)) := by
  obtain ⟨g, hg⟩ := exists_leftInv_chnIn0 P s j
  refine Function.LeftInverse.injective (g := g.baseChange (Rz s)) fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul a w => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hg]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

omit [(Ecurve ℓ).IsElliptic] in
/-- `chnIn1` stays injective after the base change. PROVED. -/
theorem chnIn1_bc_injective (s : ℕ) (j : P.ι × Bool) :
    Function.Injective ((chnIn1 P s j).baseChange (Rz s)) := by
  obtain ⟨g, hg⟩ := exists_leftInv_chnIn1 P s j
  refine Function.LeftInverse.injective (g := g.baseChange (Rz s)) fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul a w => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hg]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

open scoped Classical in
include hFull in
/-- **`H⁰` injectivity**: a `0`-cochain of the Kummer condition whose image under the chain map
vanishes modulo `2^s` is divisible by `2^s` (the coefficient map is injective at level `s`). PROVED. -/
theorem h0_injective (s : ℕ) (j : P.ι × Bool)
    (x0 : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0)
    (hx : (1 : Rz s) ⊗ₜ[StageRing s] chnF0 P hFull s j x0 = 0) :
    (1 : Rz s) ⊗ₜ[ℤ_[2]] x0 = 0 := by
  have hT : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have e1 : (1 : Rz s) ⊗ₜ[StageRing s] chnF0 P hFull s j x0 =
      (chnIn0 P s j).baseChange (Rz s) (coefT P hFull s j (chnEv0 _ _ x0)) := by
    rw [chnF0_apply]
    exact (LinearMap.baseChange_tmul _ _ _).symm
  have hc : coefT P hFull s j (chnEv0 _ _ x0) = 0 :=
    chnIn0_bc_injective P s j (e1.symm.trans (hx.trans (map_zero _).symm))
  have hp := (coefT_eq_zero_iff P hFull s j _).1 hc
  obtain ⟨t, ht⟩ := (mem_ker_projLev_iff s _).1 (congrArg Subtype.val hp)
  have hx0 : x0 = (2 : ℤ_[2]) ^ s • ofCondZero (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
      (tateKummerZ_cocycle _ hFull (P.pl j))
      (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
        (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t) := by
    refine Subtype.ext (Subtype.ext (funext fun z => ?_))
    have hz : z = default := Subsingleton.elim _ _
    rw [hz]
    exact ht.symm
  rw [hx0, one_tmul_two_pow_smul]

open scoped Classical in
include hFull in
/-- **The elements of `Z_q ⊔ B¹` are cocycles vanishing on inertia.** PROVED. -/
theorem mem_sup_ur (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (z : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hz : z ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))) :
    contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 z = 0 ∧
      ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
        evAt S ((Ecurve ℓ).baseChange C.K) z σ = 0 := by
  obtain ⟨y, hy, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨c, rfl⟩ := hb
  have hyd := tateKummerZ_cocycle _ hFull (P.pl j) y hy
  refine ⟨by rw [map_add, hyd, contD_contD, add_zero], fun σ hσ => ?_⟩
  have hyI : evAt S ((Ecurve ℓ).baseChange C.K) y σ = 0 := by
    refine Submodule.span_induction (p := fun y _ => evAt S ((Ecurve ℓ).baseChange C.K) y σ = 0)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨Q, rfl⟩
      exact hleaf Q σ hσ
    · rfl
    · intro a b _ _ ha hb
      show evAt S ((Ecurve ℓ).baseChange C.K) a σ + evAt S ((Ecurve ℓ).baseChange C.K) b σ = 0
      rw [ha, hb, add_zero]
    · intro a b _ hb
      show a • evAt S ((Ecurve ℓ).baseChange C.K) b σ = 0
      rw [hb, smul_zero]
  have hc0 : c = constCochain (cfun c Fin.elim0) := Subtype.ext (funext fun x =>
    (congrArg (cfun c) (Subsingleton.elim x Fin.elim0)).trans (cfun_constCochain _ _).symm)
  have hbI : evAt S ((Ecurve ℓ).baseChange C.K)
      (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0 c) σ = 0 := by
    rw [hc0]
    refine (cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
      (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) _ (fun _ => σ)).trans ?_
    have h3 : σ • cfun c Fin.elim0 = cfun c Fin.elim0 :=
      chn_inertia_tate P hFull s hSs j σ hσ _
    rw [h3, sub_self]
  show evAt S ((Ecurve ℓ).baseChange C.K) y σ + evAt S ((Ecurve ℓ).baseChange C.K)
    (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0 c) σ = 0
  rw [hyI, hbI, add_zero]

open scoped Classical in
include hFull in
/-- **An unramified cocycle vanishing at level `s` is `2^s` times an element of `Z_q ⊔ B¹`**
(division by `2^s`, then the key lemma `hKEY`). PROVED. -/
theorem div_mem_sup (s : ℕ) (j : P.ι × Bool)
    (hKEY : ∀ u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
        (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1,
      contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0 →
      (∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
        evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0) →
      u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
    (z : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hdz : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 z = 0)
    (hzI : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) z σ = 0)
    (hzs : ∀ g : Gloc C.K (P.pl j), (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) (evAt S ((Ecurve ℓ).baseChange C.K) z g) = 0) :
    ∃ w ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)),
      z = (2 : ℤ_[2]) ^ s • w := by
  obtain ⟨w, hw⟩ := exists_two_pow_smul_cochain (P.pl j) s z (fun y => by
    have hy : y = fun _ => y 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    rw [hy]
    exact hzs (y 0))
  have hzw : z = (2 : ℤ_[2]) ^ s • w := Subtype.ext (funext hw)
  have h2 : (2 : ℤ_[2]) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have hdw : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 w =
      0 := by
    have h := hdz
    rw [hzw, map_smul] at h
    refine Subtype.ext (funext fun y => ?_)
    have hy := congrFun (congrArg Subtype.val h) y
    exact tq_eq_zero_of_smul P hFull j h2 hy
  have hwI : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) w σ = 0 := fun σ hσ => by
    have h := (hw (fun _ => σ)).symm
    have h0 : cfun z (fun _ => σ) = 0 := hzI σ hσ
    rw [h0] at h
    exact tq_eq_zero_of_smul P hFull j h2 h
  exact ⟨w, hKEY w hdw hwI, hzw⟩

open scoped Classical in
include hFull in
/-- **`H⁰` surjectivity**: every cocycle of the base-changed unramified condition in degree `0` is
the image of a cocycle of the base-changed Kummer condition. PROVED. -/
theorem h0_surjective (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hKEY : ∀ u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
        (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1,
      contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0 →
      (∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
        evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0) →
      u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
    (y0 : (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 0)
    (hy : ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1
      rfl).baseChange (Rz s) ((1 : Rz s) ⊗ₜ[StageRing s] y0) = 0) :
    ∃ x0 : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0,
      ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d 0 1
        rfl).baseChange (Rz s) ((1 : Rz s) ⊗ₜ[ℤ_[2]] x0) = 0 ∧
      (1 : Rz s) ⊗ₜ[StageRing s] chnF0 P hFull s j x0 = (1 : Rz s) ⊗ₜ[StageRing s] y0 := by
  obtain ⟨w, rfl⟩ := chnIn0_surjective P s j y0
  obtain ⟨u, hu⟩ := exists_coef_tmul P hFull s j ((1 : Rz s) ⊗ₜ[StageRing s] w)
  have hu' : coefT P hFull s j u = (1 : Rz s) ⊗ₜ[StageRing s] w := hu
  rw [LinearMap.baseChange_tmul] at hy
  change (1 : Rz s) ⊗ₜ[StageRing s]
    (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1 rfl
      (chnIn0 P s j w) = 0 at hy
  rw [chn_d_In0] at hy
  have hw1 : (1 : Rz s) ⊗ₜ[StageRing s] (frob (eUr C.K (P.place s j).1) (famX P s s j) w - w) = 0 :=
    chnIn1_bc_injective P s j (((LinearMap.baseChange_tmul _ _ _).trans hy).trans (map_zero _).symm)
  have hc : coefT P hFull s j ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u) = 0 := by
    rw [coefT_frob P hFull s hh hSs j, hu', ← one_tmul_frob_sub]
    exact hw1
  have hp := (coefT_eq_zero_iff P hFull s j _).1 hc
  have : ContinuousSub (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :=
    inferInstanceAs (ContinuousSub (TateS C.K S ((Ecurve ℓ).baseChange C.K)))
  have hall : ∀ g : Gloc C.K (P.pl j), (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) (g • u - u) = 0 :=
    proj_cocycle_eq_zero_of_frob (P.pl j) (fun g => g • u - u)
      ((continuous_id.smul continuous_const).sub continuous_const)
      (fun a b => by rw [mul_smul, smul_sub]; abel)
      (fun σ hσ => by
        have h3 : σ • u = u := chn_inertia_tate P hFull s hSs j σ hσ u
        rw [h3, sub_self])
      s hp
  let c0 := constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
    (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) u
  have hval : ∀ g : Gloc C.K (P.pl j), evAt S ((Ecurve ℓ).baseChange C.K)
      (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0 c0) g =
      g • u - u := fun g =>
    cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
      (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) u (fun _ => g)
  obtain ⟨w', hw'mem, hzw⟩ := div_mem_sup P hFull s j hKEY
    (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0 c0)
    (contD_contD 0 _)
    (fun σ hσ => by
      rw [hval]
      have h3 : σ • u = u := chn_inertia_tate P hFull s hSs j σ hσ u
      rw [h3, sub_self])
    (fun g => by rw [hval]; exact hall g)
  refine ⟨ofCondZero (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (tateKummerZ_cocycle _ hFull (P.pl j)) c0, ?_, ?_⟩
  · rw [LinearMap.baseChange_tmul]
    have hd : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d 0 1 rfl
        (ofCondZero (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
          (tateKummerZ_cocycle _ hFull (P.pl j)) c0) =
        (2 : ℤ_[2]) ^ s • ofCondOne (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
          (tateKummerZ_cocycle _ hFull (P.pl j)) ⟨w', hw'mem⟩ :=
      Subtype.ext ((cocycleCondition_d₀ _ _ _).trans hzw)
    rw [hd, one_tmul_two_pow_smul]
  · rw [chnF0_apply]
    show (1 : Rz s) ⊗ₜ[StageRing s] chnIn0 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j) u)) = _
    rw [← LinearMap.baseChange_tmul, ← LinearMap.baseChange_tmul]
    exact congrArg _ hu

open scoped Classical in
omit [(Ecurve ℓ).IsElliptic] in
/-- Evaluation of `a − d(const t)`. PROVED. -/
theorem evAt_sub_dconst (j : P.ι × Bool)
    (a : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (t : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) (g : Gloc C.K (P.pl j)) :
    evAt S ((Ecurve ℓ).baseChange C.K) (a - contD ℤ_[2] (Gloc C.K (P.pl j))
      (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0 (constCochain (k := ℤ_[2])
        (G := Gloc C.K (P.pl j)) (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t)) g =
      evAt S ((Ecurve ℓ).baseChange C.K) a g - (g • t - t) := by
  have h := cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
    (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t (fun _ => g)
  exact congrArg (evAt S ((Ecurve ℓ).baseChange C.K) a g - ·) h

open scoped Classical in
/-- **A degree-`1` element of the Kummer condition is `d c₀ + 2^s w'`** once its cochain is.
PROVED. -/
theorem x1_eq_of_sub (s : ℕ) (j : P.ι × Bool)
    (x1 : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 1)
    (c0 : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0)
    (w' : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hw' : w' ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
    (h : (condOne (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
        (tateKummerZ_cocycle _ hFull (P.pl j)) x1 : contCochain ℤ_[2] (Gloc C.K (P.pl j))
          (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1) -
        contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0 c0 =
      (2 : ℤ_[2]) ^ s • w') :
    x1 = (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d 0 1 rfl
          (ofCondZero (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
            (tateKummerZ_cocycle _ hFull (P.pl j)) c0) +
        (2 : ℤ_[2]) ^ s • ofCondOne (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
            (tateKummerZ_cocycle _ hFull (P.pl j)) ⟨w', hw'⟩ := by
  refine Subtype.ext ?_
  have e := cocycleCondition_d₀ (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (tateKummerZ_cocycle _ hFull (P.pl j))
    (ofCondZero (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
      (tateKummerZ_cocycle _ hFull (P.pl j)) c0)
  exact (eq_add_of_sub_eq' h).trans (congrArg (· + (2 : ℤ_[2]) ^ s • w') e.symm)

open scoped Classical in
include hFull in
/-- **Division of `a − d(const t)`** for an unramified cocycle `a` with `a(F̃) ≡ (F̃ − 1) t`
modulo `2^s`. PROVED. -/
theorem h1_div (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hKEY : ∀ u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
        (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1,
      contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0 →
      (∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
        evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0) →
      u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
    (a : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (t : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (hda : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 a = 0)
    (haI : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) a σ = 0)
    (hp : (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) (evAt S ((Ecurve ℓ).baseChange C.K) a
        (chnFrob (P.pl j)) - (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t) = 0) :
    ∃ w' ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)),
      a - contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
        (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
          (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t) = (2 : ℤ_[2]) ^ s • w' := by
  have hdE : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1
      (a - contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
        (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
          (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t)) = 0 :=
    LinearMap.mem_ker.1 (Submodule.sub_mem _ (LinearMap.mem_ker.2 hda)
      (LinearMap.mem_ker.2 (contD_contD 0 _)))
  have hevE := evAt_sub_dconst P j a t
  have hIE : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K)
        (a - contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
          (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
            (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t)) σ = 0 := fun σ hσ => by
    rw [hevE, haI σ hσ]
    have h4 : σ • t = t := chn_inertia_tate P hFull s hSs j σ hσ t
    rw [h4, sub_self, sub_zero]
  have hcu : Continuous fun g : Gloc C.K (P.pl j) => evAt S ((Ecurve ℓ).baseChange C.K)
      (a - contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
        (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
          (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t)) g :=
    (mem_contCochain.1 (a - contD ℤ_[2] (Gloc C.K (P.pl j))
      (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0 (constCochain (k := ℤ_[2])
        (G := Gloc C.K (P.pl j)) (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t)).2).comp
      (continuous_pi fun _ => continuous_id)
  have hF : (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) (evAt S ((Ecurve ℓ).baseChange C.K)
        (a - contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
          (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
            (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t)) (chnFrob (P.pl j))) = 0 := by
    rw [hevE]
    exact hp
  have hall := proj_cocycle_eq_zero_of_frob (P.pl j) _ hcu (chn_cocycle _ hdE) hIE s hF
  exact div_mem_sup P hFull s j hKEY _ hdE hIE hall

open scoped Classical in
include hFull in
/-- **The core of `H¹` injectivity**: a cocycle `x₁` of `Z_q ⊔ B¹` with
`x₁(F̃) ≡ (F̃ − 1) t (mod 2^s)` is `d(const t)` plus `2^s` times an element of `Z_q ⊔ B¹`. PROVED. -/
theorem h1_core (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hKEY : ∀ u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
        (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1,
      contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0 →
      (∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
        evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0) →
      u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
    (x1 : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 1)
    (t : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (hp : (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) (chnEv1 _ _ (chnFrob (P.pl j)) x1 -
        (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t) = 0) :
    ∃ w' : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1,
      ∃ hw' : w' ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)),
      x1 = (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d 0 1 rfl
          (ofCondZero (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
            (tateKummerZ_cocycle _ hFull (P.pl j)) (constCochain (k := ℤ_[2])
              (G := Gloc C.K (P.pl j)) (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t)) +
        (2 : ℤ_[2]) ^ s • ofCondOne (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
            (tateKummerZ_cocycle _ hFull (P.pl j)) ⟨w', hw'⟩ := by
  have hd1 := (mem_sup_ur P hFull s hSs j hleaf _
    (condOne (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
      (tateKummerZ_cocycle _ hFull (P.pl j)) x1).2).1
  have hI1 := (mem_sup_ur P hFull s hSs j hleaf _
    (condOne (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
      (tateKummerZ_cocycle _ hFull (P.pl j)) x1).2).2
  obtain ⟨w', hw'mem, hzw⟩ := h1_div P hFull s hSs j hKEY _ t hd1 hI1 hp
  exact ⟨w', hw'mem, x1_eq_of_sub P hFull s j x1 _ w' hw'mem hzw⟩

open scoped Classical in
include hFull in
/-- **`H¹` injectivity**: a cocycle of the base-changed Kummer condition in degree `1` whose image
is a coboundary is a coboundary. PROVED. -/
theorem h1_injective (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hKEY : ∀ u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
        (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1,
      contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0 →
      (∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
        evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0) →
      u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
    (x1 : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 1)
    (y0 : (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 0)
    (hxy : (1 : Rz s) ⊗ₜ[StageRing s] chnF1 P hFull s j x1 =
      ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1
        rfl).baseChange (Rz s) ((1 : Rz s) ⊗ₜ[StageRing s] y0)) :
    ∃ x0 : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0,
      ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d 0 1
        rfl).baseChange (Rz s) ((1 : Rz s) ⊗ₜ[ℤ_[2]] x0) = (1 : Rz s) ⊗ₜ[ℤ_[2]] x1 := by
  obtain ⟨w, rfl⟩ := chnIn0_surjective P s j y0
  obtain ⟨t, ht⟩ := exists_coef_tmul P hFull s j ((1 : Rz s) ⊗ₜ[StageRing s] w)
  have ht' : coefT P hFull s j t = (1 : Rz s) ⊗ₜ[StageRing s] w := ht
  rw [LinearMap.baseChange_tmul] at hxy
  change _ = (1 : Rz s) ⊗ₜ[StageRing s]
    (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1 rfl
      (chnIn0 P s j w) at hxy
  rw [chn_d_In0, chnF1_apply] at hxy
  have h1 : coefT P hFull s j (chnEv1 _ _ (chnFrob (P.pl j)) x1) =
      (1 : Rz s) ⊗ₜ[StageRing s] (frob (eUr C.K (P.place s j).1) (famX P s s j) w - w) :=
    chnIn1_bc_injective P s j (((LinearMap.baseChange_tmul _ _ _).trans hxy).trans
      (LinearMap.baseChange_tmul _ _ _).symm)
  have h2 : coefT P hFull s j ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t) =
      (1 : Rz s) ⊗ₜ[StageRing s] (frob (eUr C.K (P.place s j).1) (famX P s s j) w - w) := by
    rw [coefT_frob P hFull s hh hSs j, ht', ← one_tmul_frob_sub]
  have h3 : coefT P hFull s j (chnEv1 _ _ (chnFrob (P.pl j)) x1 -
      (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t) = 0 := by
    rw [map_sub, h1, h2, sub_self]
  have hp := (coefT_eq_zero_iff P hFull s j _).1 h3
  obtain ⟨w', hw'mem, hx1⟩ := h1_core P hFull s hSs j hleaf hKEY x1 t hp
  refine ⟨ofCondZero (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (tateKummerZ_cocycle _ hFull (P.pl j)) (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
      (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t), ?_⟩
  rw [LinearMap.baseChange_tmul, hx1, TensorProduct.tmul_add, one_tmul_two_pow_smul, add_zero]

end QI

end ZInQ.Contrib.OneProof.Ms3StageInverseChain
