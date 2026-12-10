import ZInQKernel.Contrib.OneProof.Ms3StageInverseChain.ChainKey
import ZInQKernel.Contrib.LocalCoh.GoodRedTransport
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.CompKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.Local.GoodRed

/-!
# The level-`i` Kummer lift at a chain place

For a continuous `1`-cocycle `u : G_{K_q} → T₂E` vanishing on inertia, and any level `i`, there
are a local point `Q` and `e ∈ T₂E` with `u ≡ κ_Q + d e (mod 2^i)` (`exists_kummer_lift`). The
reduction of `u` mod `2^i` is an unramified class with coefficients in `E[2^i]`; it is a
Kummer class by the good-reduction form of the local Kummer theorem of the local cohomology
lane, and the comparison of the `2^i`-division point with the level-`i` term of the `2`-adic
division tower costs one more coboundary.

Combined with `mem_kummer_sup_of_lift` this gives the key lemma `mem_kummer_sup_of_ur`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseChain

open TensorProduct
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Manuscript.RC.KummerMaps (compTorsEquiv compTorsEquiv_symm_smul compCocycle
  compCocycle_apply compKummer_sub_mem_iff compGal compSepTors kann_cfun_contD)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chn_cocycle)

attribute [local instance] levTop

section Tower

/-- **The level-`n` term of a `2`-adic division tower is a `2^n`-division point.** PROVED. -/
theorem two_pow_smul_divTower {F : Type} [Field F] [DecidableEq F] {B : WeierstrassCurve F}
    {Q : B.toAffine.Point} {R : ℕ → PtAlg F B} (h : IsDivTower F B Q R) (n : ℕ) :
    (2 ^ n : ℕ) • R n = basePt F B Q := by
  induction n with
  | zero => rw [pow_zero, one_smul]; exact h.1
  | succ n ih => rw [pow_succ, mul_nsmul', h.2 n, ih]

end Tower

section Lift

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
  (q : HeightOneSpectrum (𝓞 K))

/-- The comparison `Lev_i ≃ E(K̄_q)[2^i]`. -/
abbrev levTors (i : ℕ) : Lev K S W i ≃+ TorsAlg (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i) :=
  compTorsEquiv W (2 ^ i) (hFull i) q

/-- `levTors` is Galois-equivariant. PROVED. -/
theorem levTors_smul (i : ℕ) (g : Gloc K q) (t : Lev K S W i) :
    levTors hFull q i (locMap K S q g • t) = g • levTors hFull q i t := by
  have h := compTorsEquiv_symm_smul W (2 ^ i) (hFull i) q g (levTors hFull q i t)
  rw [AddEquiv.symm_apply_apply] at h
  rw [← h, AddEquiv.apply_symm_apply]

/-- **The reduction mod `2^i` of a `T₂E`-valued cochain**, as an `E[2^i]`-valued cochain. -/
def redCochain (i : ℕ) (u : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1) :
    contCochain ℤ (Gloc K q) (TorsAlg (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i)) 1 :=
  ⟨fun x => levTors hFull q i (projLev i (cfun u x : Tq S W q)), by
    have hu : Continuous (fun x => (cfun u x : Tq S W q)) := mem_contCochain.1 u.2
    exact mem_contCochain.2 (continuous_bot.comp ((continuous_projLev i).comp hu))⟩

theorem cfun_redCochain (i : ℕ) (u : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1) (x : Fin 1 → Gloc K q) :
    cfun (redCochain hFull q i u) x = levTors hFull q i (projLev i (cfun u x : Tq S W q)) := rfl

/-- The cocycle identity survives the reduction (pointwise form). PROVED. -/
theorem levTors_cocycle_aux (i : ℕ) (g : Gloc K q) (a b c : TateS K S W)
    (h : c = locMap K S q g • a + b) :
    g • levTors hFull q i (projLev i a) - levTors hFull q i (projLev i c) +
      levTors hFull q i (projLev i b) = 0 := by
  rw [h, map_add, map_add, show (projLev i) (locMap K S q g • a) =
    locMap K S q g • projLev i a from rfl, levTors_smul]
  abel

/-- The reduction of a cocycle is a cocycle. PROVED. -/
theorem contD_redCochain (i : ℕ) (u : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1)
    (hdu : contD ℤ_[2] (Gloc K q) (Tq S W q) 1 u = 0) :
    contD ℤ (Gloc K q) (TorsAlg (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i)) 1
      (redCochain hFull q i u) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  have h1 := congrFun (kann_cfun_contD 1 (redCochain hFull q i u)) x
  refine h1.trans ?_
  rw [dFun_one_apply, cfun_redCochain, cfun_redCochain, cfun_redCochain]
  exact levTors_cocycle_aux hFull q i (x 0) _ _ _ (chn_cocycle u hdu (x 0) (x 1))

/-- **The reduction of an unramified cocycle is an unramified class.** PROVED. -/
theorem redClass_mem_unramified (i : ℕ) (u : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1)
    (hdu : contD ℤ_[2] (Gloc K q) (Tq S W q) 1 u = 0)
    (hI : ∀ σ : Gloc K q, resUr K q σ = 1 → evAt S W u σ = 0) :
    TauCeti.ContCohomology.H1pi (TauCeti.AbsoluteGaloisGroup (q.adicCompletion K))
      ((W.baseChange (q.adicCompletion K)).TorsionCoeff (2 ^ i))
      (compCocycle (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i)
        (redCochain hFull q i u) (contD_redCochain hFull q i u hdu)) ∈
      (W.baseChange (q.adicCompletion K)).unramifiedTorsionCohomology (2 ^ i) := by
  rw [WeierstrassCurve.unramifiedTorsionCohomology, AddMonoidHom.mem_ker]
  refine (TauCeti.ContCohomology.explicitRes1_mk _ _ _ _).trans ?_
  rw [TauCeti.ContCohomology.H1pi_eq_zero_iff]
  refine AddMonoidHom.mem_range.2 ⟨0, ?_⟩
  rw [map_zero]
  funext h
  rw [Pi.zero_apply, TauCeti.ContCohomology.cocyclesMap1_apply, AddMonoidHom.id_apply]
  obtain ⟨σ, hσ, hσh⟩ := h.2
  show (0 : (W.baseChange (q.adicCompletion K)).TorsionCoeff (2 ^ i)) =
    (compCocycle (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i)
    (redCochain hFull q i u) (contD_redCochain hFull q i u hdu)).1 h.1
  rw [compCocycle_apply]
  have hg : (compGal (q.adicCompletion K)).symm h.1 = σ := by
    rw [← hσh]
    exact (TauCeti.absoluteGaloisGroupRestrictEquiv (q.adicCompletion K)).symm_apply_apply σ
  rw [hg, cfun_redCochain]
  have h0 : (cfun u fun _ => σ : Tq S W q) = 0 :=
    hI σ (ZInQ.Manuscript.RC.Local.resUr_of_mem_inertia hσ)
  rw [h0]
  show (0 : (W.baseChange (q.adicCompletion K)).TorsionCoeff (2 ^ i)) =
    (compSepTors (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i)).symm
      (levTors hFull q i ((projLev i) (0 : TateS K S W)))
  rw [map_zero, map_zero, map_zero]

/-- The difference of the `2^i`-division point and the level-`i` term of the division tower is
`2^i`-torsion. -/
def towerDiff (F : Type) [Field F] [CharZero F] [DecidableEq F] (B : WeierstrassCurve F)
    [B.IsElliptic] (Q : B.toAffine.Point) (i : ℕ) : TorsAlg F B (2 ^ i) :=
  ⟨divPt F B (2 ^ i) Q - divTower F B Q i, by
    show ((2 ^ i : ℕ) : ℤ) • (divPt F B (2 ^ i) Q - divTower F B Q i) = 0
    rw [natCast_zsmul, smul_sub, nsmul_divPt, two_pow_smul_divTower (isDivTower_divTower F B Q) i,
      sub_self]⟩

open scoped Classical in
/-- The level-`i` part of the `2`-adic Kummer cocycle is the tower Kummer value. PROVED. -/
theorem tower_level_eq (i : ℕ) (Q : (W.baseChange (q.adicCompletion K)).toAffine.Point)
    (g : Gloc K q) :
    levTors hFull q i ((projLev i : TateS K S W →+ Lev K S W i)
      (evAt S W (tateKummerCocycle W hFull q Q) g)) =
      towerKummerOf (isDivTower_divTower _ _ Q) i g := by
  show levTors hFull q i ((compTorsEquiv W (2 ^ i) (hFull i) q).symm _) = _
  exact AddEquiv.apply_symm_apply _ _

/-- The reduction of `a - k - (g e - e)`. PROVED. -/
theorem lift_aux (i : ℕ) (g : Gloc K q) (a k e : TateS K S W) :
    levTors hFull q i ((projLev i : TateS K S W →+ Lev K S W i)
      (a - k - (locMap K S q g • e - e))) =
      levTors hFull q i (projLev i a) - levTors hFull q i (projLev i k) -
        (g • levTors hFull q i (projLev i e) - levTors hFull q i (projLev i e)) := by
  rw [map_sub, map_sub, map_sub, map_sub, map_sub, map_sub,
    show (projLev i) (locMap K S q g • e) = locMap K S q g • projLev i e from rfl, levTors_smul]

open scoped Classical in
/-- The final identity of the lift, at the torsion level. PROVED. -/
theorem lift_final (i : ℕ) (Q : (W.baseChange (q.adicCompletion K)).toAffine.Point)
    (g : Gloc K q) (e0 a : TorsAlg (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i))
    (ha : a = cfun (kummerCocycle (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i) Q)
      (fun _ => g) + (g • e0 - e0)) :
    a - towerKummerOf (isDivTower_divTower _ _ Q) i g -
      (g • (e0 + towerDiff (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) Q i) -
        (e0 + towerDiff (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) Q i)) = 0 := by
  subst ha
  apply Subtype.ext
  show (g • divPt _ _ (2 ^ i) Q - divPt _ _ (2 ^ i) Q) + (g • (e0 : PtAlg _ _) -
      (e0 : PtAlg _ _)) - (g • divTower _ _ Q i - divTower _ _ Q i) -
      (g • ((e0 : PtAlg _ _) + (divPt _ _ (2 ^ i) Q - divTower _ _ Q i)) -
        ((e0 : PtAlg _ _) + (divPt _ _ (2 ^ i) Q - divTower _ _ Q i))) = 0
  rw [smul_add, smul_sub]
  abel

open scoped Classical in
include hFull in
/-- **The reduction is a Kummer cocycle up to a coboundary**, by the shared local Kummer theorem
in its good-reduction form. PROVED. -/
theorem exists_redCochain_sub_kummer
    (hPf : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (hPL : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26)
    (h2 : (2 : 𝓞 K) ∉ q.asIdeal)
    (hB : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.GoodReductionV
      (W.baseChange (q.adicCompletion K)))
    (i : ℕ) (u : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1)
    (hdu : contD ℤ_[2] (Gloc K q) (Tq S W q) 1 u = 0)
    (hI : ∀ σ : Gloc K q, resUr K q σ = 1 → evAt S W u σ = 0) :
    ∃ (Q : (W.baseChange (q.adicCompletion K)).toAffine.Point)
      (e0 : TorsAlg (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i)),
      ∀ g : Gloc K q, cfun (redCochain hFull q i u) (fun _ => g) =
        cfun (kummerCocycle (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) (2 ^ i) Q)
          (fun _ => g) + (g • e0 - e0) := by
  have hcl := redClass_mem_unramified hFull q i u hdu hI
  rw [← ZInQ.Contrib.LocalCoh.range_kummerMap_eq_unramifiedTorsionCohomology_of_goodReductionV
    q hPf hPL q28 h2 _ hB i] at hcl
  obtain ⟨Q, hQ⟩ := AddMonoidHom.mem_range.1 hcl
  have hm : IsUnit ((2 ^ i : ℕ) : q.adicCompletion K) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (pow_ne_zero _ two_ne_zero))
  have hsub := (compKummer_sub_mem_iff (q.adicCompletion K) (W.baseChange (q.adicCompletion K))
    (2 ^ i) hm (redCochain hFull q i u) (contD_redCochain hFull q i u hdu) Q).2 hQ
  obtain ⟨c0, hc0⟩ := LinearMap.mem_range.1 hsub
  refine ⟨Q, cfun c0 Fin.elim0, fun g => ?_⟩
  have hc0' : c0 = constCochain (cfun c0 Fin.elim0) := Subtype.ext (funext fun x =>
    (congrArg (cfun c0) (Subsingleton.elim x Fin.elim0)).trans (cfun_constCochain _ _).symm)
  have hv := congrArg (fun z => cfun z (fun _ => g)) hc0
  simp only at hv
  rw [hc0', cfun_contD_constCochain] at hv
  exact eq_add_of_sub_eq' hv.symm

open scoped Classical in
include hFull in
/-- **The level-`i` Kummer lift.** For a continuous `1`-cocycle `u : G_{K_q} → T₂E` vanishing on
inertia, at a place `q ∤ 2` of good reduction, there are a local point `Q` and `e ∈ T₂E` with
`u ≡ κ_Q + d e` modulo `2^i`. PROVED from the shared local Kummer theorem. -/
theorem exists_kummer_lift
    (hPf : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (hPL : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26)
    (h2 : (2 : 𝓞 K) ∉ q.asIdeal)
    (hB : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.GoodReductionV
      (W.baseChange (q.adicCompletion K)))
    (i : ℕ) (u : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1)
    (hdu : contD ℤ_[2] (Gloc K q) (Tq S W q) 1 u = 0)
    (hI : ∀ σ : Gloc K q, resUr K q σ = 1 → evAt S W u σ = 0) :
    ∃ (Q : (W.baseChange (q.adicCompletion K)).toAffine.Point) (e : Tq S W q),
      ∀ g : Gloc K q, (projLev i : TateS K S W →+ Lev K S W i)
        (evAt S W u g - evAt S W (tateKummerCocycle W hFull q Q) g - (g • e - e)) = 0 := by
  have hT : HasFullTwoTorsion K S W := ⟨hFull⟩
  obtain ⟨Q, e0, hQ⟩ := exists_redCochain_sub_kummer hFull q hPf hPL q28 h2 hB i u hdu hI
  obtain ⟨et, het⟩ := projLev_surjective (S := S) (W := W) i ((levTors hFull q i).symm
    (e0 + towerDiff (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) Q i))
  refine ⟨Q, et, fun g => (levTors hFull q i).injective ?_⟩
  rw [map_zero]
  refine (lift_aux hFull q i g _ _ _).trans ?_
  rw [het, AddEquiv.apply_symm_apply, tower_level_eq hFull q i Q g]
  exact lift_final q i Q g e0 _ (hQ g)

end Lift

section Chain

open ZInQ.Contrib.OneProof.Ms7Mx.E4 (TateKummerUnramifiedAt)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

/-- A place containing an odd rational prime does not contain `2`. PROVED. -/
theorem two_not_mem_of_prime_mem {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpv : (p : 𝓞 K) ∈ v.asIdeal) : (2 : 𝓞 K) ∉ v.asIdeal := by
  intro h2
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * 2 + b * p = 1 := by
    have := Nat.gcd_eq_gcd_ab 2 p
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact ⟨Nat.gcdA 2 p, Nat.gcdB 2 p, by rw [this]; push_cast; ring⟩
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
    have : ((a : 𝓞 K) * 2 + (b : 𝓞 K) * (p : 𝓞 K)) = 1 := by exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) hab
    rw [← this]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ h2) (v.asIdeal.mul_mem_left _ hpv)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

open scoped Classical in
include hFull in
/-- **KEY at a chain place.** At a place `q = P.pl j` over a rational prime `p ∤ 6ℓ`, every
continuous `1`-cocycle `G_{K_q} → T₂E` vanishing on inertia lies in the Kummer condition
`Z_q ⊔ B¹`. PROVED (modulo the three named local duality inputs of the shared local Kummer
theorem). -/
theorem mem_kummer_sup_of_ur (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hμ : chainMu P S j ≠ 0)
    (hPf : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (hPL : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26)
    {p : ℕ} (hp : p.Prime) (hpv : (p : 𝓞 C.K) ∈ (P.pl j).asIdeal) (hgood : ¬ (p : ℤ) ∣ 6 * ℓ)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0)
    (hI : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0) :
    u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hgood ⟨3 * ℓ, by push_cast; ring⟩
  have h2 := two_not_mem_of_prime_mem (P.pl j) hp hp2 hpv
  have hB := ZInQ.Contrib.OneProof.Ms7Mx.CalB.Local.goodReductionV_baseChange ℓ (P.pl j) hp hpv hgood
  exact mem_kummer_sup_of_lift P hFull s hSs j hleaf hμ u hdu hI
    (exists_kummer_lift hFull (P.pl j) hPf hPL q28 h2 hB _ u hdu hI)

end Chain

end ZInQ.Contrib.OneProof.Ms3StageInverseChain
