import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.Kummer
import ZInQKernel.Contrib.OneProof.Ms4Address.Presentation

/-!
# clrIn-univ, relaxed branch: the supplier at a chain address

Manuscript `diophantine_zq.tex`, tex 2720–2741, 3433–3436, 3455–3498, 4142–4146. At an address `x`
with an unused prime, main's staged presentation `P_x := stagedPresentationOf I` (from the genuine
inputs `I`) supplies the hypotheses of `specFlatHom` for the universal relaxed presentation `U` over
the same moving character:

* **`stagedPresentationOf_S_eq`**: `P_x.S s = U.S₀ s` — the places above the used graph primes
  (`placesOf (F.h x)`) and the split pairs over the unused ones (`range chainPlace`) together are
  the places above all graph primes (`placesOf_h_union_chain`);
* `hPkS`, `hPkP`, `hW₀`, `hα`, `hfixP` (below).

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

section Support

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}

/-- `q ∣ q*` in `ℤ`. Kind: PROVED. -/
theorem dvd_qstar (q : ℕ) : (q : ℤ) ∣ qstar q :=
  Dvd.intro_left _ rfl

/-- A place containing `q*` contains `q`. Kind: PROVED. -/
theorem mem_of_qstar_mem (q : ℕ) (v : HeightOneSpectrum (𝓞 C.K))
    (h : (((qstar q : ℤ) : 𝓞 C.K)) ∈ v.asIdeal) : (((q : ℤ) : 𝓞 C.K)) ∈ v.asIdeal := by
  have h2 := v.asIdeal.mul_mem_left ((-1 : 𝓞 C.K) ^ ((q - 1) / 2)) h
  have e : ((-1 : 𝓞 C.K) ^ ((q - 1) / 2)) * (((qstar q : ℤ) : 𝓞 C.K)) = ((q : ℤ) : 𝓞 C.K) := by
    simp only [qstar, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [e] at h2
  exact h2

/-- **The places above `h_x` are the places above the used graph primes.** Kind: PROVED. -/
theorem mem_placesOf_h_iff (v : HeightOneSpectrum (𝓞 C.K)) :
    v ∈ placesOf C.K (F.h x) ↔
      ∃ q ∈ F.Q, F.lam q x ≠ 0 ∧ (((q : ℤ) : 𝓞 C.K)) ∈ v.asIdeal := by
  have hcast : (((F.h x : ℤ) : 𝓞 C.K)) =
      ∏ q ∈ F.Q, (((qstar q : ℤ) : 𝓞 C.K)) ^ (F.lam q x).val := by
    simp only [Family.h, Int.cast_prod, Int.cast_pow]
  constructor
  · intro hv
    change (((F.h x : ℤ) : 𝓞 C.K)) ∈ v.asIdeal at hv
    rw [hcast] at hv
    obtain ⟨q, hq, hmem⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).1 hv
    refine ⟨q, hq, ?_, ?_⟩
    · intro h0
      rw [h0, ZMod.val_zero, pow_zero] at hmem
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hmem)
    · exact mem_of_qstar_mem q v (v.isPrime.mem_of_pow_mem _ hmem)
  · rintro ⟨q, hq, hl, hmem⟩
    change (((F.h x : ℤ) : 𝓞 C.K)) ∈ v.asIdeal
    have hval : (F.lam q x).val ≠ 0 := fun h => hl ((ZMod.val_eq_zero _).1 h)
    have hd : (q : ℤ) ∣ F.h x := by
      unfold Family.h
      exact (dvd_qstar q).trans ((dvd_pow_self _ hval).trans (Finset.dvd_prod_of_mem _ hq))
    exact v.asIdeal.mem_of_dvd ((Int.castRingHom (𝓞 C.K)).map_dvd hd) hmem

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **A place above an unused graph prime is a chain place.** Kind: PROVED. -/
theorem mem_range_chainPlace (q : ℕ) (hqU : q ∈ unusedAt F x) (v : HeightOneSpectrum (𝓞 C.K))
    (hv : (((q : ℤ) : 𝓞 C.K)) ∈ v.asIdeal) :
    v ∈ Set.range (chainPlace (x := x) G) := by
  have hqQ : q ∈ F.Q := (mem_unusedAt.mp hqU).1
  obtain ⟨p, hp⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hqU)
  have hidx : idxPrime (x := x) p = q := hp
  have hle : (G.C.𝔭 (G.o q)).asIdeal * (G.C.𝔭bar (G.o q)).asIdeal ≤ v.asIdeal := by
    rw [orient_mul G hqQ, Ideal.span_le, Set.singleton_subset_iff]
    exact hv
  have eqOf : ∀ w : HeightOneSpectrum (𝓞 C.K), w.asIdeal ≤ v.asIdeal → w = v := fun w hw =>
    HeightOneSpectrum.ext ((w.isMaximal).eq_of_le v.isPrime.ne_top hw)
  rcases v.isPrime.mul_le.1 hle with h | h
  · refine ⟨(p, false), ?_⟩
    change G.C.𝔭 (G.o (idxPrime p)) = v
    rw [hidx]
    exact eqOf _ h
  · refine ⟨(p, true), ?_⟩
    change G.C.𝔭bar (G.o (idxPrime p)) = v
    rw [hidx]
    exact eqOf _ h

/-- **The places above the used primes and the chain places are the places above all graph
primes** (tex 3433–3436, 4142–4146). Kind: PROVED. -/
theorem placesOf_h_union_chain :
    placesOf C.K (F.h x) ∪ Set.range (chainPlace (x := x) G) =
      ⋃ q ∈ F.Q, placesOf C.K (q : ℤ) := by
  ext v
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (hv | ⟨j, rfl⟩)
    · obtain ⟨q, hq, -, hmem⟩ := (mem_placesOf_h_iff (x := x) v).1 hv
      exact ⟨q, hq, hmem⟩
    · exact ⟨idxPrime j.1, (mem_unusedAt.mp (idxPrime_mem j.1)).1, chainPlace_mem G j⟩
  · rintro ⟨q, hq, hmem⟩
    by_cases hl : F.lam q x = 0
    · exact Or.inr (mem_range_chainPlace q (mem_unusedAt.mpr ⟨hq, hl⟩) v hmem)
    · exact Or.inl ((mem_placesOf_h_iff (x := x) v).2 ⟨q, hq, hl, hmem⟩)

variable [(Ecurve ℓ).IsElliptic] (I : PresentationInputs (D := D) (x := x) G)
  (U : RelaxedUnivPres C D F G.toFamily)

/-- **The presentation's support is the universal support** (tex 3433–3436). Kind: PROVED. -/
theorem stagedPresentationOf_S_eq (s : ℕ) : (stagedPresentationOf I).S s = U.S₀ s := by
  rw [U.hS₀ s, ← placesOf_h_union_chain (x := x) (G := G)]
  change pinnedSupport ℓ (F.h x) (G.toFamily.Sr s) ∪ Set.range (chainPlace (x := x) G) = _
  ext v
  simp only [pinnedSupport, Set.mem_union]
  tauto

/-- `U.Pk ⊆ P_x.S₀ s`. Kind: PROVED. -/
theorem stagedPresentationOf_hPkS (s : ℕ) : U.Pk ⊆ (stagedPresentationOf I).S₀ s := by
  rw [U.hPk, stagedPresentationOf_S₀]
  intro v hv
  simp only [pinnedSupport, Set.mem_union]
  exact Or.inl (Or.inl hv)

/-- `P_x.Pk = U.Pk`. Kind: PROVED. -/
theorem stagedPresentationOf_hPkP : (stagedPresentationOf I).Pk = U.Pk :=
  U.hPk.symm

end Support

/-! ### The square root of `h_x` above `2N` -/

section Fix

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage)

/-- `-1 ≠ 1` in `A_2 = (ℤ/4)[t]/t²`. Kind: PROVED. -/
theorem acoef_two_neg_one_ne_one : (-1 : Acoef 2) ≠ 1 := by
  intro h
  let φ : (Polynomial (ZMod (2 ^ 2)) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod (2 ^ 2))) ^ 2})
      →+* ZMod (2 ^ 2) :=
    Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp)
  have h2 := congrArg φ h
  rw [map_neg, map_one] at h2
  exact absurd h2 (by decide)

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (U : RelaxedUnivPres C D F Ψ)

/-- **Above `2N`, the decomposition groups fix every square root of `h_x` over `K_{S₀ 2}`**, from
the triviality of the universal character there at the stage `2` (tex 3433–3440: at `A_2`,
`-1 ≠ 1`). Kind: PROVED. -/
theorem galS_fixed_of_loc2N (x : Addr F.b) (sq : F.Q → KS C.K (U.S₀ 2))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ 2)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hloc : U.Loc2NHypR 2 (U.famCharR 2 sq hsq hsq0))
    (r : KS C.K (U.S₀ 2)) (hr : r ^ 2 = algebraMap C.K (KS C.K (U.S₀ 2)) ((F.h x : ℤ) : C.K))
    (hr0 : r ≠ 0) (v : Places C.K (U.S₀ 2)) (hv : v.1 ∈ U.Pk) (g : Gloc C.K v.1) :
    galS C.K (U.S₀ 2) (locMap C.K (U.S₀ 2) v.1 g) r = r := by
  have h1 := alphaR_eq_alphaAt U x 2 _ hloc v hv g
  have h2 : alphaAt U x 2 (U.famCharR 2 sq hsq hsq0) (locMap C.K (U.S₀ 2) v.1 g) =
      alphaStage 2 r hr hr0 (U.ξ 2) (U.ψf 2 2) (locMap C.K (U.S₀ 2) v.1 g) :=
    ZInQ.Contrib.OneProof.MsFamilySelmer.signEval_famChar_alphaStage F sq hsq hsq0 2 (U.ξ 2)
      (U.ψf 2 2) x r hr hr0 _
  rw [h2] at h1
  change alphaStage 2 (1 : KS C.K (U.S₀ 2)) (one_sq_KS _) one_ne_zero (U.ξ 2) (U.ψf 2 2) _ = _
    at h1
  simp only [alphaStage, charMul_apply, MonoidHom.comp_apply, quadChar_one_KS, map_one,
    one_mul] at h1
  have h3 : intUnitsTo (Acoef 2) (quadChar r hr hr0 (locMap C.K (U.S₀ 2) v.1 g)) = 1 := by
    refine mul_right_cancel (b := U.ψf 2 2 (U.ξ 2 (locMap C.K (U.S₀ 2) v.1 g))) ?_
    rw [one_mul]
    exact h1.symm
  by_contra hne
  have h4 : quadChar r hr hr0 (locMap C.K (U.S₀ 2) v.1 g) = -1 := by
    simp only [quadChar, MonoidHom.coe_mk, OneHom.coe_mk, hne, ite_false]
  rw [h4] at h3
  have h5 := congrArg Units.val h3
  simp only [intUnitsTo, Units.coe_map, Units.val_neg, Units.val_one, MonoidHom.coe_ofClass,
    RingHom.toMonoidHom_eq_coe, map_neg, map_one] at h5
  exact acoef_two_neg_one_ne_one h5

variable {x : Addr F.b} (sq2 : F.Q → KS C.K (U.S₀ 2))
  (hsq2 : ∀ q : F.Q, sq2 q ^ 2 = algebraMap C.K (KS C.K (U.S₀ 2)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq20 : ∀ q : F.Q, sq2 q ≠ 0)

/-- **The square root `∏ √q*^{λ_q(x)}` of `h_x` over `K_{S₀ 2}`.** Kind: definition. -/
def rootX : KS C.K (U.S₀ 2) := ∏ q : F.Q, sq2 q ^ (F.lam q x).val

include hsq2 in
theorem rootX_sq :
    rootX U (x := x) sq2 ^ 2 = algebraMap C.K (KS C.K (U.S₀ 2)) ((F.h x : ℤ) : C.K) := by
  unfold rootX
  rw [← Finset.prod_pow]
  have e : ∀ q : F.Q, (sq2 q ^ (F.lam q x).val) ^ 2 =
      algebraMap C.K (KS C.K (U.S₀ 2)) (((qstar (q : ℕ) : ℤ) : C.K) ^ (F.lam q x).val) :=
    fun q => by rw [← pow_mul, mul_comm, pow_mul, hsq2 q, map_pow]
  rw [Finset.prod_congr rfl (fun q _ => e q), ← map_prod]
  congr 1
  simp only [Family.h, Int.cast_prod, Int.cast_pow]
  exact Finset.prod_coe_sort F.Q (fun q => ((qstar q : ℤ) : C.K) ^ (F.lam q x).val)

include hsq20 in
theorem rootX_ne : rootX U (x := x) sq2 ≠ 0 :=
  (IsUnit.prod_iff.2 fun q _ => (isUnit_iff_ne_zero.2 (hsq20 q)).pow _).ne_zero

end Fix

/-! ### The supplier package -/

section Package

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] RelaxedUnivPres.instFintype RelaxedUnivPres.instDecEq
  RelaxedUnivPres.fullInst RelaxedUnivPres.isOpenKer_alphaR RelaxedUnivPres.isOpenKer_alphaShapR
  RelaxedUnivPres.mcoefModuleR RelaxedUnivPres.mcoefSMulCommR
  RelaxedUnivPres.mcoefContinuousConstSMulR RelaxedUnivPres.isOpenKer_famCharR
attribute [local instance] isOpenKer_alphaAt mcoefModuleX mcoefSMulCommX mcoefContinuousConstSMulX

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : PresentationInputs (D := D) (x := x) G) (U : RelaxedUnivPres C D F G.toFamily)
  (sq2 : F.Q → KS C.K (U.S₀ 2))
  (hsq2 : ∀ q : F.Q, sq2 q ^ 2 = algebraMap C.K (KS C.K (U.S₀ 2)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq20 : ∀ q : F.Q, sq2 q ≠ 0) (hloc2 : U.Loc2NHypR 2 (U.famCharR 2 sq2 hsq2 hsq20))

include hloc2 in
/-- **`hfixP` for `P_x`**: above `2N` the decomposition groups fix the local square root of `h_x`
(two square roots differ by a sign; `rootX` is fixed by `galS_fixed_of_loc2N`). Kind: PROVED. -/
theorem hfixP_of (s : ℕ) :
    ∀ v : Places C.K ((stagedPresentationOf I).S s), v.1 ∈ U.Pk →
      ∀ σ : Field.absoluteGaloisGroup (v.1.adicCompletion C.K),
        σ.toAlgHom (localSqrt ((stagedPresentationOf I).sh s) v.1) =
          localSqrt ((stagedPresentationOf I).sh s) v.1 := by
  intro v hv σ
  have hv2 : v.1 ∈ U.S₀ 2 := by
    rw [U.hS₀ 2]
    exact Or.inl (Or.inl (by rw [← U.hPk]; exact hv))
  have hfix := galS_fixed_of_loc2N U x sq2 hsq2 hsq20 hloc2 (rootX U (x := x) sq2)
    (rootX_sq U sq2 hsq2) (rootX_ne U sq2 hsq20) ⟨v.1, hv2⟩ hv σ
  have hz : σ.toAlgHom (localSqrt (rootX U (x := x) sq2) v.1) =
      localSqrt (rootX U (x := x) sq2) v.1 := by
    have e := embS_locMap C.K (U.S₀ 2) v.1 σ (rootX U (x := x) sq2)
    rw [hfix] at e
    exact e.symm
  have e := (localSqrt_sq _ ((stagedPresentationOf I).hs s) v.1).trans
    (localSqrt_sq _ (rootX_sq U sq2 hsq2) v.1).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · rw [h]
    exact hz
  · rw [h, map_neg, hz]

variable (s : ℕ) (sq : F.Q → KS C.K (U.S₀ s))
  (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ q : F.Q, sq q ≠ 0)

/-- **`hα` for `P_x`**: the address character is the inflated stage character of `P_x`.
Kind: PROVED. -/
theorem hα_of :
    alphaAt U x s (U.famCharR s sq hsq hsq0) =
      ((stagedPresentationOf I).alphaF s s).comp (inflMap C.K
        (hPS U s (stagedPresentationOf I) (stagedPresentationOf_S_eq I U s))).toMonoidHom := by
  have hψ : (stagedPresentationOf I).ψf s s = U.ψf s s :=
    ((stagedPresentationOf I).hψf s).trans (U.hψf s).symm
  rw [alphaAt_eq_inflate U x s sq hsq hsq0
    (hPS U s (stagedPresentationOf I) (stagedPresentationOf_S_eq I U s))
    ((stagedPresentationOf I).sh s) ((stagedPresentationOf I).hs s)
    ((stagedPresentationOf I).hs0 s) ((stagedPresentationOf I).ξ s) ?_]
  · rw [StagedPresentation.alphaF, hψ]
  · ext τ
    exact congrArg (fun t => G.toFamily.ψ s t) (inflMap_comp _ _ τ)

variable (hloc : U.Loc2NHypR s (U.famCharR s sq hsq hsq0))

/-- **The supplier package** (tex 3433–3440, 3455–3498, 4142–4146): at an address with an unused
prime, the address complex of the universal relaxed family is the old-full complex of main's staged
presentation `P_x = stagedPresentationOf I`, degreewise (`specFlatHomPx_bijective`). The only
inputs beyond the relaxed source's own data (`sq`, `hloc` at the stages `s` and `2`) are the genuine
inputs `I`. Kind: definition. -/
def specFlatHomPx :
    GHom (specCx U x s (U.famCharR s sq hsq hsq0) hloc) (flatD (stagedPresentationOf I) s) :=
  have _hfull := (stagedPresentationOf I).full s
  specFlatHom U s _ hloc (stagedPresentationOf I) (stagedPresentationOf_S_eq I U s)
    (HasFullTwoTorsion.full s)
    (hα_of I U s sq hsq hsq0) (stagedPresentationOf_hPkS I U s) (stagedPresentationOf_hPkP I U)
    (kumOf U s _ hloc (stagedPresentationOf I) (stagedPresentationOf_S_eq I U s)
      (HasFullTwoTorsion.full s)
      (hα_of I U s sq hsq hsq0) (stagedPresentationOf_hPkS I U s) (stagedPresentationOf_hPkP I U)
      (hfixP_of I U sq2 hsq2 hsq20 hloc2 s))

/-- **The supplier package is bijective in each degree.** Kind: PROVED. -/
theorem specFlatHomPx_bijective (n : ℤ) :
    Function.Bijective
      ((specFlatHomPx (I := I) (U := U) (sq2 := sq2) (hsq2 := hsq2) (hsq20 := hsq20)
        (hloc2 := hloc2) (s := s) (sq := sq) (hsq := hsq) (hsq0 := hsq0) (hloc := hloc)).f
        n n rfl) :=
  specFlatHom_bijective U s _ hloc (stagedPresentationOf I) (stagedPresentationOf_S_eq I U s) _ _
    _ _ _ n

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
