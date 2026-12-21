import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaGen
import ZInQKernel.Contrib.OneProof.Ms4Address.Presentation
import ZInQKernel.Contrib.RC53Assist.StagePrimes.Arithmetic
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeStaged
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusDet
import ZInQKernel.Contrib.CloudB3E1RingClass.ClassGen
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_E9_MovingSplit
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Adapter
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.LevelGuard

/-!
# si: the per-stage switch data at the chain support (S8 item (h))

Manuscript `diophantine_zq.tex`, tex 4142–4146 (the chain places and the split pairs), tex 2729–2731
(the moving support), tex 5315–5318 (the matching of the places).

The hypothesis `hsw` of `SmIota.si_genuine`, at the chain support `S = P_K ∪ {chain places}`, from
the presentation, the moving primes split in `K` (`MovingPrimesSplit`) and `h_x = 1`:

* `frobQFixes_of_two_places` (PROVED, general): a prime `r ∤ disc K` with two places above it in a
  quadratic `K` is fixed by its Frobenius (`frobQ r` acts trivially on `K`);
* `mul_eq_span_of_two_places` (PROVED, general): the two places above such a prime multiply to `(r)`;
* `SmIotaSw.chainConj` (definition): the stage's actual conjugation over the chain support (the
  chain support is stable: `placesTwoN_conj_iff`, the split pairs `P.places`);
* **`hsw_chainSupport`** (PROVED): `hsw` at `S = P.Pk ∪ range P.pl`;
* `hsw_stagedPresentationOf` (PROVED): at the produced presentation, from `h_x = 1`,
  `MovingPrimesSplit` and `r_s ∤ disc K`; `not_dvd_discr_coreCharKNB` (PROVED): the latter at the
  headline's core character;
* **`hsw_corePIKNB`** (PROVED; kit rule 15, headline-kind data): at the headline's presentation
  inputs `corePIKNB` at address `0` (nonempty chain, `F.Q ≠ ∅`), every stage set.

Kinds: definitions and PROVED.
-/

noncomputable section

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIotaSw

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (srcIdx)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms4Address (placesTwoN_conj_iff not_mem_of_not_dvd)

/-! ### Two places above a prime of a quadratic field -/

section Quadratic

variable {K : Type} [Field K] [NumberField K]

/-- **The two places above a prime with two places multiply to `(r)`** (norms). PROVED. -/
theorem mul_eq_span_of_two_places (h2 : Module.finrank ℚ K = 2) {r : ℕ} (hr : r.Prime)
    (w w' : HeightOneSpectrum (𝓞 K)) (hw : ((r : ℤ) : 𝓞 K) ∈ w.asIdeal)
    (hw' : ((r : ℤ) : 𝓞 K) ∈ w'.asIdeal) (hne : w ≠ w') :
    w.asIdeal * w'.asIdeal = Ideal.span {((r : ℤ) : 𝓞 K)} := by
  have hw0 : ((r : ℕ) : 𝓞 K) ∈ w.asIdeal := by rw [← Int.cast_natCast]; exact hw
  have hw0' : ((r : ℕ) : 𝓞 K) ∈ w'.asIdeal := by rw [← Int.cast_natCast]; exact hw'
  have hc := ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.card_residue_of_two_places
    (le_of_eq h2) r hr w w' hw0 hw0' hne
  have hc' := ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.card_residue_of_two_places
    (le_of_eq h2) r hr w' w hw0' hw0 (Ne.symm hne)
  have hne' : w.asIdeal ≠ w'.asIdeal := fun h => hne (HeightOneSpectrum.ext h)
  have hcop := w.isMaximal.coprime_of_ne w'.isMaximal hne'
  have hinf : w.asIdeal * w'.asIdeal = w.asIdeal ⊓ w'.asIdeal := Ideal.mul_eq_inf_of_coprime hcop
  have hle : Ideal.span {((r : ℤ) : 𝓞 K)} ≤ w.asIdeal * w'.asIdeal := by
    rw [hinf, Ideal.span_singleton_le_iff_mem]
    exact ⟨hw, hw'⟩
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hnr : Ideal.absNorm (Ideal.span {((r : ℤ) : 𝓞 K)}) = r ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have e : ((r : ℤ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (r : ℤ) := (eq_intCast (algebraMap ℤ (𝓞 K)) _).symm
    rw [e, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, h2]
    simp
  have hnw : Ideal.absNorm w.asIdeal = r := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hc
  have hnw' : Ideal.absNorm w'.asIdeal = r := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hc'
  have hJ1 : Ideal.absNorm J = 1 := by
    have := congrArg Ideal.absNorm hJ
    rw [map_mul, map_mul, hnr, hnw, hnw'] at this
    have hr0 : r * r ≠ 0 := Nat.mul_ne_zero hr.ne_zero hr.ne_zero
    rw [sq] at this
    exact (Nat.mul_eq_left hr0).mp this.symm
  rw [Ideal.absNorm_eq_one_iff.mp hJ1, Ideal.mul_top] at hJ
  exact hJ.symm

/-- **A prime with two places above it in a quadratic field is fixed by its Frobenius**
(decomposition): `frobQ r` acts on `K` as an automorphism; if it were the nontrivial one, `(r)`
would be prime in `𝓞 K` (`inert_of_nontrivial_rational_frobenius`), against the two places.
PROVED. -/
theorem frobQFixes_of_two_places {E : WeierstrassCurve ℚ} (C : TateCoef E)
    (h2 : Module.finrank ℚ C.K = 2) {r : ℕ} (hr : r.Prime) (hd : ¬ (r : ℤ) ∣ NumberField.discr C.K)
    (w w' : HeightOneSpectrum (𝓞 C.K)) (hw : ((r : ℤ) : 𝓞 C.K) ∈ w.asIdeal)
    (hw' : ((r : ℤ) : 𝓞 C.K) ∈ w'.asIdeal) (hne : w ≠ w') :
    FrobQFixes C r := by
  have : Algebra.IsQuadraticExtension ℚ C.K := ⟨h2⟩
  set g := frobQ r with hg
  let g' : AlgebraicClosure C.K ≃ₐ[ℚ] AlgebraicClosure C.K := (C.e.trans g).trans C.e.symm
  let κ : C.K ≃ₐ[ℚ] C.K := g'.restrictNormal C.K
  have hκ : ∀ x : C.K, g (C.e (algebraMap C.K (AlgebraicClosure C.K) x)) =
      C.e (algebraMap C.K (AlgebraicClosure C.K) (κ x)) := by
    intro x
    rw [AlgEquiv.restrictNormal_commutes g' C.K x]
    simp [g']
  intro x
  by_cases hid : κ.toRingEquiv = RingEquiv.refl C.K
  · have : κ x = x := by
      have := congrArg (fun f : C.K ≃+* C.K => f x) hid
      simpa using this
    rw [hκ x, this]
  · exfalso
    obtain ⟨hP, -⟩ := ZInQ.Contrib.RC53Assist.StagePrimes.inert_of_nontrivial_rational_frobenius h2
      C.e κ.toRingEquiv hid g r hr (isFrobAtC10_frobQ hr) hκ hd
    have hw0 : ((r : ℕ) : 𝓞 C.K) ∈ w.asIdeal := by rw [← Int.cast_natCast]; exact hw
    have hw0' : ((r : ℕ) : 𝓞 C.K) ∈ w'.asIdeal := by rw [← Int.cast_natCast]; exact hw'
    have hne0 : Ideal.span {((r : ℕ) : 𝓞 C.K)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hr.ne_zero
    have hM := hP.isMaximal hne0
    have e1 : Ideal.span {((r : ℕ) : 𝓞 C.K)} = w.asIdeal :=
      hM.eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hw0)
    have e2 : Ideal.span {((r : ℕ) : 𝓞 C.K)} = w'.asIdeal :=
      hM.eq_of_le w'.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hw0')
    exact hne (HeightOneSpectrum.ext (e1.symm.trans e2))

end Quadratic

/-! ### The chain support and its conjugation -/

section Chain

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family} {x : Addr Fam.b}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam x Ψ)

/-- An actual conjugation is involutive on `K`. PROVED. -/
theorem kappa_kappa {S : Set (HeightOneSpectrum (𝓞 C.K))} (Cc : ActualConj C.K S) (y : C.K) :
    Cc.κ (Cc.κ y) = y := by
  apply (algebraMap C.K (AlgebraicClosure C.K)).injective
  rw [← Cc.hτ, ← Cc.hτ, Cc.hinv]

/-- An involution conjugates places involutively. PROVED. -/
theorem conjPlace_conjPlace {κ : C.K ≃+* C.K} (hκ : ∀ y, κ (κ y) = y)
    (v : HeightOneSpectrum (𝓞 C.K)) : conjPlace κ (conjPlace κ v) = v := by
  apply HeightOneSpectrum.ext
  show Ideal.map _ (Ideal.map _ v.asIdeal) = v.asIdeal
  rw [Ideal.map_map]
  have : ((RingOfIntegers.mapRingEquiv κ : 𝓞 C.K →+* 𝓞 C.K).comp
      (RingOfIntegers.mapRingEquiv κ : 𝓞 C.K →+* 𝓞 C.K)) = RingHom.id _ := by
    ext y
    simp [RingOfIntegers.mapRingEquiv_apply, hκ]
  rw [this, Ideal.map_id]

/-- The conjugate of a chain place is a chain place (the split pairs; no pads). PROVED. -/
theorem conj_mem_range (s : ℕ) (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p)
    {v : HeightOneSpectrum (𝓞 C.K)} (hv : v ∈ Set.range P.pl) :
    conjPlace (P.Cc s).κ v ∈ Set.range P.pl := by
  obtain ⟨⟨p, b⟩, rfl⟩ := hv
  obtain ⟨i, hi, rfl⟩ := hpidx p
  have sp := P.places s i hi
  cases b
  · exact ⟨(P.pidx i, true), sp.conj⟩
  · refine ⟨(P.pidx i, false), ?_⟩
    rw [sp.conj, conjPlace_conjPlace (kappa_kappa _)]

/-- **The chain support is stable under the stage's conjugation.** PROVED. -/
theorem chainS_conj (s : ℕ) (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p)
    (v w : HeightOneSpectrum (𝓞 C.K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv (P.Cc s).κ)) v.asIdeal) :
    v ∈ P.Pk ∪ Set.range P.pl ↔ w ∈ P.Pk ∪ Set.range P.pl := by
  have hwv : w = conjPlace (P.Cc s).κ v := HeightOneSpectrum.ext hw
  have hvw : v = conjPlace (P.Cc s).κ w := by rw [hwv, conjPlace_conjPlace (kappa_kappa _)]
  rw [P.hPk]
  constructor
  · rintro (h | h)
    · exact Or.inl ((placesTwoN_conj_iff ℓ _ v w hw).mp h)
    · exact Or.inr (hwv ▸ conj_mem_range P s hpidx h)
  · rintro (h | h)
    · exact Or.inl ((placesTwoN_conj_iff ℓ _ v w hw).mpr h)
    · exact Or.inr (hvw ▸ conj_mem_range P s hpidx h)

/-- **The stage's actual conjugation over the chain support.** Definition. -/
def chainConj (s : ℕ) (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) :
    ActualConj C.K (P.Pk ∪ Set.range P.pl) where
  ι := (P.Cc s).ι
  τ := (P.Cc s).τ
  κ := (P.Cc s).κ
  hτ := (P.Cc s).hτ
  hι := (P.Cc s).hι
  hinv := (P.Cc s).hinv
  hS := chainS_conj P s hpidx

theorem chainConj_kappa (s : ℕ) (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) :
    (chainConj P s hpidx).κ = (P.Cc s).κ := rfl

/-! ### The switch data -/

/-- **`si_genuine`'s per-stage switch data `hsw`** at the chain support `S = P_K ∪ {chain places}`,
verbatim, for the moving primes `r`. Definition (a `Prop`). -/
def HswChain {G : Set ℕ} (hSupp : ZInQ.Contrib.OneProof.Ms7Mx.E4.StageKummerSupport P
      (P.Pk ∪ Set.range P.pl) G) (r : ℕ → ℕ) : Prop :=
  ∀ n (hs : n + 1 ∈ G), ∃ (w wb : Places C.K (P.S (n + 1)))
    (_ : w.1 ∉ P.Pk ∪ Set.range P.pl) (_ : wb.1 ∉ P.Pk ∪ Set.range P.pl)
    (Cc : ActualConj C.K (P.Pk ∪ Set.range P.pl)),
    (∀ q : NewPlaces C.K (P.Pk ∪ Set.range P.pl) (P.S (n + 1)), q.1 = w.1 ∨ q.1 = wb.1) ∧
    w.1 ≠ wb.1 ∧ FrobQFixes C (r (n + 1)) ∧ SplitPair Cc.κ (r (n + 1)) w.1 wb.1 ∧
    Nonvanishing.GoodAt (Ecurve ℓ) (r (n + 1)) ∧
    (∀ v₀ : Places C.K (P.S₀ (n + 1)), v₀.1 ∈ P.Pk ∪ Set.range P.pl → v₀.1 ∈ P.Pk) ∧
    Function.Bijective (srcIdx P n (hSupp (n + 1) hs).2.2)

/-- **`si_genuine`'s per-stage switch data `hsw` at the chain support** `S = P_K ∪ {chain places}`
(tex 4142–4146, 2729–2731, 5315–5318): the two places `w ≠ w̄` above the moving prime (it splits:
`MovingPrimesSplit`), outside `S`; the stage conjugation over `S`; every new place of `S(n+1)` over
`S` is `w` or `w̄` (`h_x = 1`); `FrobQFixes`, `SplitPair`, `GoodAt`; `S ∩ S₀(n+1) ⊆ P_K`; the
matching of the places `srcIdx` is bijective. PROVED. -/
theorem hsw_chainSupport (h2 : Module.finrank ℚ C.K = 2) (hh : Fam.h x = 1)
    (hS0 : ∀ s, P.S₀ s ⊆ placesTwoN C.K ℓ ∪ placesOf C.K (Fam.h x) ∪ Ψ.Sr s)
    (hSr : ∀ s, Ψ.Sr s = placesOf C.K (Ψ.r s : ℤ)) (hsplit : MovingPrimesSplit Ψ)
    (hrd : ∀ s, ¬ ((Ψ.r s : ℕ) : ℤ) ∣ NumberField.discr C.K)
    (hgood : ∀ s, Nonvanishing.GoodAt (Ecurve ℓ) (Ψ.r s))
    (hκ : ∀ s, (P.Cc s).κ ≠ RingEquiv.refl C.K)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hpl : Function.Injective P.pl)
    {G : Set ℕ} (hSupp : ZInQ.Contrib.OneProof.Ms7Mx.E4.StageKummerSupport P
      (P.Pk ∪ Set.range P.pl) G) :
    HswChain P hSupp Ψ.r := by
  intro n hs
  have hr := Ψ.r_prime (n + 1)
  have h2le := hsplit (n + 1)
  have hfin : (placesOf C.K ((Ψ.r (n + 1) : ℕ) : ℤ)).Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega)
  have ha' : (((Ψ.r (n + 1) : ℕ) : ℤ) : 𝓞 C.K) ∈ a.asIdeal := ha
  have hb' : (((Ψ.r (n + 1) : ℕ) : ℤ) : 𝓞 C.K) ∈ b.asIdeal := hb
  have mem0 : ∀ v, v ∈ placesOf C.K ((Ψ.r (n + 1) : ℕ) : ℤ) → v ∈ P.S₀ (n + 1) := fun v hv =>
    P.hSr (n + 1) (by rw [hSr]; exact hv)
  have memS : ∀ v, v ∈ placesOf C.K ((Ψ.r (n + 1) : ℕ) : ℤ) → v ∈ P.S (n + 1) := fun v hv =>
    Set.mem_union_left _ (mem0 v hv)
  have notS : ∀ v, (((Ψ.r (n + 1) : ℕ) : ℤ) : 𝓞 C.K) ∈ v.asIdeal →
      v ∈ placesOf C.K ((Ψ.r (n + 1) : ℕ) : ℤ) → v ∉ P.Pk ∪ Set.range P.pl := by
    rintro v hv hv' (h | ⟨j, hj⟩)
    · rw [P.hPk] at h
      have := not_mem_of_not_dvd hr hv (n := ((2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel
        (Ecurve ℓ) : ℕ) : ℤ)) (by exact_mod_cast Ψ.r_not_twoN (n + 1))
      rw [Int.cast_natCast] at this
      exact this h
    · exact P.hw (n + 1) j (hj ▸ mem0 v hv')
  have hprod := mul_eq_span_of_two_places h2 hr a b ha' hb' hab
  obtain ⟨hconj, habove, hcard, hcard'⟩ :=
    ZInQ.Manuscript.Ms4Address.SplitPairAux.splitPair_of_mul h2 (P.Cc (n + 1)).κ (hκ (n + 1)) hr
      a b hprod hab
  have hSS : P.Pk ∪ Set.range P.pl ⊆ P.S (n + 1) := (hSupp (n + 1) hs).2.1
  refine ⟨⟨a, memS a ha⟩, ⟨b, memS b hb⟩, notS a ha' ha, notS b hb' hb,
    chainConj P (n + 1) hpidx, ?_, hab,
    frobQFixes_of_two_places C h2 hr (hrd (n + 1)) a b ha' hb' hab,
    ⟨by ext1; exact hconj, habove, hcard, hcard'⟩, hgood (n + 1), ?_, ?_⟩
  · -- every new place is `w` or `w̄`
    intro q
    obtain ⟨hq', hqS⟩ := q.2
    rcases hq' with h0 | hrng
    · rcases hS0 (n + 1) h0 with (h2N | hh') | hsr
      · exact absurd (Or.inl ((fun v (hv : v ∈ placesTwoN C.K ℓ) => show v ∈ P.Pk by
          rw [P.hPk]; exact hv) _ h2N)) hqS
      · exfalso
        rw [hh] at hh'
        have h1 : ((1 : ℤ) : 𝓞 C.K) ∈ (q.1 : HeightOneSpectrum (𝓞 C.K)).asIdeal := hh'
        rw [Int.cast_one] at h1
        exact (q.1 : HeightOneSpectrum (𝓞 C.K)).isPrime.ne_top
          ((Ideal.eq_top_iff_one _).mpr h1)
      · rw [hSr] at hsr
        exact ZInQ.Contrib.CloudB3E1RingClass.eq_or_eq_of_mul_eq_span hprod hsr
    · exact absurd (Or.inr hrng) hqS
  · -- `S ∩ S₀(n+1) ⊆ P_K`
    rintro v₀ (h | ⟨j, hj⟩)
    · exact h
    · exact absurd (hj ▸ v₀.2) (P.hw (n + 1) j)
  · -- the matching of the places is bijective
    constructor
    · rintro (a | i) (b | j) h
      · by_cases ha : a.1 ∈ P.Pk ∪ Set.range P.pl <;>
          by_cases hb : b.1 ∈ P.Pk ∪ Set.range P.pl <;>
          simp only [srcIdx, ha, hb, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, Subtype.mk.injEq] at h <;>
          first
            | exact congrArg Sum.inl (Subtype.ext h)
            | exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj h))
      · exfalso
        by_cases ha : a.1 ∈ P.Pk ∪ Set.range P.pl <;>
          simp only [srcIdx, ha, ↓reduceDIte, Sum.inl.injEq, reduceCtorEq,
            Subtype.mk.injEq] at h
        exact P.hw (n + 1) j (h ▸ a.2)
      · exfalso
        by_cases hb : b.1 ∈ P.Pk ∪ Set.range P.pl <;>
          simp only [srcIdx, hb, ↓reduceDIte, Sum.inl.injEq, reduceCtorEq,
            Subtype.mk.injEq] at h
        exact P.hw (n + 1) i (h ▸ b.2)
      · simp only [srcIdx, Sum.inl.injEq, Subtype.mk.injEq] at h
        exact congrArg Sum.inr (hpl h)
    · rintro (⟨v, hv⟩ | ⟨v, hvS', hvS⟩)
      · by_cases hrng : v ∈ Set.range P.pl
        · obtain ⟨j, rfl⟩ := hrng
          exact ⟨Sum.inr j, rfl⟩
        · have h1 := hSS hv
          change v ∈ P.S₀ (n + 1) ∪ Set.range P.pl at h1
          refine ⟨Sum.inl ⟨v, h1.resolve_right hrng⟩, ?_⟩
          simp only [srcIdx, hv, ↓reduceDIte]
      · have hnr : v ∉ Set.range P.pl := fun h => hvS (Or.inr h)
        change v ∈ P.S₀ (n + 1) ∪ Set.range P.pl at hvS'
        refine ⟨Sum.inl ⟨v, hvS'.resolve_right hnr⟩, ?_⟩
        simp only [srcIdx, hvS, ↓reduceDIte]

end Chain

/-! ### At the produced presentation -/

section Produced

open ZInQ.Contrib.OneProof.Ms4Address (PresentationInputs stagedPresentationOf
  stagedPresentationOf_hpidx stagedPresentationOf_hpl)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The switch data at the presentation produced from the address inputs** (`stagedPresentationOf`;
the produced address packages of the chain addresses): from `h_x = 1`, the moving primes split in
`K` (`MovingPrimesSplit`, main's `E9.hsplitProvedNB` at the headline) and `r_s ∤ disc K`. PROVED. -/
theorem hsw_stagedPresentationOf (J : PresentationInputs (D := D) (x := x) G) (hh : F.h x = 1)
    (hsplit : MovingPrimesSplit G.toFamily)
    (hrd : ∀ s, ¬ ((G.r s : ℕ) : ℤ) ∣ NumberField.discr C.K) {Gs : Set ℕ}
    (hSupp : ZInQ.Contrib.OneProof.Ms7Mx.E4.StageKummerSupport (stagedPresentationOf J)
      ((stagedPresentationOf J).Pk ∪ Set.range (stagedPresentationOf J).pl) Gs) :
    HswChain (stagedPresentationOf J) hSupp G.r :=
  hsw_chainSupport (stagedPresentationOf J) J.h2 hh (fun _ => subset_rfl) (fun s => J.hex s)
    hsplit hrd (fun s => (G.r_good s).2.2.1) J.Cc_ne (stagedPresentationOf_hpidx J)
    (stagedPresentationOf_hpl J) hSupp

end Produced

/-! ### At the headline's core character -/

section Headline

open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.OneProof.Ms7Mx.E9
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.GenuineSelmerW (sqrtQbar sqrtQbar_sq)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCoefK coreCharKNB)
open ZInQ.Contrib.OneProof.Ms4Final (CharOverNB)

/-- **The moving primes of the headline's core character do not divide `disc K`** (as in main's
`movingPrimesSplit_coreCharKNB`: the good prime avoids the discriminant's primes). PROVED. -/
theorem not_dvd_discr_coreCharKNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {ℓ : ℕ} {h : ℤ}
    {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hc : CharOverNB serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (i : ℕ) :
    ¬ (((coreCharKNB hc).r i : ℕ) : ℤ) ∣ NumberField.discr (coreCoefK D₀ kSel ℓ h hℓ.1).K := by
  obtain ⟨hk0, hksq, -, -, -, hk4, -⟩ := hcf
  have hIO := (Classical.choose_spec hc).2 i
  have hst : ((coreCharKNB hc).I i).sqrtD ^ 2 =
      sqrtQbar (idxDataK D₀ kSel ℓ h).toRCData.kfin ^ 2 := by
    rw [((coreCharKNB hc).I i).sqrtD_sq, sqrtQbar_sq, hIO.1]
  have hg' := goodPrime_of_sq_eq ((coreCharKNB hc).r_good i) hst
  have hdisc := ZInQ.Contrib.CloudB3E1RingClass.discr_quadField
    (sqrtQbar_sq (idxDataK D₀ kSel ℓ h).toRCData.kfin) hk0 hksq hk4
  intro hr
  exact hg'.2.2.2.1 (hIO.2 _ hg'.1 (by rw [← hdisc]; exact hr))

open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
  ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final in
/-- **The switch data at the headline's chain address `0`** (kit rule 15: headline-kind data, the
headline's presentation inputs `corePIKNB`, whose chain is nonempty, `unusedAt F 0 ≠ ∅`, i.e.
`F.Q ≠ ∅` graph places; `h_0 = 1` by `family_h_zero`), at every retained stage set, with the chain
support's route-B condition from `pkInStageSupport_stagedPresentationOf`. PROVED. -/
theorem hsw_corePIKNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {ℓ : ℕ} {h : ℤ}
    {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (h2N : ∀ p : ℕ, p.Prime → p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).S)
    (h3 : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))
    (hadmF : Family.Admissible (idxDataK D₀ kSel ℓ h).S (idxDataK D₀ kSel ℓ h).kfin F)
    (hc : CharOverNB serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (hU : (unusedAt F 0).Nonempty)
    (hMCI : ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion (coreCharKNB hc)) (Gs : Set ℕ) :
    letI := pkg2_elliptic hℓ.1
    HswChain (ZInQ.Contrib.OneProof.Ms4Address.stagedPresentationOf
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.corePIKNB hcf h2N h3 hadmF hc hU hMCI))
      (ZInQ.Contrib.OneProof.Ms7Mx.E4.stageKummerSupport_union _ Gs
        (ZInQ.Contrib.OneProof.Ms7Mx.E4.pkInStageSupport_stagedPresentationOf _ Gs))
      (coreCharKNB hc).r :=
  letI := pkg2_elliptic hℓ.1
  hsw_stagedPresentationOf _ (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero F) (movingPrimesSplit_coreCharKNB hcf hc)
    (not_dvd_discr_coreCharKNB hcf hc) _

end Headline

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIotaSw
