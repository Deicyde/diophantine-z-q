import ZInQKernel.Contrib.OneProof.CasselsIV.Thm11Row
import ZInQKernel.Contrib.OneProof.CasselsTatePairing
import ZInQKernel.Contrib.OneProof.SilvermanPointHyp
import ZInQKernel.Contrib.OneProof.HRankV1.Assembly

/-!
# The consumers of the Cassels–Tate pairing, re-rooted at Cassels IV, Theorem 1.1, as printed

`SelmerTwoPower.casselsTateSquare_of_pairing` (`CasselsTatePairing.lean`) reads the kernel
hypothesis of `CasselsTatePairing` in two places only: the divisible factor of `Ш(E/ℚ)[2^∞]` pairs
to zero with everything, and an element that pairs to zero with everything is divisible by
`2 ^ K`. Both follow from the printed form of Cassels, J. reine angew. Math. 211 (1962),
Theorem 1.1, p. 95 (the row `SelmerTwoPower.CasselsIVThm11`, `Thm11Row.lean`): the first from
torsion and biadditivity alone, the second from alternation (stage (viii), p. 104) and the
`m`-criterion at `m = 2 ^ K`. Cassels's gloss after the theorem (complete duality on `Ш / Ч`,
`Ч` the group of infinitely divisible elements) and the finiteness of `Ц(q)` from the proof on
p. 105 are not needed. This file copies the consumer chain with the row in place of
`CasselsTatePairing`:

* `SelmerTwoPower.casselsIVThm11_iff`: the row with its codomain written as `QZ`, by `rfl`;
* `SelmerTwoPower.casselsTateSquare_of_casselsIVThm11`: the copy of
  `casselsTateSquare_of_pairing`;
* `PoleS12.casselsTateSquareCurves_of_casselsIVThm11`, `PoleS12.lemma54At_of_casselsIVThm11`;
* `PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_ct`: the copy of
  `SilvermanRank.poleCompleteness_of_pointHyp`;
* `PoleS12.HRankV1.poleCompleteness_of_rows_ct`: the copy of `HRankV1.poleCompleteness_of_rows`,
  with the same row binders and only the Cassels–Tate input replaced.

The private helpers of `CasselsTatePairing.lean` that the consumer uses are copied into the
namespace `SelmerTwoPower.Thm11`.
-/

noncomputable section

namespace ZInQ.Manuscript.SelmerTwoPower

open TauCeti TauCeti.ContCohomology ZInQ.Cofinite

/-- The row `CasselsIVThm11` with its codomain written as `QZ`: the two agree by `rfl` (Cassels,
J. reine angew. Math. 211 (1962), Theorem 1.1, p. 95). -/
theorem casselsIVThm11_iff (E : WeierstrassCurve ℚ) :
    CasselsIVThm11 E ↔ ∃ l : sha E →+ sha E →+ QZ, (∀ ξ, l ξ ξ = 0) ∧
      ∀ m : ℕ, 0 < m → ∀ η : sha E, (∀ ξ : sha E, m • ξ = 0 → l ξ η = 0) →
        ∃ H : sha E, m • H = η :=
  Iff.rfl

namespace Thm11

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:322
/-- An element killed by two coprime integers is zero. -/
theorem eq_zero_of_coprime_nsmul {A : Type*} [AddCommGroup A] {q : A} {r s : ℕ}
    (hrs : Nat.Coprime r s) (hr : r • q = 0) (hs : s • q = 0) : q = 0 := by
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hr) (addOrderOf_dvd_of_nsmul_eq_zero hs)
  rw [hrs.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hd
  exact hd

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:329
/-- A biadditive pairing on a torsion group: an element of `2`-power order that pairs to zero with
every element of `2`-power order pairs to zero with every element (split off the odd part). -/
theorem pairing_eq_zero_of_twoPrimary {G : Type*} [AddCommGroup G] (b : G →+ G →+ QZ)
    {x : G} {kx : ℕ} (hx : 2 ^ kx • x = 0) (hfin : ∀ y : G, ∃ n : ℕ, n ≠ 0 ∧ n • y = 0)
    (h2 : ∀ s : G, (∃ k : ℕ, 2 ^ k • s = 0) → b x s = 0) (y : G) : b x y = 0 := by
  obtain ⟨N, hN0, hNy⟩ := hfin y
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  have hcop : Nat.Coprime (2 ^ a) m := (Nat.coprime_two_left.mpr hm).pow_left a
  have hbez : ((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) m + (m : ℤ) * Nat.gcdB (2 ^ a) m = 1 := by
    have := Nat.gcd_eq_gcd_ab (2 ^ a) m
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this.symm
  have hy : y = (((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) m) • y +
      ((m : ℤ) * Nat.gcdB (2 ^ a) m) • y := by
    rw [← add_zsmul, hbez, one_zsmul]
  have hNy' : (((2 ^ a * m : ℕ) : ℤ)) • y = 0 := by rw [natCast_zsmul, hNy]
  have hy2 : 2 ^ a • (((m : ℤ) * Nat.gcdB (2 ^ a) m) • y) = 0 := by
    rw [← natCast_zsmul, smul_smul,
      show ((2 ^ a : ℕ) : ℤ) * ((m : ℤ) * Nat.gcdB (2 ^ a) m) =
        Nat.gcdB (2 ^ a) m * ((2 ^ a * m : ℕ) : ℤ) by push_cast; ring,
      ← smul_smul, hNy', smul_zero]
  have hy1 : m • ((((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) m) • y) = 0 := by
    rw [← natCast_zsmul, smul_smul,
      show (m : ℤ) * (((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) m) =
        Nat.gcdA (2 ^ a) m * ((2 ^ a * m : ℕ) : ℤ) by push_cast; ring,
      ← smul_smul, hNy', smul_zero]
  have h1 : b x ((((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) m) • y) = 0 := by
    refine eq_zero_of_coprime_nsmul ((Nat.coprime_two_left.mpr hm).pow_left kx) ?_ ?_
    · rw [← AddMonoidHom.nsmul_apply, ← map_nsmul, hx, map_zero, AddMonoidHom.zero_apply]
    · rw [← map_nsmul, hy1, map_zero]
  rw [hy, map_add, h1, h2 _ ⟨a, hy2⟩, add_zero]

section Restriction

variable {E : WeierstrassCurve ℚ} {t : ℕ} {F : Type} [AddCommGroup F]

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:365
/-- The finite factor `F → Ш(E/ℚ)` of a decomposition `Ш(E/ℚ)[2^∞] ≅ (ℚ₂/ℤ₂)^t × F`. -/
def finInc (e : AddCommGroup.primaryComponent (sha E) 2 ≃+ (Fin t → Q2Z2) × F) :
    F →+ sha E :=
  (AddCommGroup.primaryComponent (sha E) 2).subtype.comp
    (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:371
theorem finInc_apply (e : AddCommGroup.primaryComponent (sha E) 2 ≃+ (Fin t → Q2Z2) × F)
    (f : F) : finInc e f = ((e.symm (0, f) : AddCommGroup.primaryComponent (sha E) 2) : sha E) :=
  rfl

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:375
/-- The divisible factor `(ℚ₂/ℤ₂)^t → Ш(E/ℚ)` of the decomposition. -/
def divInc (e : AddCommGroup.primaryComponent (sha E) 2 ≃+ (Fin t → Q2Z2) × F) :
    (Fin t → Q2Z2) →+ sha E :=
  (AddCommGroup.primaryComponent (sha E) 2).subtype.comp
    (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:381
theorem divInc_apply (e : AddCommGroup.primaryComponent (sha E) 2 ≃+ (Fin t → Q2Z2) × F)
    (d : Fin t → Q2Z2) :
    divInc e d = ((e.symm (d, 0) : AddCommGroup.primaryComponent (sha E) 2) : sha E) :=
  rfl

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:386
/-- Every class of `Ш(E/ℚ)[2^∞]` is a class of the divisible factor plus a class of `F`. -/
theorem coe_eq_divInc_add_finInc
    (e : AddCommGroup.primaryComponent (sha E) 2 ≃+ (Fin t → Q2Z2) × F)
    (s : AddCommGroup.primaryComponent (sha E) 2) :
    (s : sha E) = divInc e (e s).1 + finInc e (e s).2 := by
  rw [finInc_apply, divInc_apply, ← AddSubgroup.coe_add, ← map_add, Prod.mk_add_mk, add_zero,
    zero_add, Prod.mk.eta, AddEquiv.symm_apply_apply]

end Restriction

end Thm11

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:406
-- (adapted: the hypothesis is `CasselsIVThm11 E`, destructured as `⟨b, halt, hcrit⟩` (`hker`
-- renamed `hcrit`); the helpers are the copies in `Thm11`, called with the prefix `Thm11.`;
-- (a) lines 424–425 (`hδ0`) are proved from torsion and biadditivity: for any `n ≠ 0` with
-- `n • z = 0`, `divInc e d = n • divInc e (d / n)`; (b) lines 461–463 apply the `m`-criterion at
-- `m = 2 ^ K` after alternation; the step comments before `hδ0` and before the `m`-criterion step
-- are rewritten; docstring rewritten; lines 451, 457–458 and 465 re-wrapped to 100 columns)
/-- **Cassels IV, Theorem 1.1, as printed, gives the Cassels–Tate square property.** The proof of
`casselsTateSquare_of_pairing`: for a decomposition `Ш(E/ℚ)[2^∞] ≅ (ℚ₂/ℤ₂)^t × F` with `F`
finite, every class of the divisible factor is `n` times a class of the divisible factor for any
`n ≠ 0` with `n • z = 0`, so it pairs to zero with `z`, and the pairing descends to `F`; an
element `x` of `F` that pairs to zero with `F` pairs to zero with all of `Ш(E/ℚ)`, so by
alternation every `ξ` with `2 ^ K • ξ = 0` has `l ξ x = 0`, the `m`-criterion at `m = 2 ^ K`
makes `x` divisible by `2 ^ K`, and `x = 0`; and the order of `F[2]` is a square
(`isSquare_card_tors_two_of_alternating`). Cassels, J. reine angew. Math. 211 (1962),
Theorem 1.1, p. 95, and stage (viii), p. 104. -/
theorem casselsTateSquare_of_casselsIVThm11 (E : WeierstrassCurve ℚ)
    (h : CasselsIVThm11 E) : CasselsTateSquare E := by
  classical
  obtain ⟨b, halt, hcrit⟩ := h
  intro t F _ _ e
  -- skew-symmetry
  have hskew : ∀ x y, b x y = -b y x := fun x y => by
    have := halt (x + y)
    simp only [map_add, AddMonoidHom.add_apply, halt, zero_add, add_zero] at this
    rw [eq_neg_iff_add_eq_zero]
    rwa [add_comm] at this
  -- the divisible factor pairs to zero with everything (torsion and biadditivity)
  have hδ0 : ∀ d z, b z (Thm11.divInc e d) = 0 := fun d z => by
    obtain ⟨n, hn0, hn⟩ :=
      exists_nsmul_eq_zero_H1 E (z : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff)
    have hnz : n • z = 0 :=
      Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact hn)
    have hd : Thm11.divInc e d = n • Thm11.divInc e (DivisibleBy.div d (n : ℤ)) := by
      rw [← map_nsmul, ← natCast_zsmul, DivisibleBy.div_cancel d (by exact_mod_cast hn0)]
    rw [hd, map_nsmul, ← AddMonoidHom.nsmul_apply, ← map_nsmul, hnz, map_zero,
      AddMonoidHom.zero_apply]
  -- `Ш[2^∞]` and `F` are `2`-groups
  have hS2 : ∀ s : AddCommGroup.primaryComponent (sha E) 2, ∃ k : ℕ, 2 ^ k • s = 0 := fun s => by
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp s.2
    exact ⟨k, Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact hk)⟩
  have h2F : ∀ f : F, ∃ k : ℕ, 2 ^ k • f = 0 := fun f => by
    obtain ⟨k, hk⟩ := hS2 (e.symm (0, f))
    refine ⟨k, ?_⟩
    have := congrArg e hk
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at this
    simpa using congrArg Prod.snd this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ f : F, 2 ^ K • f = 0 := by
    have := Fintype.ofFinite F
    choose k hk using h2F
    refine ⟨Finset.univ.sup k, fun f => ?_⟩
    have hle : k f ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ f)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_nsmul', hk, nsmul_zero]
  -- the pairing on `F`
  let β : F →+ F →+ QZ := (b.compl₂ (Thm11.finInc e)).comp (Thm11.finInc e)
  have hβ : ∀ f g, β f g = b (Thm11.finInc e f) (Thm11.finInc e g) := fun _ _ => rfl
  -- non-degeneracy on `F`
  have hnd : ∀ f, (∀ g, β f g = 0) → f = 0 := by
    intro f hf
    obtain ⟨kf, hkf⟩ := h2F f
    have hx2 : 2 ^ kf • Thm11.finInc e f = 0 := by rw [← map_nsmul, hkf, map_zero]
    -- `finInc e f` pairs to zero with `Ш[2^∞]`
    have hSz : ∀ s : AddCommGroup.primaryComponent (sha E) 2,
        b (Thm11.finInc e f) s = 0 := fun s => by
      rw [Thm11.coe_eq_divInc_add_finInc e s, map_add, hδ0, zero_add, ← hβ]
      exact hf _
    -- and with every class: split off the odd part
    have hall : ∀ y, b (Thm11.finInc e f) y = 0 :=
      Thm11.pairing_eq_zero_of_twoPrimary b hx2 (fun y => by
          obtain ⟨N, hN0, hN⟩ :=
            exists_nsmul_eq_zero_H1 E (y : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff)
          exact ⟨N, hN0, Subtype.ext (by
            rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact hN)⟩)
        (fun s hs => hSz ⟨s, AddCommGroup.mem_primaryComponent.mpr hs⟩)
    -- so, by alternation and the `m`-criterion at `m = 2 ^ K`, `finInc e f` is divisible by
    -- `2 ^ K`, and `f = 0`
    obtain ⟨g, hg⟩ := hcrit (2 ^ K) (pow_pos (by norm_num) K) (Thm11.finInc e f)
      fun ξ _ => by rw [hskew, hall ξ, neg_zero]
    have hgS : g ∈ AddCommGroup.primaryComponent (sha E) 2 :=
      AddCommGroup.mem_primaryComponent.mpr
        ⟨K + kf, by rw [pow_add, mul_comm, mul_nsmul', hg, hx2]⟩
    have he : (2 ^ K) • (⟨g, hgS⟩ : AddCommGroup.primaryComponent (sha E) 2) = e.symm (0, f) :=
      Subtype.ext (by rw [AddSubgroup.coe_nsmul, ← Thm11.finInc_apply]; exact hg)
    have := congrArg e he
    rw [map_nsmul, AddEquiv.apply_symm_apply] at this
    have hf' := congrArg Prod.snd this
    simp only [Prod.smul_snd] at hf'
    rw [← hf', hK]
  exact isSquare_card_tors_two_of_alternating h2F β (fun f => (hβ f f).trans (halt _)) hnd

end ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.PoleS12

open ZInQ.Manuscript.SelmerTwoPower

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:487
/-- The Cassels–Tate square property of the curves `E_ℓ` from Cassels IV, Theorem 1.1, as printed
(J. reine angew. Math. 211 (1962), p. 95). -/
theorem casselsTateSquareCurves_of_casselsIVThm11 (h : CasselsIVThm11Curves) :
    CasselsTateSquareCurves :=
  fun ℓ hℓ hsf hmod => casselsTateSquare_of_casselsIVThm11 _ (h ℓ hℓ hsf hmod)

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:490
/-- **Lemma 5.4 at the curves `E_ℓ` from Cassels IV, Theorem 1.1, as printed** (J. reine angew.
Math. 211 (1962), p. 95). -/
theorem lemma54At_of_casselsIVThm11 (h : CasselsIVThm11Curves) :
    PoleRC.Lemma54At SelmerTwoPower.SelmerCorankOne :=
  lemma54At_of_casselsTate (casselsTateSquareCurves_of_casselsIVThm11 h)

end ZInQ.Manuscript.PoleS12

namespace ZInQ.Manuscript.PoleS12.SilvermanRank

-- copied from ZInQKernel/Contrib/OneProof/SilvermanPointHyp.lean:23
-- (adapted: `hCT : CasselsIVThm11Curves` and `lemma54At_of_casselsIVThm11`)
/-- The pole construction of `poleCompleteness_of_pointHyp`, with the Cassels–Tate input in the
printed form of Cassels IV, Theorem 1.1 (`CasselsIVThm11Curves`; J. reine angew. Math. 211
(1962), p. 95). Theorem 5.3 and the point hypothesis are unchanged. -/
theorem poleCompleteness_of_pointHyp_ct
    (hRC : SelmerTwoPower.RestrictedConverseGenuine) (hCT : CasselsIVThm11Curves)
    (hRank : PoleRC.PoleRCPointHyp) : PoleCompleteness :=
  PoleRC.poleCompleteness_of_crm
    (PoleRC.crm_of_restrictedConverse_proved_pt SelmerTwoPower.SelmerCorankOne hRC
      (lemma54At_of_casselsIVThm11 hCT) hRank)
    simultaneousConstruction

end ZInQ.Manuscript.PoleS12.SilvermanRank

namespace ZInQ.Manuscript.PoleS12.HRankV1

open ZInQ.Manuscript.PoleS12.HRankTwist.Local

-- copied from ZInQKernel/Contrib/OneProof/HRankV1/Assembly.lean:58
-- (adapted: `hCT : CasselsIVThm11Curves` and `poleCompleteness_of_pointHyp_ct`)
/-- **The pole construction from the rows, Cassels–Tate input as printed in Cassels IV.**
`PoleCompleteness` from Theorem A of Breuil–Conrad–Diamond–Taylor, R1–R5, R6S′, R6a,
`carayolThmAFrob`, Theorem 5.3 (`RestrictedConverseGenuine`) and Cassels IV, Theorem 1.1, as
printed, for the curves `E_ℓ` (`CasselsIVThm11Curves`; J. reine angew. Math. 211 (1962), p. 95,
with skew-symmetry as defined in stage (viii), p. 104). -/
theorem poleCompleteness_of_rows_ct
    (bcdtThmAPrinted : HRankTwist.BCDT.BCDTThmAPrinted)
    (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob)
    (hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine)
    (hCT : ZInQ.Manuscript.PoleS12.CasselsIVThm11Curves) :
    ZInQ.Manuscript.PoleCompleteness :=
  ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_ct hRC hCT
    (ZInQ.Manuscript.PoleRC.poleRCPointHyp_of_hRankV1Target
      (hRankV1Target_of_rows bcdtThmAPrinted gzThm73NonTorsionAtLevel ddtProp212a
        serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
        carayolThmAFrob))

end ZInQ.Manuscript.PoleS12.HRankV1
