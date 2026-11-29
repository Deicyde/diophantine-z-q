import ZInQKernel.Contrib.OneProof.CasselsIV.PairingInfDivRow
import ZInQKernel.Contrib.OneProof.CasselsTatePairing
import ZInQKernel.Contrib.OneProof.SilvermanPointHyp
import ZInQKernel.Contrib.OneProof.HRankV1.Assembly
import ZInQKernel.Contrib.OneProof.CasselsIV.InfDivisible

/-!
# The consumers of the Cassels–Tate pairing, re-rooted at the kernel = `χ` row

`SelmerTwoPower.casselsTateSquare_of_pairing` (`CasselsTatePairing.lean`) reads the kernel
hypothesis of `CasselsTatePairing` in two places only: the divisible factor of `Ш(E/ℚ)[2^∞]` lies in
the kernel, and an element of the kernel is divisible by `2 ^ K`. Both hold with the kernel equal to
`χ`, the infinitely divisible part (`CasselsIV.infDivisible`), the form printed in Cassels,
J. reine angew. Math. 211 (1962), Theorem 1.1, p. 95, and §3 (viii), p. 104. This file copies the
consumer chain with the row `SelmerTwoPower.CasselsTatePairingInfDiv` (`PairingInfDivRow.lean`) in
place of `CasselsTatePairing`:

* `SelmerTwoPower.casselsTatePairingInfDiv_iff`: the row with its codomain written as `QZ`, by
  `rfl`;
* `SelmerTwoPower.casselsTateSquare_of_pairingInfDiv`: the copy of `casselsTateSquare_of_pairing`;
* `PoleS12.casselsTateSquareCurves_of_pairingInfDiv`,
  `PoleS12.lemma54At_of_casselsTatePairingInfDiv`;
* `PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_ct`: the copy of
  `SilvermanRank.poleCompleteness_of_pointHyp`;
* `PoleS12.HRankV1.poleCompleteness_of_rows_ct`: the copy of `HRankV1.poleCompleteness_of_rows`,
  with the same row binders and only the Cassels–Tate input replaced.

The private helpers of `CasselsTatePairing.lean` that the consumer uses are copied into the
namespace `SelmerTwoPower.InfDiv`.
-/

noncomputable section

namespace ZInQ.Manuscript.SelmerTwoPower

open TauCeti TauCeti.ContCohomology ZInQ.Cofinite

/-- The row `CasselsTatePairingInfDiv` with its codomain written as `QZ`: the two agree by `rfl`
(Cassels, J. reine angew. Math. 211 (1962), Theorem 1.1, p. 95). -/
theorem casselsTatePairingInfDiv_iff (E : WeierstrassCurve ℚ) :
    CasselsTatePairingInfDiv E ↔ ∃ b : sha E →+ sha E →+ QZ, (∀ x, b x x = 0) ∧
      ∀ x, (∀ y, b x y = 0) ↔ x ∈ ZInQ.CasselsIV.infDivisible (sha E) :=
  Iff.rfl

namespace InfDiv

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

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:394
-- (adapted: `infDivisible` and `le_infDivisible` in place of `divisiblePart` and
-- `le_divisiblePart`)
/-- The divisible factor lies in the infinitely divisible part `χ`. -/
theorem divInc_mem_infDivisible
    (e : AddCommGroup.primaryComponent (sha E) 2 ≃+ (Fin t → Q2Z2) × F) (d : Fin t → Q2Z2) :
    divInc e d ∈ ZInQ.CasselsIV.infDivisible (sha E) := by
  have hdiv : ∀ x ∈ (divInc e).range, ∀ n : ℕ, n ≠ 0 → ∃ g ∈ (divInc e).range, n • g = x := by
    rintro _ ⟨d, rfl⟩ n hn
    refine ⟨divInc e (DivisibleBy.div d (n : ℤ)), ⟨_, rfl⟩, ?_⟩
    rw [← map_nsmul, ← natCast_zsmul, DivisibleBy.div_cancel d (by exact_mod_cast hn)]
  exact ZInQ.CasselsIV.le_infDivisible hdiv ⟨d, rfl⟩

end Restriction

end InfDiv

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:406
-- (adapted: the hypothesis is `CasselsTatePairingInfDiv E`; the helpers are the copies in
-- `InfDiv`; line 425 uses `InfDiv.divInc_mem_infDivisible`, lines 461–463 use
-- `ZInQ.CasselsIV.mem_infDivisible`; docstring rewritten; lines 451, 457–458 and 465 re-wrapped
-- to 100 columns)
/-- **The Cassels–Tate pairing with kernel `χ` gives the Cassels–Tate square property.** The proof
of `casselsTateSquare_of_pairing`: for a decomposition `Ш(E/ℚ)[2^∞] ≅ (ℚ₂/ℤ₂)^t × F` with `F`
finite, the divisible factor lies in `χ`, hence in the kernel, so the pairing descends to `F`; an
element of `F` that pairs to zero with `F` pairs to zero with all of `Ш(E/ℚ)`, so it lies in `χ`
and is divisible by `2 ^ K`, hence zero; and the order of `F[2]` is a square
(`isSquare_card_tors_two_of_alternating`). Cassels, J. reine angew. Math. 211 (1962), Theorem 1.1,
p. 95, and §3 (viii), p. 104. -/
theorem casselsTateSquare_of_pairingInfDiv (E : WeierstrassCurve ℚ)
    (h : CasselsTatePairingInfDiv E) : CasselsTateSquare E := by
  classical
  obtain ⟨b, halt, hker⟩ := h
  intro t F _ _ e
  -- skew-symmetry
  have hskew : ∀ x y, b x y = -b y x := fun x y => by
    have := halt (x + y)
    simp only [map_add, AddMonoidHom.add_apply, halt, zero_add, add_zero] at this
    rw [eq_neg_iff_add_eq_zero]
    rwa [add_comm] at this
  -- the divisible factor is in the kernel
  have hδ0 : ∀ d z, b z (InfDiv.divInc e d) = 0 := fun d z => by
    rw [hskew, (hker (InfDiv.divInc e d)).mpr (InfDiv.divInc_mem_infDivisible e d) z, neg_zero]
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
  let β : F →+ F →+ QZ := (b.compl₂ (InfDiv.finInc e)).comp (InfDiv.finInc e)
  have hβ : ∀ f g, β f g = b (InfDiv.finInc e f) (InfDiv.finInc e g) := fun _ _ => rfl
  -- non-degeneracy on `F`
  have hnd : ∀ f, (∀ g, β f g = 0) → f = 0 := by
    intro f hf
    obtain ⟨kf, hkf⟩ := h2F f
    have hx2 : 2 ^ kf • InfDiv.finInc e f = 0 := by rw [← map_nsmul, hkf, map_zero]
    -- `finInc e f` pairs to zero with `Ш[2^∞]`
    have hSz : ∀ s : AddCommGroup.primaryComponent (sha E) 2,
        b (InfDiv.finInc e f) s = 0 := fun s => by
      rw [InfDiv.coe_eq_divInc_add_finInc e s, map_add, hδ0, zero_add, ← hβ]
      exact hf _
    -- and with every class: split off the odd part
    have hall : ∀ y, b (InfDiv.finInc e f) y = 0 :=
      InfDiv.pairing_eq_zero_of_twoPrimary b hx2 (fun y => by
          obtain ⟨N, hN0, hN⟩ :=
            exists_nsmul_eq_zero_H1 E (y : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff)
          exact ⟨N, hN0, Subtype.ext (by
            rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact hN)⟩)
        (fun s hs => hSz ⟨s, AddCommGroup.mem_primaryComponent.mpr hs⟩)
    -- so `finInc e f` lies in `χ`, and `f = 0`
    have hxD := (hker (InfDiv.finInc e f)).mp hall
    obtain ⟨g, hg⟩ :=
      ZInQ.CasselsIV.mem_infDivisible.mp hxD (2 ^ K) (pow_ne_zero _ two_ne_zero)
    have hgS : g ∈ AddCommGroup.primaryComponent (sha E) 2 :=
      AddCommGroup.mem_primaryComponent.mpr
        ⟨K + kf, by rw [pow_add, mul_comm, mul_nsmul', hg, hx2]⟩
    have he : (2 ^ K) • (⟨g, hgS⟩ : AddCommGroup.primaryComponent (sha E) 2) = e.symm (0, f) :=
      Subtype.ext (by rw [AddSubgroup.coe_nsmul, ← InfDiv.finInc_apply]; exact hg)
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
/-- The Cassels–Tate square property of the curves `E_ℓ` from the kernel = `χ` row (Cassels,
J. reine angew. Math. 211 (1962), Theorem 1.1, p. 95). -/
theorem casselsTateSquareCurves_of_pairingInfDiv (h : CasselsTatePairingInfDivCurves) :
    CasselsTateSquareCurves :=
  fun ℓ hℓ hsf hmod => casselsTateSquare_of_pairingInfDiv _ (h ℓ hℓ hsf hmod)

-- copied from ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean:490
/-- **Lemma 5.4 at the curves `E_ℓ` from the Cassels–Tate pairing with kernel `χ`** (Cassels,
J. reine angew. Math. 211 (1962), Theorem 1.1, p. 95). -/
theorem lemma54At_of_casselsTatePairingInfDiv (h : CasselsTatePairingInfDivCurves) :
    PoleRC.Lemma54At SelmerTwoPower.SelmerCorankOne :=
  lemma54At_of_casselsTate (casselsTateSquareCurves_of_pairingInfDiv h)

end ZInQ.Manuscript.PoleS12

namespace ZInQ.Manuscript.PoleS12.SilvermanRank

-- copied from ZInQKernel/Contrib/OneProof/SilvermanPointHyp.lean:23
-- (adapted: `hCT : CasselsTatePairingInfDivCurves` and `lemma54At_of_casselsTatePairingInfDiv`)
/-- The pole construction of `poleCompleteness_of_pointHyp`, with the Cassels–Tate pairing input
in the kernel = `χ` form (`CasselsTatePairingInfDivCurves`; Cassels, J. reine angew. Math. 211
(1962), Theorem 1.1, p. 95). Theorem 5.3 and the point hypothesis are unchanged. -/
theorem poleCompleteness_of_pointHyp_ct
    (hRC : SelmerTwoPower.RestrictedConverseGenuine) (hCT : CasselsTatePairingInfDivCurves)
    (hRank : PoleRC.PoleRCPointHyp) : PoleCompleteness :=
  PoleRC.poleCompleteness_of_crm
    (PoleRC.crm_of_restrictedConverse_proved_pt SelmerTwoPower.SelmerCorankOne hRC
      (lemma54At_of_casselsTatePairingInfDiv hCT) hRank)
    simultaneousConstruction

end ZInQ.Manuscript.PoleS12.SilvermanRank

namespace ZInQ.Manuscript.PoleS12.HRankV1

open ZInQ.Manuscript.PoleS12.HRankTwist.Local

-- copied from ZInQKernel/Contrib/OneProof/HRankV1/Assembly.lean:58
-- (adapted: `hCT : CasselsTatePairingInfDivCurves` and `poleCompleteness_of_pointHyp_ct`)
/-- **The pole construction from the rows, Cassels–Tate input in the kernel = `χ` form.**
`PoleCompleteness` from Theorem A of Breuil–Conrad–Diamond–Taylor, R1–R5, R6S′, R6a,
`carayolThmAFrob`, Theorem 5.3 (`RestrictedConverseGenuine`) and the Cassels–Tate pairing with
kernel the infinitely divisible part (`CasselsTatePairingInfDivCurves`; Cassels, J. reine angew.
Math. 211 (1962), Theorem 1.1, p. 95, and §3 (viii), p. 104). -/
theorem poleCompleteness_of_rows_ct
    (bcdtThmAPrinted : HRankTwist.BCDT.BCDTThmAPrinted)
    (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob)
    (hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine)
    (hCT : ZInQ.Manuscript.PoleS12.CasselsTatePairingInfDivCurves) :
    ZInQ.Manuscript.PoleCompleteness :=
  ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_ct hRC hCT
    (ZInQ.Manuscript.PoleRC.poleRCPointHyp_of_hRankV1Target
      (hRankV1Target_of_rows bcdtThmAPrinted gzThm73NonTorsionAtLevel ddtProp212a
        serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
        carayolThmAFrob))

end ZInQ.Manuscript.PoleS12.HRankV1
