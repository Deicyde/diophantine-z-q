import ZInQBridge.SelmerCount.Card
import ZInQBridge.SelmerCount.Cocycle

/-!
# Selmer corank one, finite generation and finite Sha give Mordell–Weil rank one

For an elliptic curve `E` over `ℚ`, with `A = E(ℚ)` and `S = Sel_{2^∞}(E/ℚ)`
(`ZInQ.Manuscript.SelmerTwoPower.selmerTwoPower`), the `2^n`-Selmer group `Sel_{2^n}`
(`selmerAt E n`) satisfies, for every `n`,

* `|A / 2^n A| ≤ |Sel_{2^n}| ≤ |A / 2^n A| * |Sha|` (the `2^n`-descent sequence), and
* `|S[2^n]| ≤ |Sel_{2^n}| ≤ |A[2^∞]| * |S[2^n]|` (`Sel_{2^n} → S[2^n]` is onto, with kernel made of
  Kummer classes of `2`-power torsion points).

If `S ≅ (ℚ₂/ℤ₂) × F` with `F` finite, `A` is finitely generated and `Sha` is finite, comparing the
growth in `n` gives `rank A = 1`.

`E.toAffine.Point` carries the group law for the instance `DecidableEq ℚ` found by instance
resolution (`Rat.instDecidableEq`); this is also the instance in Tau Ceti's `kummerMap` over `ℚ`
used below.
-/

noncomputable section

namespace ZInQ.Bridge

open ZInQ.Manuscript.SelmerTwoPower TauCeti TauCeti.ContCohomology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

local notation "G" => AbsoluteGaloisGroup ℚ

/-- Kummer classes of points of `E(ℚ)` lie in `Sel_{2^n}(E/ℚ)` (local conditions at all places). -/
theorem kummerMap_mem_selmerAt (n : ℕ) (P : E.toAffine.Point) :
    E.kummerMap (2 ^ n) (isUnit_two_pow n) P ∈ selmerAt E n :=
  AddSubgroup.mem_inf.2 ⟨E.kummerMap_mem_selmerGroup embFin (isUnit_two_pow n) P,
    E.kummerMap_mem_selmerGroup embInf (isUnit_two_pow n) P⟩

theorem kummerClassMap_mem_selmerAt (n : ℕ)
    (x : E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) (2 ^ n)).range) :
    E.kummerClassMap (2 ^ n) (isUnit_two_pow n) x ∈ selmerAt E n := by
  induction x using QuotientAddGroup.induction_on with
  | _ P => rw [WeierstrassCurve.kummerClassMap_mk]; exact kummerMap_mem_selmerAt E n P

/-- **The size of `Sel_{2^n}(E/ℚ)`** compared with `E(ℚ)/2^n`, `Sha` and `Sel_{2^∞}[2^n]`. -/
theorem selmerAt_card_bounds (n : ℕ)
    [Finite (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) (2 ^ n)).range)]
    [Finite {x : E.toAffine.Point // ∃ k : ℕ, 2 ^ k • x = 0}]
    (hsha : Finite (sha E)) (hS : Finite {x : selmerTwoPower E // 2 ^ n • x = 0}) :
    Nat.card (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) (2 ^ n)).range) ≤
      Nat.card (selmerAt E n) ∧
    Nat.card (selmerAt E n) ≤
      Nat.card (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) (2 ^ n)).range) *
        Nat.card (sha E) ∧
    Nat.card {x : selmerTwoPower E // 2 ^ n • x = 0} ≤ Nat.card (selmerAt E n) ∧
    Nat.card (selmerAt E n) ≤ Nat.card {x : E.toAffine.Point // ∃ k : ℕ, 2 ^ k • x = 0} *
      Nat.card {x : selmerTwoPower E // 2 ^ n • x = 0} := by
  let gK : (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) (2 ^ n)).range) →
      selmerAt E n := fun x =>
    ⟨E.kummerClassMap (2 ^ n) (isUnit_two_pow n) x, kummerClassMap_mem_selmerAt E n x⟩
  have hgK : Function.Injective gK := fun x y h =>
    E.kummerClassMap_injective (2 ^ n) (isUnit_two_pow n) (congrArg Subtype.val h)
  obtain ⟨hfin, h2⟩ := card_le_mul_of_ker_le
    (f := (explicitCoeff1 G (E.TorsionCoeff (2 ^ n)) (E.torsionCoeffIncl (2 ^ n))
      continuous_of_discreteTopology).comp (selmerAt E n).subtype)
    (g := gK) (t := (sha E : Set (H1 G E.PointCoeff))) (Set.finite_coe_iff.1 hsha)
    (fun a => by
      obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.mp a.2
      rw [WeierstrassCurve.mem_selmerGroup_iff] at h1 h2
      exact AddSubgroup.mem_inf.mpr ⟨h1, h2⟩)
    (fun a ha => by
      have hmem : (a : H1 G (E.TorsionCoeff (2 ^ n))) ∈
          (E.kummerMap (2 ^ n) (isUnit_two_pow n)).range := by
        rw [WeierstrassCurve.range_kummerMap]; exact ha
      obtain ⟨P, hP⟩ := hmem
      exact ⟨QuotientAddGroup.mk P, Subtype.ext hP⟩)
  have h1 := Nat.card_le_card_of_injective gK hgK
  obtain ⟨-, h4⟩ := card_le_mul_of_ker_le (f := selmerAtToTwoPower E n)
    (g := fun R : {x : E.toAffine.Point // ∃ k : ℕ, 2 ^ k • x = 0} =>
      (⟨E.kummerMap (2 ^ n) (isUnit_two_pow n) R, kummerMap_mem_selmerAt E n R⟩ : selmerAt E n))
    (t := {x : selmerTwoPower E | 2 ^ n • x = 0}) (Set.finite_coe_iff.1 hS)
    (fun a => by
      change (2 ^ n • selmerAtToTwoPower E n a : selmerTwoPower E) = 0
      refine Subtype.ext ?_
      rw [AddSubgroup.coe_nsmul]
      change 2 ^ n • jH E n (a : H1 G (E.TorsionCoeff (2 ^ n))) = 0
      rw [← map_nsmul, nsmul_H1_eq_zero (fun P => AddSubgroup.torsionBy.nsmul P), map_zero])
    (fun a ha => by
      obtain ⟨R, hR, hRa⟩ := exists_kummerMap_eq_of_jH_eq_zero E n a (congrArg Subtype.val ha)
      exact ⟨⟨R, hR⟩, Subtype.ext hRa⟩)
  have h3 : Nat.card {x : selmerTwoPower E // 2 ^ n • x = 0} ≤ Nat.card (selmerAt E n) := by
    refine Nat.card_le_card_of_surjective
      (fun c : selmerAt E n => (⟨selmerAtToTwoPower E n c, ?_⟩ :
        {x : selmerTwoPower E // 2 ^ n • x = 0})) ?_
    · refine Subtype.ext ?_
      rw [AddSubgroup.coe_nsmul]
      change 2 ^ n • jH E n (c : H1 G (E.TorsionCoeff (2 ^ n))) = 0
      rw [← map_nsmul, nsmul_H1_eq_zero (fun P => AddSubgroup.torsionBy.nsmul P), map_zero]
    · rintro ⟨⟨c, hc⟩, hx⟩
      have hx' : 2 ^ n • c = 0 := by
        have := congrArg Subtype.val hx
        rwa [AddSubgroup.coe_nsmul] at this
      obtain ⟨c', hc', hcc⟩ := exists_selmerAt_of_nsmul_eq_zero E n c hc hx'
      exact ⟨⟨c', hc'⟩, Subtype.ext (Subtype.ext hcc)⟩
  exact ⟨h1, h2, h3, h4⟩

/-- **Selmer corank one gives Mordell–Weil rank one**, for `E(ℚ)` finitely generated and
`Sha(E/ℚ)` finite. -/
theorem finrank_eq_one_of_selmerCorankOne (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hfg : AddGroup.FG E.toAffine.Point)
    (hsha : Finite (ZInQ.Manuscript.SelmerTwoPower.sha E))
    (h : ZInQ.Manuscript.SelmerTwoPower.SelmerCorankOne E) :
    Module.finrank ℤ E.toAffine.Point = 1 := by
  obtain ⟨F, _, _, ⟨e⟩⟩ := h
  have := hfg
  have hT : Finite {x : E.toAffine.Point // ∃ k : ℕ, 2 ^ k • x = 0} := finite_two_power_torsion
  have key : ∀ n : ℕ,
      2 ^ (n * Module.finrank ℤ E.toAffine.Point) ≤
        Nat.card {x : E.toAffine.Point // ∃ k : ℕ, 2 ^ k • x = 0} *
          Nat.card {x : selmerTwoPower E // 2 ^ n • x = 0} ∧
      Nat.card {x : selmerTwoPower E // 2 ^ n • x = 0} ≤
        2 ^ (n * Module.finrank ℤ E.toAffine.Point) *
          Nat.card (AddCommGroup.torsion E.toAffine.Point) * Nat.card (sha E) ∧
      2 ^ n ≤ Nat.card {x : selmerTwoPower E // 2 ^ n • x = 0} ∧
      Nat.card {x : selmerTwoPower E // 2 ^ n • x = 0} ≤ 2 ^ n * Nat.card F := by
    intro n
    obtain ⟨hSfin, hS1, hS2⟩ := torsion_card_bounds e n
    obtain ⟨-, hQfin, hQ1, hQ2⟩ := quotient_card_bounds (A := E.toAffine.Point) n
    obtain ⟨b1, b2, b3, b4⟩ := selmerAt_card_bounds E n hsha hSfin
    rw [mul_one] at hS1 hS2
    exact ⟨hQ1.trans (b1.trans b4), b3.trans (b2.trans (Nat.mul_le_mul_right _ hQ2)), hS1, hS2⟩
  refine rank_eq_one_of_bounds
    (C₁ := Nat.card {x : E.toAffine.Point // ∃ k : ℕ, 2 ^ k • x = 0} + Nat.card F)
    (C₂ := Nat.card (AddCommGroup.torsion E.toAffine.Point) * Nat.card (sha E) + 1)
    (fun n => Nat.card {x : selmerTwoPower E // 2 ^ n • x = 0}) ?_ ?_ ?_ ?_
  · intro n
    exact (key n).1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · intro n
    refine (key n).2.1.trans ?_
    rw [mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · intro n
    exact (key n).2.2.1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · intro n
    refine (key n).2.2.2.trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end ZInQ.Bridge
