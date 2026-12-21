import ZInQKernel.Contrib.LocalCoh.FinDual

/-!
# Finite duality for a self-annihilating subgroup (lane C, R5, generic)

For a finite group `H` killed by `n` with a pairing `w : H → Hom(H, ℤ/n)` that is perfect on the
left, and a subgroup `K` equal to its left annihilator:

* `quotSelfAnnEquiv` (definition): `H ⧸ K ≃+ Hom(K, ℤ/n)`, `[y] ↦ (w y)|_K`;
* `natCard_mul_self_of_annL_eq` (PROVED): `|K| · |K| = |H|`;
* `annLEquivHom` (definition): `annL(S) ≃+ Hom(H ⧸ S, ℤ/n)` for any subgroup `S`.

Kinds: definitions and PROVED theorems. No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

section SelfAnn

variable {n : ℕ} [NeZero n] {H : Type} [AddCommGroup H] [Finite H] (hH : ∀ y : H, n • y = 0)
  (w : H →+ H →+ ZMod n) (hw : Function.Bijective w)

/-- `annL(S) ≃+ Hom(H ⧸ S, ℤ/n)`, `t ↦ (w t)` read on the quotient. -/
def annLEquivHom (S : AddSubgroup H) : annL w S ≃+ (H ⧸ S →+ ZMod n) where
  toFun t := QuotientAddGroup.lift S (w t) (fun s hs => (mem_annL w S t).mp t.2 s hs)
  invFun g := ⟨(Equiv.ofBijective w hw).symm (g.comp (QuotientAddGroup.mk' S)), by
    rw [mem_annL]
    intro s hs
    have h : w ((Equiv.ofBijective w hw).symm (g.comp (QuotientAddGroup.mk' S))) =
        g.comp (QuotientAddGroup.mk' S) := (Equiv.ofBijective w hw).apply_symm_apply _
    rw [h, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff s).mpr hs, map_zero]⟩
  left_inv t := Subtype.ext ((Equiv.ofBijective w hw).symm_apply_apply t)
  right_inv g := by
    ext x
    exact congrArg (fun φ : H →+ ZMod n => φ x) ((Equiv.ofBijective w hw).apply_symm_apply _)
  map_add' s t := by
    ext x
    change w ((s : H) + (t : H)) x = w s x + w t x
    rw [map_add, AddMonoidHom.add_apply]

include hH hw in
/-- **`|K|² = |H|`** for a subgroup equal to its left annihilator. PROVED. -/
theorem natCard_mul_self_of_annL_eq (K : AddSubgroup H) (hK : annL w K = K) :
    Nat.card K * Nat.card K = Nat.card H := by
  have h1 := natCard_annL hH w hw K
  rw [hK] at h1
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K, ← h1]

include hH hw in
/-- **`H ⧸ K ≃+ Hom(K, ℤ/n)`** for a subgroup equal to its left annihilator. -/
def quotSelfAnnEquiv (K : AddSubgroup H) (hK : annL w K = K) : (H ⧸ K) ≃+ (K →+ ZMod n) :=
  (QuotientAddGroup.quotientAddEquivOfEq hK.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ((resHom (n := n) K).comp w)
      ((resHom_surjective hH K).comp hw.2))

end SelfAnn

end ZInQ.Contrib.LocalCoh
