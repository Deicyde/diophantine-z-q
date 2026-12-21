import ZInQBridge.Counting

/-!
# A counting lemma for homomorphisms with small kernel and small image
-/

namespace ZInQ.Bridge

/-- If the kernel of `f : A →+ B` is covered by the image of a map `g` from a finite type `C`, and
`f` takes its values in a finite set `t`, then `A` is finite of cardinality at most `|C| * |t|`. -/
theorem card_le_mul_of_ker_le {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [Finite C]
    (f : A →+ B) (g : C → A) (t : Set B) (ht : t.Finite) (hft : ∀ a, f a ∈ t)
    (h : ∀ a, f a = 0 → ∃ c, g c = a) :
    Finite A ∧ Nat.card A ≤ Nat.card C * Nat.card t := by
  classical
  have hker : ∀ k : f.ker, ∃ c, g c = (k : A) := fun k => h k k.2
  choose s hs using hker
  have hsinj : Function.Injective s := fun k k' hk => Subtype.ext (by rw [← hs k, ← hs k', hk])
  have : Finite f.ker := Finite.of_injective s hsinj
  have h1 : Nat.card f.ker ≤ Nat.card C := Nat.card_le_card_of_injective s hsinj
  have : Finite t := ht
  let r : f.range → t := fun y => ⟨y, by obtain ⟨a, ha⟩ := y.2; rw [← ha]; exact hft a⟩
  have hrinj : Function.Injective r :=
    fun y y' hy => Subtype.ext (congrArg (fun z : t => (z : B)) hy)
  have : Finite f.range := Finite.of_injective r hrinj
  have h2 : Nat.card f.range ≤ Nat.card t := Nat.card_le_card_of_injective r hrinj
  have : Finite (A ⧸ f.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange f).symm.toEquiv
  have h3 : Nat.card (A ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  have h4 : Nat.card A = Nat.card (A ⧸ f.ker) * Nat.card f.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have hA : Finite A := Nat.finite_of_card_ne_zero
    (by rw [h4]; exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  refine ⟨hA, ?_⟩
  rw [h4, h3, mul_comm]
  exact Nat.mul_le_mul h1 h2

end ZInQ.Bridge
