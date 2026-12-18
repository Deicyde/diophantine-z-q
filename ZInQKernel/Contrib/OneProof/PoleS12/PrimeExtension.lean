import ZInQKernel.Contrib.OneProof.PoleS12.Realization

/-!
# Adding a prime to a descent matrix

A new prime congruent to one modulo twelve is joined to a single old vertex
outside the support of β. The new row forces equality of those two coordinates,
so the extra term in the old row vanishes. This works for the inhomogeneous
system as well as for the kernel, since the new entry of λ is zero.
-/

namespace ZInQ.Manuscript.PoleS12.PrimeExtension

open Finset ZInQ.Manuscript.PoleRC

private theorem on_support {n : ℕ} (x : ℕ → ZMod 2) (i : Supp n) :
    (Kmat n).mulVec (fun j => x j) i = KS lsymS n.primeFactors x i := by
  rw [kmat_mulVec_eq]
  exact KS_congr (fun k hk => by simp [extV, hk]) i.2

private theorem kernel_on_support {n β : ℕ} (h : MatrixConditions n β)
    (x : ℕ → ZMod 2) (hx : ∀ i ∈ n.primeFactors, KS lsymS n.primeFactors x i = 0) :
    ∃ c e : ZMod 2, ∀ i ∈ n.primeFactors, x i = c + e * (if i ∣ β then 1 else 0) := by
  have he : (Kmat n).mulVec (fun j => x j) = 0 := by
    funext i
    exact (on_support x i).trans (hx i i.2)
  rcases h.2.2.2.1 _ he with h0 | h1 | hb | hc
  · exact ⟨0, 0, fun i hi => by simpa using congrFun h0 ⟨i, hi⟩⟩
  · exact ⟨1, 0, fun i hi => by simpa using congrFun h1 ⟨i, hi⟩⟩
  · exact ⟨0, 1, fun i hi => by simpa [oneB] using congrFun hb ⟨i, hi⟩⟩
  · exact ⟨1, 1, fun i hi => by simpa [oneB] using congrFun hc ⟨i, hi⟩⟩

/-- An admissible old matrix has an attachment vertex outside β. -/
theorem exists_anchor {n β : ℕ} (h : MatrixConditions n β) :
    ∃ r ∈ n.primeFactors, ¬ r ∣ β := by
  by_contra! hbad
  apply h.2.1
  funext i
  simp [oneB, hbad i i.2]

private theorem at_new {S : Finset ℕ} {p r : ℕ} (hf : p ∉ S) (hr : r ∈ S)
    (hs : ∀ i ∈ S, lsymS i p = if i = r then 1 else 0) (x : ℕ → ZMod 2) :
    KS lsymS (insert p S) x p = x r + x p := by
  rw [KS, erase_insert hf, sum_eq_single_of_mem r hr]
  · rw [hs r hr, ite_eq_left rfl, one_mul]
  · intro i hi hir
    rw [hs i hi, ite_eq_right hir, zero_mul]

private theorem at_old {S : Finset ℕ} {p r : ℕ} (hf : p ∉ S)
    (hs : ∀ i ∈ S, lsymS p i = if i = r then 1 else 0)
    (x : ℕ → ZMod 2) (he : x r + x p = 0) {i : ℕ} (hi : i ∈ S) :
    KS lsymS (insert p S) x i = KS lsymS S x i := by
  have hpi : p ≠ i := fun e => hf (e ▸ hi)
  rw [KS, KS, erase_insert_of_ne hpi, sum_insert (fun h => hf (mem_of_mem_erase h)), hs i hi]
  by_cases hir : i = r
  · rw [hir, add_comm (x p), he, mul_zero, zero_add]
  · rw [ite_eq_right hir, zero_mul, zero_add]

/-- Preserve both the two-dimensional kernel and the exclusion of λ from
its image on adjoining a prime with precisely one nonzero cross symbol. -/
theorem matrixConditions_mul_prime {n β r p : ℕ} (hm : MatrixConditions n β)
    (hn : n % 12 = 11) (hd : β ∣ n) (hr : r ∈ n.primeFactors) (hrb : ¬ r ∣ β)
    (hp : p.Prime) (hp1 : p % 12 = 1) (hf : ¬ p ∣ n)
    (hs : ∀ i ∈ n.primeFactors, lsym (p : ℤ) i = if i = r then 1 else 0) :
    MatrixConditions (n * p) β := by
  have hpf : p ∉ n.primeFactors := fun h => hf (Nat.mem_primeFactors.mp h).2.1
  have hpb : ¬ p ∣ β := fun h => hf (h.trans hd)
  have hsup : (n * p).primeFactors = insert p n.primeFactors := by
    rw [Nat.primeFactors_mul (by omega : n ≠ 0) hp.ne_zero, hp.primeFactors,
      union_comm, singleton_union]
  have hrev : ∀ i ∈ n.primeFactors, lsymS i p = if i = r then 1 else 0 := by
    intro i hi
    have ho := odd3_of_dvd (m := n) (by omega) (by omega) hi
    exact (lsym_recip_one hp ho.1 (by omega) ho.2.1 (fun e => hpf (e ▸ hi))).trans (hs i hi)
  have hzero : ∀ x : ℕ → ZMod 2, KS lsymS (insert p n.primeFactors) x p = 0 → x r + x p = 0 :=
    fun x hx => (at_new hpf hr hrev x).symm.trans hx
  refine matrixConditions_of_KS ?_ ?_ ?_ ?_ ?_ <;> rw [hsup]
  · by_contra! hbad
    apply hm.1
    funext i
    simp [oneB, hbad i (mem_insert_of_mem i.2)]
  · exact ⟨r, mem_insert_of_mem hr, hrb⟩
  · let x : ℕ → ZMod 2 := fun i => if i ∣ β then 1 else 0
    have he : x r + x p = 0 := by simp [x, hrb, hpb]
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact (at_new hpf hr hrev x).trans he
    · exact (at_old hpf hs x he hi).trans ((on_support x ⟨i, hi⟩).symm.trans
        (congrFun hm.2.2.1 ⟨i, hi⟩))
  · intro x hx
    have he := hzero x (hx p (mem_insert_self _ _))
    obtain ⟨c, e, hce⟩ := kernel_on_support hm x fun i hi =>
      (at_old hpf hs x he hi).symm.trans (hx i (mem_insert_of_mem hi))
    refine ⟨c, e, fun i hi => ?_⟩
    rcases mem_insert.mp hi with hi | hi
    · subst i
      have hpr : x p = x r := add_left_cancel (he.trans (z2_add_self _).symm)
      rw [hpr, hce r hr, ite_eq_right hrb, ite_eq_right hpb]
    · exact hce i hi
  · rintro ⟨x, hx⟩
    have he := hzero x ((hx p (mem_insert_self _ _)).trans (lsym_three_of_one hp hp1))
    apply hm.2.2.2.2 (fun i => x i)
    funext i
    exact (on_support x i).trans ((at_old hpf hs x he i.2).symm.trans
      (hx i (mem_insert_of_mem i.2)))

end ZInQ.Manuscript.PoleS12.PrimeExtension

#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.matrixConditions_mul_prime
