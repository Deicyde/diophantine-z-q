import ZInQKernel.Size.Majorants.Cutoff
import ZInQKernel.Progressions.Final.Instance
import ZInQKernel.Syntax.Recipes.Literal
import ZInQKernel.Compiler.NodeBound.Check
import ZInQKernel.Qualitative.Precision

/-!
# Template estimates with a variable height constant

The multiplication guard is determined by the chosen height multiplier `m`. The
base of the majorant is one larger than this guard. The fixed library uses the
same indices as in `ZInQKernel.Size.Majorants.Cutoff`. The additional scalar
template uses four indices depending on `m`, checked separately below.

The index estimate adapts the argument of `ZInQ.Size.admissible_cutoff` in
that file (Deicyde/diophantine-z-q contributors, Apache 2.0).
-/

namespace ZInQ.DegreeBound

open ZInQ.Syntax ZInQ.Size ZInQ.Qualitative
open ZInQ.Size.AmbientPow

/-- The variable guard bound used for the template majorants. -/
def base (m : ℕ) : ℕ := (48 * m) ^ 13 + 1

private theorem twenty_le {m : ℕ} (hm : 2 ^ 2 ^ 4624 ≤ m) : 2 ^ 20 ≤ m :=
  (show 2 ^ 20 ≤ 2 ^ 2 ^ 5 by norm_num).trans
    ((two_pow_two_pow_mono (by decide : 5 ≤ 4624)).trans hm)

private theorem le_guard (m : ℕ) : m ≤ (48 * m) ^ 13 :=
  (Nat.le_mul_of_pos_left m (by decide : 0 < 48)).trans (le_self_natPow (by decide))

theorem base_large {m : ℕ} (hm : 2 ^ 2 ^ 4624 ≤ m) : 2 ^ 20 ≤ base m :=
  (twenty_le hm).trans ((le_guard m).trans (Nat.le_add_right _ 1))

private theorem variable_indices {m : ℕ} (hm : 1 ≤ m) : 2 * m + 2 ≤ base m := by
  calc
    2 * m + 2 ≤ 48 * m + 1 := by omega
    _ ≤ (48 * m) ^ 13 + 1 := Nat.add_le_add_right (le_self_natPow (by decide)) 1

private theorem twice_tower_le {i j : ℕ} (h : i + 1 = j) :
    2 * 2 ^ 2 ^ i ≤ 2 ^ 2 ^ j := by
  subst j
  exact two_mul_two_pow_two_pow_le i

private theorem fixed_indices {c : ℤ} (hc : c.natAbs < 2 ^ 2 ^ 24)
    {n : ℤ} (hn : n ∈ psiIndices FixedConst.cstar.value c) :
    n.natAbs + 1 ≤ 2 ^ 2 ^ 4618 := by
  obtain ⟨ε, hε, hn⟩ := List.mem_flatMap.1 hn
  have small : 1399 < (2 : ℕ) ^ 2 ^ 4617 :=
    (show 1399 < 2 ^ 2 ^ 4 by norm_num).trans_le (two_pow_two_pow_mono (by decide))
  have hεX : ε.natAbs < 2 ^ 2 ^ 4617 := by
    simp only [integerConstants, List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [FixedConst.value_cstar, Int.natAbs_natCast]
      exact cstar_lt catalogueBound8
    · exact (show (4 : ℤ).natAbs ≤ 1399 by decide).trans_lt small
    · exact (show (2 : ℤ).natAbs ≤ 1399 by decide).trans_lt small
    · exact (show (3 : ℤ).natAbs ≤ 1399 by decide).trans_lt small
    · exact hc.trans_le (two_pow_two_pow_mono (by decide))
    · exact small
  exact (natAbs_psi_le hn).trans
    ((two_mul_add_two_le hεX).trans (twice_tower_le (by decide : 4617 + 1 = 4618)))

private theorem library_bound {m : ℕ} (hm : 2 ^ 2 ^ 4624 ≤ m) :
    LibraryAdmissible (base m) specConstructors FixedConst.cstar.value FixedConst.ell.value
      (guardCutoff m) (Compiler.Universal.c3 : ℤ) := by
  have hB := base_large hm
  refine ⟨hB, specConstructors_bounds hB, ?_, ?_, ?_⟩
  · intro n hn
    have hc : (Compiler.Universal.c3 : ℤ).natAbs < 2 ^ 2 ^ 24 := by
      rw [Int.natAbs_natCast]
      exact Compiler.Universal.c3_lt'
    exact (fixed_indices hc hn).trans
      ((two_pow_two_pow_mono (by decide : 4618 ≤ 4624)).trans
        (hm.trans ((le_guard m).trans (Nat.le_add_right _ 1))))
  · rw [FixedConst.value_ell]
    exact fixed_cond_of ((ell_lt catalogueBound8).le.trans
      ((two_pow_two_pow_mono (by decide : 4623 ≤ 4624)).trans (hm.trans (le_guard m))))
  · have eq : guardCutoff m = (((48 * m) ^ 13 : ℕ) : ℤ) := by
      simp only [guardCutoff, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [eq]
    exact guard_cond_of _

theorem test_maj {m : ℕ} (hm : 2 ^ 2 ^ 4624 ≤ m) :
    Maj (base m) 7
      (valueTestTemplate specConstructors FixedConst.cstar.value FixedConst.ell.value
        (guardCutoff m)).poly :=
  valueTestTemplate_maj (base_large hm) (library_bound hm).multiply_maj

theorem scale_maj {m : ℕ} (hm : 2 ^ 2 ^ 4624 ≤ m) :
    Maj (base m) 2 (scalarTemplate specConstructors (m : ℤ)).poly := by
  have hB := base_large hm
  refine scalarTemplate_maj hB specConstructors (m : ℤ) fun n hn c => ?_
  have hidx : n.natAbs + 1 ≤ base m := by
    refine (natAbs_psi_le hn).trans ?_
    rw [Int.natAbs_natCast]
    exact variable_indices (one_le_of_two_pow_twenty_le (twenty_le hm))
  exact sz_of_constructor_bound (one_le_of_two_pow_twenty_le hB)
    ((specConstructors_bounds hB).psi n hidx c)

theorem close_bound {m : ℕ} (hm : 2 ^ 2 ^ 4624 ≤ m) :
    Maj (base m) 235 (getEx (precisionLibrary (guardCutoff m)) 2).poly := by
  unfold precisionLibrary
  exact close_maj (library_bound hm)
    (precisionShape_of Compiler.NodeCheck.haltingAddMulBound _)

private theorem base_power {t : ℕ} (ht : 192 ≤ t) : base (4 * t) ≤ t ^ 27 := by
  have h : 48 * (4 * t) ≤ t ^ 2 := by
    rw [← Nat.mul_assoc, sq]
    exact Nat.mul_le_mul_right t ht
  have hpow : (48 * (4 * t)) ^ 13 ≤ t ^ 26 :=
    (natPow_le_natPow_left h 13).trans_eq (natPow_mul t 2 13).symm
  exact Nat.succ_le_of_lt
    (hpow.trans_lt (natPow_lt_natPow_right (by omega : 1 < t) (by decide : 26 < 27)))

/-- For the height multiplier `4t`, the level-256 majorant fits the degree cap. -/
theorem degree_cap {t : ℕ} (ht : 2 ^ 2 ^ 4624 ≤ t) :
    base (4 * t) ^ 2048 ≤ t ^ 65536 := by
  have ht' := twenty_le ht
  have h := base_power ((show 192 ≤ 2 ^ 20 by decide).trans ht')
  calc
    _ ≤ (t ^ 27) ^ 2048 := natPow_le_natPow_left h 2048
    _ = t ^ (27 * 2048) := (natPow_mul t 27 2048).symm
    _ ≤ t ^ 65536 := natPow_le_natPow_right (one_le_of_two_pow_twenty_le ht') (by decide)

end ZInQ.DegreeBound
