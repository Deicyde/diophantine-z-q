import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.Disk
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ULim

/-!
# Central fibre lane: non-vacuity witnesses (rule 7)

Each main statement of the lane so far is applied at a concrete instance whose hypotheses are
proved, so none of them is vacuous:

* `budget_tail_of_numeric` at `M2 = ℤ_[2]`, `M3 = PUnit`, `hK = tK = 0`;
* `limit_read` at the zero complex `Fin 1 → Fin 1 → Fin 1` (reduced homology of length `n`);
* `fH1_bijective` and `cone_five` at the cone of the identity of the zero complex `ℤ_[2]`;
* `disk_of_stage_bound` at the identity matrix;
* `ulimZ` at a constant `2`-adic integer.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Module Submodule

theorem length_torsion_self : length ℤ_[2] (torsion ℤ_[2] ℤ_[2]) = 0 := by
  rw [length_eq_zero_iff]
  refine ⟨fun x y => ?_⟩
  have hx : ∀ z : torsion ℤ_[2] ℤ_[2], z = 0 := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hz
    have : (a : ℤ_[2]) * z = 0 := ha
    have hz0 : z = 0 := (mul_eq_zero.mp this).resolve_left (nonZeroDivisors.coe_ne_zero a)
    exact Subtype.ext hz0
  rw [hx x, hx y]

/-- NV: the numerical realization at `ℤ_[2]`. -/
theorem nv_budget_tail :
    ∃ (H2C J H3C : Type) (_ : AddCommGroup H2C) (_ : Module ℤ_[2] H2C) (_ : AddCommGroup J)
      (_ : Module ℤ_[2] J) (_ : AddCommGroup H3C) (_ : Module ℤ_[2] H3C)
      (i : H2C →ₗ[ℤ_[2]] ℤ_[2]) (j : ℤ_[2] →ₗ[ℤ_[2]] J) (δ : J →ₗ[ℤ_[2]] H3C)
      (l : H3C →ₗ[ℤ_[2]] PUnit.{1}),
      (Function.Injective i ∧ Function.Exact i j ∧ Function.Exact j δ ∧ Function.Exact δ l ∧
        Function.Surjective l) ∧
      length ℤ_[2] H3C = (0 : ℕ) ∧ length ℤ_[2] (torsion ℤ_[2] H2C) = (0 : ℕ) ∧
      length ℤ_[2] J = ((0 - 0 + (0 - 0) : ℕ) : ℕ∞) ∧ finrank ℤ_[2] H2C = 1 :=
  budget_tail_of_numeric (M2 := ℤ_[2]) (M3 := PUnit.{1}) (hK := 0) (tK := 0) (ℓ2 := 0) (ℓ3 := 0)
    (Module.finrank_self ℤ_[2]) (by rw [length_torsion_self]; rfl)
    (by rw [Nat.cast_zero, length_eq_zero_iff]; infer_instance) le_rfl le_rfl

/-- The reduced homology of the zero complex on `Fin 1` has length `n`. -/
theorem length_HKZ_zero (n : ℕ) :
    length ℤ_[2] (HK (linZ n (0 : Matrix (Fin 1) (Fin 1) ℤ_[2]))
      (linZ n (0 : Matrix (Fin 1) (Fin 1) ℤ_[2]))) = (1 * n + 0 : ℕ) := by
  have e := length_HKZ_add (d' := (0 : Matrix (Fin 1) (Fin 1) ℤ_[2]))
    (d := (0 : Matrix (Fin 1) (Fin 1) ℤ_[2])) (by simp) n
  have hz : linZ n (0 : Matrix (Fin 1) (Fin 1) ℤ_[2]) = 0 := by
    apply LinearMap.ext; intro x; funext i
    simp [linZ]
  have hc : length ℤ_[2] ((Fin 1 → Zn n) ⧸ LinearMap.range (linZ n (0 : Matrix (Fin 1) (Fin 1)
      ℤ_[2]))) = (n : ℕ) := by
    rw [hz, LinearMap.range_zero, (Submodule.quotEquivOfEqBot _ rfl).length_eq, length_zn_pi,
      Fintype.card_fin, one_mul]
  rw [hc, Fintype.card_fin, one_mul] at e
  have hfin : length ℤ_[2] (HK (linZ n (0 : Matrix (Fin 1) (Fin 1) ℤ_[2]))
      (linZ n (0 : Matrix (Fin 1) (Fin 1) ℤ_[2]))) ≠ ⊤ := by
    intro h; rw [h] at e
    exact ENat.natCast_ne_top (n + n) (by rw [Nat.cast_add]; exact e.symm)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hm] at e ⊢
  norm_cast at e ⊢
  omega

/-- NV: `limit_read` at the zero complex on `Fin 1`. -/
theorem nv_limit_read :
    finrank ℤ_[2] (HK (lin (0 : Matrix (Fin 1) (Fin 1) ℤ_[2]))
      (lin (0 : Matrix (Fin 1) (Fin 1) ℤ_[2]))) = 1 :=
  (limit_read (d' := (0 : Matrix (Fin 1) (Fin 1) ℤ_[2])) (d := 0) (by simp)
    ⟨0, fun n _ => length_HKZ_zero n⟩).1

section ConeId

/-- The zero map on `ℤ_[2]`. -/
abbrev z0 : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2] := 0

theorem cone_id_H0 : Subsingleton (HK (cm1 z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]))
    (cmid z0 z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]))) := by
  refine ⟨fun u v => ?_⟩
  have hz : ∀ w : HK (cm1 z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]))
      (cmid z0 z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2])), w = 0 := by
    intro w
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hk_induction w
    rw [hk_mk_eq_zero]
    have h := LinearMap.mem_ker.mp hxy
    rw [cmid_apply, Prod.mk_eq_zero] at h
    have hx : x = 0 := by simpa using h.2
    subst hx
    exact ⟨y, by simp [cm1_apply]⟩
  rw [hz u, hz v]

theorem cone_id_H1 : Subsingleton (HK (cmid z0 z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]))
    (cmid z0 z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]))) := by
  refine ⟨fun u v => ?_⟩
  have hz : ∀ w : HK (cmid z0 z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]))
      (cmid z0 z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2])), w = 0 := by
    intro w
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hk_induction w
    rw [hk_mk_eq_zero]
    have h := LinearMap.mem_ker.mp hxy
    rw [cmid_apply, Prod.mk_eq_zero] at h
    have hx : x = 0 := by simpa using h.2
    subst hx
    exact ⟨(y, 0), by simp [cmid_apply]⟩
  rw [hz u, hz v]

theorem cone_id_H3 : Subsingleton (HK (ctop z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]))
    (0 : ℤ_[2] →ₗ[ℤ_[2]] PUnit.{1})) := by
  refine ⟨fun u v => ?_⟩
  have hz : ∀ w : HK (ctop z0 (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]))
      (0 : ℤ_[2] →ₗ[ℤ_[2]] PUnit.{1}), w = 0 := by
    intro w
    obtain ⟨y, hy, rfl⟩ := hk_induction w
    rw [hk_mk_eq_zero]
    exact ⟨(y, 0), by simp [ctop_apply]⟩
  rw [hz u, hz v]

theorem sq_id : z0 ∘ₗ (LinearMap.id : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2]) = LinearMap.id ∘ₗ z0 := by
  rw [LinearMap.comp_id, LinearMap.id_comp]

/-- NV: the cone hypotheses hold at the cone of the identity. -/
theorem nv_cone :
    Function.Bijective (fH1 (a0 := z0) (a1 := z0) (b0 := z0) (b1 := z0)
      (f0 := LinearMap.id) (f1 := LinearMap.id) (f2 := LinearMap.id) sq_id sq_id) :=
  fH1_bijective sq_id sq_id cone_id_H0 cone_id_H1

theorem nv_cone_five :
    Function.Injective (fH2 (a1 := z0) (a2 := z0) (b1 := z0) (b2 := z0) (f1 := LinearMap.id)
      (f2 := LinearMap.id) (f3 := LinearMap.id) sq_id sq_id) :=
  (cone_five (b0 := z0) (ZX := PUnit.{1}) (ZY := PUnit.{1}) sq_id sq_id cone_id_H1 cone_id_H3).1

end ConeId

/-- NV: the stage bound holds for the identity disk. -/
theorem nv_disk : LinearMap.ker (lin (1 : Matrix (Fin 1) (Fin 1) ℤ_[2])) = ⊥ := by
  refine (disk_of_stage_bound (1 : Matrix (Fin 1) (Fin 1) ℤ_[2]) (c := 0)
    (fun N => ⟨N, le_rfl, ?_⟩)).1
  have hr : LinearMap.range (linZ N (1 : Matrix (Fin 1) (Fin 1) ℤ_[2])) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    exact ⟨y, by funext i; simp [linZ]⟩
  rw [hr, length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr rfl)]
  rfl

/-- NV: `ulimZ` recovers a constant `2`-adic integer. -/
theorem nv_ulimZ (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    ulimZ U hU (fun s => PadicInt.toZModPow s (1 : ℤ_[2])) = 1 :=
  ulimZ_toZModPow U hU 1

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
