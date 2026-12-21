import ZInQKernel.Contrib.OneProof.Ms3StageInverse.ConeBound
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Disk
import ZInQKernel.Contrib.OneProof.RC.Local.TameFreeModel

/-!
# The two singular disks: cohomology killed by the determinant

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5334): the singular complex
`Q = [T --Φ − r--> T]` in degrees one and two has cohomology killed by `det(Φ − r)`, which is
`r (r + 1 − a_r)` when `tr Φ = a_r` and `det Φ = r`.

* `gKilled_cx3_zero` (PROVED): `[0 → M --φ--> M]` is killed by any `μ` killing `ker φ` and
  `coker φ`;
* `gKilled_mul_left`, `gKilled_prodGCx` (PROVED);
* **`gKilled_twoSingCx`** (PROVED): main's two singular disks `twoSingCx F q z zi` are killed by
  `det(z F − q) · det(zi F − q)`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Local
open Matrix

variable {A : Type} [CommRing A]

/-- **A three-term complex `[0 → M --φ--> M]` is killed by `μ`** when `μ` kills the kernel and
the cokernel of `φ`. PROVED. -/
theorem gKilled_cx3_zero {M : Type} [AddCommGroup M] [Module A M] (φ : M →ₗ[A] M) (μ : A)
    (hker : ∀ x, φ x = 0 → μ • x = 0) (hcoker : ∀ x, ∃ y, φ y = μ • x) :
    GKilled (cx3 (0 : PUnit →ₗ[A] M) φ (fun _ => by simp)) μ := by
  intro i j k hij hjk x hx
  rcases j with ((_ | _ | _ | j) | j)
  · obtain rfl : i = -1 := by rw [Int.ofNat_eq_natCast] at hij; omega
    exact ⟨PUnit.unit, rfl⟩
  · obtain rfl : i = 0 := by rw [Int.ofNat_eq_natCast] at hij; omega
    obtain rfl : k = 2 := by rw [Int.ofNat_eq_natCast] at hjk; omega
    refine ⟨PUnit.unit, ?_⟩
    exact (hker x hx).symm
  · obtain rfl : i = 1 := by rw [Int.ofNat_eq_natCast] at hij; omega
    obtain ⟨y, hy⟩ := hcoker x
    exact ⟨y, hy⟩
  · obtain rfl : i = Int.ofNat (j + 2) := by
      rw [Int.ofNat_eq_natCast] at hij
      rw [Int.ofNat_eq_natCast]
      omega
    exact ⟨0, rfl⟩
  · obtain rfl : i = Int.negSucc (j + 1) := by
      rw [Int.negSucc_eq] at hij
      rw [Int.negSucc_eq]
      omega
    exact ⟨PUnit.unit, rfl⟩

/-- Killing by `μ` gives killing by `ν μ`. PROVED. -/
theorem gKilled_mul_left {C : GCx A} {μ : A} (h : GKilled C μ) (ν : A) : GKilled C (ν * μ) := by
  intro i j k hij hjk x hx
  obtain ⟨y, hy⟩ := h i j k hij hjk x hx
  exact ⟨ν • y, by rw [map_smul, hy, smul_smul]⟩

/-- **A direct sum of complexes killed by `μ` and `ν` is killed by `μ ν`.** PROVED. -/
theorem gKilled_prodGCx {X Y : GCx A} {μ ν : A} (hX : GKilled X μ) (hY : GKilled Y ν) :
    GKilled (prodGCx X Y) (μ * ν) := by
  intro i j k hij hjk x hx
  obtain ⟨x₁, x₂⟩ := x
  have h1 : X.d j k hjk x₁ = 0 := congrArg Prod.fst hx
  have h2 : Y.d j k hjk x₂ = 0 := congrArg Prod.snd hx
  obtain ⟨y₁, hy₁⟩ := hX i j k hij hjk x₁ h1
  obtain ⟨y₂, hy₂⟩ := hY i j k hij hjk x₂ h2
  refine ⟨(ν • y₁, μ • y₂), Prod.ext ?_ ?_⟩
  · change X.d i j hij (ν • y₁) = (μ * ν) • x₁
    rw [map_smul, hy₁, smul_smul, mul_comm]
  · change Y.d i j hij (μ • y₂) = (μ * ν) • x₂
    rw [map_smul, hy₂, smul_smul]

/-- **A singular disk of a `2 × 2` matrix is killed by `det(N − q)`.** PROVED. -/
theorem gKilled_singCx (N : Matrix (Fin 2) (Fin 2) A) (q : ℕ) :
    GKilled (singCx (Matrix.toLin' N) q)
      (N - (q : A) • (1 : Matrix (Fin 2) (Fin 2) A)).det := by
  refine gKilled_cx3_zero _ _ (fun x hx => ?_) (fun x => ?_)
  · rw [frobQ_toLin'] at hx
    exact det_smul_eq_zero_of_mulVec_eq_zero _ hx
  · refine ⟨(N - (q : A) • (1 : Matrix (Fin 2) (Fin 2) A)).adjugate *ᵥ x, ?_⟩
    rw [frobQ_toLin']
    exact mulVec_adjugate_mulVec _ x

/-- **The two singular disks are killed by `det(z F − q) · det(zi F − q)`.** PROVED. -/
theorem gKilled_twoSingCx (F : Matrix (Fin 2) (Fin 2) A) (q : ℕ) (z zi : A) :
    GKilled (twoSingCx F q z zi)
      ((z • F - (q : A) • (1 : Matrix (Fin 2) (Fin 2) A)).det *
        (zi • F - (q : A) • (1 : Matrix (Fin 2) (Fin 2) A)).det) :=
  gKilled_prodGCx (gKilled_singCx (z • F) q) (gKilled_singCx (zi • F) q)

/-- **At the moving prime**: with `z = zi = 1`, `tr F = a` and `det F = q`, the two singular
disks are killed by `(q (q + 1 − a))²`. PROVED. -/
theorem gKilled_twoSingCx_frob (F : Matrix (Fin 2) (Fin 2) A) (q : ℕ) {a : A}
    (ha : F.trace = a) (hq : F.det = (q : A)) :
    GKilled (twoSingCx F q 1 1)
      (((q : A) * ((q : A) + 1 - a)) * ((q : A) * ((q : A) + 1 - a))) := by
  have h := gKilled_twoSingCx F q 1 1
  rw [one_smul, det_sub_smul_one_eq F ha hq] at h
  exact h

end ZInQ.Contrib.OneProof.Ms3StageInverse
