import ZInQKernel.Contrib.OneProof.Ms3StageInverse.BaseChange
import ZInQKernel.Contrib.OneProof.RC.Limits.GradedModel

/-!
# Cohomology killed by a scalar: cones and retracts

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342): the cone of the stage comparison is
homotopy equivalent to the two singular disks at the moving prime, whose cohomology is killed by
`d_s`; this bounds the kernel and the cokernel of the comparison on cohomology.

* `GKilled C μ` (definition): every cocycle of `C`, times `μ`, is a coboundary.
* `gLamQI_of_coneKilled` (PROVED): if the cohomology of the cone of `f` is killed by `μ`, the
  kernel and the cokernel of `f` on cohomology are killed by `μ`.
* `gKilled_of_gRetract` (PROVED): killing passes from a retract of a complex to the complex,
  through a strong deformation retraction.

Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Contrib.CloudB3RC53.PairedFunctional

section Killed

variable {S : Type} [CommRing S]

/-- **The cohomology of `C` is killed by `μ`**: `μ` times every cocycle is a coboundary.
Definition. -/
def GKilled (C : GCx S) (μ : S) : Prop :=
  ∀ (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (x : C.X j), C.d j k hjk x = 0 →
    ∃ y, C.d i j hij y = μ • x

variable {E F : GCx S} (f : GHom E F)

/-- **A cone with cohomology killed by `μ` gives the bound `μ`** on the kernel and the cokernel
of `f` on cohomology, in every degree. PROVED. -/
theorem gLamQI_of_coneKilled {μ : S} (h : GKilled (coneCx f) μ) (D : Set ℤ) : GLamQI f μ D where
  ker j _ i hij x hx y hy := by
    obtain rfl : i = j - 1 := by omega
    have e2 : ∀ (m : ℤ) (h₁ : j = m) (h₂ : j - 1 + 1 = m),
        f.f j m h₁ x - F.d (j - 1) m h₂ y = 0 := by
      intro m h₁ h₂
      subst h₁
      rw [hy, sub_self]
    have hc : (coneCx f).d j (j + 1) rfl (x, y) = 0 := Prod.ext hx (e2 _ _ _)
    obtain ⟨a, ha⟩ := h (j - 1) j (j + 1) (by omega) rfl (x, y) hc
    exact ⟨a.1, congrArg Prod.fst ha⟩
  coker j _ i hij y hy := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k - 1 := ⟨j + 1, by omega⟩
    obtain rfl : i = k - 1 - 1 := by omega
    have hy' : ∀ (m : ℤ) (h : k - 1 + 1 = m), F.d (k - 1) m h y = 0 := by
      intro m h
      subst h
      exact hy
    have e2 : ∀ (m : ℤ) (h₁ : k = m) (h₂ : k - 1 + 1 = m),
        f.f k m h₁ 0 - F.d (k - 1) m h₂ y = 0 := by
      intro m h₁ h₂
      subst h₁
      rw [map_zero, zero_sub, neg_eq_zero]
      exact hy' k h₂
    have hc : (coneCx f).d k (k + 1) rfl (0, y) = 0 := Prod.ext (map_zero _) (e2 _ _ _)
    obtain ⟨a, ha⟩ := h (k - 1) k (k + 1) (by omega) rfl (0, y) hc
    have h1 : ∀ (m : ℤ) (h : k - 1 + 1 = m), E.d (k - 1) m h a.1 = 0 := by
      intro m h
      have e := congrArg Prod.fst ha
      have : m = k := by omega
      subst this
      exact e.trans (smul_zero μ)
    have h2 : f.f (k - 1) (k - 1) rfl a.1 - F.d (k - 1 - 1) (k - 1) (by omega) a.2 = μ • y :=
      congrArg Prod.snd ha
    refine ⟨a.1, h1 _ rfl, -a.2, ?_⟩
    rw [map_neg, ← sub_eq_add_neg]
    exact h2.symm

/-- **Killing passes to a complex from its strong deformation retract.** PROVED. -/
theorem gKilled_of_gRetract {X Y : GCx S} (R : ZInQ.Manuscript.RC.Limits.GRetract X Y) {μ : S}
    (hY : GKilled Y μ) : GKilled X μ := by
  intro i j k hij hjk x hx
  have hpx : Y.d j k hjk (R.p.f j j rfl x) = 0 := by
    rw [← R.p.comm j k j k rfl hjk hjk rfl x, hx, map_zero]
  obtain ⟨y, hy⟩ := hY i j k hij hjk _ hpx
  have hhom := R.homotopy j x
  obtain rfl : i = j - 1 := by omega
  obtain rfl : k = j + 1 := by omega
  refine ⟨R.i.f (j - 1) (j - 1) rfl y + μ • R.h j (j - 1) (by omega) x, ?_⟩
  have hd : X.d j (j + 1) rfl x = 0 := hx
  rw [hd, map_zero, add_zero] at hhom
  have hx' : R.i.f j j rfl (R.p.f j j rfl x) + X.d (j - 1) j hij (R.h j (j - 1) (by omega) x) =
      x := by rw [← hhom, add_sub_cancel]
  rw [map_add, map_smul, ← R.i.comm (j - 1) j (j - 1) j rfl hij hij rfl y, hy, map_smul,
    ← smul_add, hx']

/-- **Killing pulls back along a map invertible on cohomology** (kernel bound `1`). PROVED. -/
theorem gKilled_of_gLamQI_one_left {C C' : GCx S} (φ : GHom C C') {μ : S}
    (hφ : GLamQI φ 1 Set.univ) (h' : GKilled C' μ) : GKilled C μ := by
  intro i j k hij hjk x hx
  obtain rfl : k = j + 1 := by omega
  have hφx : C'.d j (j + 1) hjk (φ.f j j rfl x) = 0 := by
    rw [← φ.comm j (j + 1) j (j + 1) rfl hjk hjk rfl x, hx, map_zero]
  obtain ⟨y', hy'⟩ := h' i j (j + 1) hij hjk _ hφx
  have hx' : C.d j (j + 1) rfl (μ • x) = 0 := by rw [map_smul, hx, smul_zero]
  obtain ⟨x'', hx''⟩ := hφ.ker j (Set.mem_univ j) i hij (μ • x) hx' y'
    (by rw [map_smul, hy'])
  exact ⟨x'', by rw [hx'', one_smul]⟩

/-- **Killing pushes forward along a map invertible on cohomology** (cokernel bound `1`).
PROVED. -/
theorem gKilled_of_gLamQI_one_right {C C' : GCx S} (φ : GHom C C') {μ : S}
    (hφ : GLamQI φ 1 Set.univ) (h : GKilled C μ) : GKilled C' μ := by
  intro i j k hij hjk x' hx'
  obtain rfl : k = j + 1 := by omega
  obtain ⟨x, hx, y', hxy⟩ := hφ.coker j (Set.mem_univ j) i hij x' hx'
  obtain ⟨y, hy⟩ := h i j (j + 1) hij hjk x hx
  refine ⟨φ.f i i rfl y + μ • y', ?_⟩
  rw [map_add, map_smul, ← φ.comm i j i j rfl hij hij rfl y, hy, map_smul, ← smul_add, ← hxy,
    one_smul]

end Killed

end ZInQ.Contrib.OneProof.Ms3StageInverse
