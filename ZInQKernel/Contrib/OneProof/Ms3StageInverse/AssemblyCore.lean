import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SplitBound
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.DiskKilled
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.DualQuasiIso

/-!
# The bound for a comparison factored through the switch at the moving prime

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342): the stage comparison factors as a
quasi-isomorphism, then the split inclusion replacing the unramified condition at the moving
prime by the full one, then a quasi-isomorphism. The quotient of the split inclusion retracts
onto the singular complex, whose cohomology is killed by `μ`; hence the kernel and the cokernel
of the comparison on cohomology are killed by `μ`.

* `gLamQI_congr` (PROVED): the bound depends only on the components.
* `gLamQI_one_of_quasiIso` (PROVED): a quasi-isomorphism has bound `1`.
* **`gLamQI_of_factor`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC coneCx_acyclic_of_quasiIso)
open ZInQ.Manuscript.RC.Limits (SplitInclusion GRetract)

variable {S : Type} [CommRing S]

/-- **The bound depends only on the components.** PROVED. -/
theorem gLamQI_congr {E F : GCx S} {f g : GHom E F}
    (hfg : ∀ (n : ℤ) (x : E.X n), f.f n n rfl x = g.f n n rfl x) {μ : S} {D : Set ℤ}
    (hg : GLamQI g μ D) : GLamQI f μ D where
  ker j hj i hij x hx y hy := hg.ker j hj i hij x hx y ((hfg j x).symm.trans hy)
  coker j hj i hij y hy := by
    obtain ⟨x, hx, y', hxy⟩ := hg.coker j hj i hij y hy
    exact ⟨x, hx, y', by rw [hfg j x]; exact hxy⟩

/-- **A quasi-isomorphism has bound `1`** in every degree. PROVED. -/
theorem gLamQI_one_of_quasiIso {E F : GCx S} (f : GHom E F) (hf : QuasiIso (GHom.toCC f))
    (D : Set ℤ) : GLamQI f 1 D :=
  gLamQI_one_of_coneAcyclic f (coneCx_acyclic_of_quasiIso f hf) D

/-- **The bound for a comparison factored through a switch.** If `f = b ∘ σ ∘ a` componentwise,
with `a` and `b` quasi-isomorphisms and `σ` a split inclusion whose quotient retracts onto a
complex with cohomology killed by `μ`, the kernel and the cokernel of `f` on cohomology are
killed by `μ`. PROVED. -/
theorem gLamQI_of_factor {E F X Y T : GCx S} (f : GHom E F) (a : GHom E X)
    (σ : SplitInclusion X Y) (b : GHom Y F)
    (hf : ∀ (n : ℤ) (x : E.X n), f.f n n rfl x = b.f n n rfl (σ.i.f n n rfl (a.f n n rfl x)))
    (ha : QuasiIso (GHom.toCC a)) (hb : QuasiIso (GHom.toCC b)) (R : GRetract σ.quotientCx T)
    {μ : S} (hT : GKilled T μ) : GLamQI f μ Set.univ := by
  have h1 := (gLamQI_splitInclusion σ (gKilled_of_gRetract R hT)).comp
    (gLamQI_one_of_quasiIso a ha Set.univ)
  have h2 := (gLamQI_one_of_quasiIso b hb Set.univ).comp h1
  rw [one_mul, mul_one] at h2
  exact gLamQI_congr hf h2

/-- **The bound only depends on the map on cohomology**: if `f` and `f'` agree on cocycles up to
coboundaries (for instance if they are chain homotopic), the bound of `f'` holds for `f`.
PROVED. -/
theorem GLamQI.of_cohomologous {E F : GCx S} {f f' : GHom E F} {μ : S} {D : Set ℤ}
    (hff' : ∀ (j i : ℤ) (hij : i + 1 = j) (x : E.X j), E.d j (j + 1) rfl x = 0 →
      ∃ y : F.X i, f.f j j rfl x = f'.f j j rfl x + F.d i j hij y)
    (h : GLamQI f' μ D) : GLamQI f μ D where
  ker j hj i hij x hx y hy := by
    obtain ⟨y₀, hy₀⟩ := hff' j i hij x hx
    exact h.ker j hj i hij x hx (y - y₀) (by rw [map_sub, ← hy, hy₀, add_sub_cancel_right])
  coker j hj i hij y hy := by
    obtain ⟨x, hx, y', hxy⟩ := h.coker j hj i hij y hy
    obtain ⟨y₀, hy₀⟩ := hff' j i hij x hx
    refine ⟨x, hx, y' - y₀, ?_⟩
    rw [hxy, map_sub, hy₀]
    abel

/-- **Cancellation along a map invertible on cohomology**: if `g ∘ a` has bound `μ` and `a` has
bound `1` in every degree, then `g` has bound `μ`. PROVED. -/
theorem GLamQI.of_comp_right {E X F : GCx S} {g : GHom X F} {a : GHom E X} {μ : S} {D : Set ℤ}
    (h : GLamQI (gcomp g a) μ D) (ha : GLamQI a 1 Set.univ) : GLamQI g μ D where
  ker j hj i hij x hx y hy := by
    obtain ⟨w, hw, e, hwe⟩ := ha.coker j (Set.mem_univ j) i hij x hx
    rw [one_smul] at hwe
    have hg : (gcomp g a).f j j rfl w = F.d i j hij (y - g.f i i rfl e) := by
      change g.f j j rfl (a.f j j rfl w) = _
      rw [map_sub, ← g.comm i j i j rfl hij hij rfl e, ← hy, hwe, map_add, add_sub_cancel_right]
    obtain ⟨w', hw'⟩ := h.ker j hj i hij w hw _ hg
    refine ⟨a.f i i rfl w' + μ • e, ?_⟩
    rw [map_add, map_smul, ← a.comm i j i j rfl hij hij rfl w', hw', map_smul, ← smul_add, hwe]
  coker j hj i hij y hy := by
    obtain ⟨w, hw, y', hwy⟩ := h.coker j hj i hij y hy
    have haw : X.d j (j + 1) rfl (a.f j j rfl w) = 0 := by
      rw [← a.comm j (j + 1) j (j + 1) rfl rfl rfl rfl w, hw, map_zero]
    exact ⟨a.f j j rfl w, haw, y', hwy⟩

/-- **The bound for a factorization through any bounded middle map**: if `f = b ∘ g ∘ a`
componentwise with `a`, `b` quasi-isomorphisms and `g` of bound `μ`, then `f` has bound `μ`.
PROVED. -/
theorem gLamQI_of_factor_bounded {E F X Y : GCx S} (f : GHom E F) (a : GHom E X)
    (g : GHom X Y) (b : GHom Y F)
    (hf : ∀ (n : ℤ) (x : E.X n), f.f n n rfl x = b.f n n rfl (g.f n n rfl (a.f n n rfl x)))
    (ha : QuasiIso (GHom.toCC a)) (hb : QuasiIso (GHom.toCC b)) {μ : S}
    (hg : GLamQI g μ Set.univ) : GLamQI f μ Set.univ := by
  have h2 := (gLamQI_one_of_quasiIso b hb Set.univ).comp
    (hg.comp (gLamQI_one_of_quasiIso a ha Set.univ))
  rw [one_mul, mul_one] at h2
  exact gLamQI_congr hf h2

/-- **The bound transported across a commuting square**: if `σ' ∘ β = β' ∘ τ` componentwise with
`β`, `β'` quasi-isomorphisms and `τ` of bound `μ`, then `σ'` has bound `μ`. PROVED. -/
theorem gLamQI_of_square {A B A' B' : GCx S} (τ : GHom A B) (σ' : GHom A' B') (β : GHom A A')
    (β' : GHom B B')
    (hsq : ∀ (n : ℤ) (x : A.X n), σ'.f n n rfl (β.f n n rfl x) = β'.f n n rfl (τ.f n n rfl x))
    (hβ : QuasiIso (GHom.toCC β)) (hβ' : QuasiIso (GHom.toCC β')) {μ : S}
    (hτ : GLamQI τ μ Set.univ) : GLamQI σ' μ Set.univ := by
  have h1 := (gLamQI_one_of_quasiIso β' hβ' Set.univ).comp hτ
  rw [mul_one] at h1
  have h2 : GLamQI (gcomp σ' β) μ Set.univ := gLamQI_congr (fun n x => hsq n x) h1
  exact h2.of_comp_right (gLamQI_one_of_quasiIso β hβ Set.univ)

/-- **The bound for a factorization up to coboundaries**: if `f = b ∘ g ∘ a` on cocycles up to
coboundaries (for instance up to a chain homotopy, as for a correction term `κ`), with `a`, `b`
quasi-isomorphisms and `g` of bound `μ`, then `f` has bound `μ`. PROVED. -/
theorem gLamQI_of_factor_cohomologous {E F X Y : GCx S} (f : GHom E F) (a : GHom E X)
    (g : GHom X Y) (b : GHom Y F)
    (hf : ∀ (j i : ℤ) (hij : i + 1 = j) (x : E.X j), E.d j (j + 1) rfl x = 0 →
      ∃ y : F.X i, f.f j j rfl x = b.f j j rfl (g.f j j rfl (a.f j j rfl x)) + F.d i j hij y)
    (ha : QuasiIso (GHom.toCC a)) (hb : QuasiIso (GHom.toCC b)) {μ : S}
    (hg : GLamQI g μ Set.univ) : GLamQI f μ Set.univ :=
  GLamQI.of_cohomologous (f' := gcomp b (gcomp g a)) (fun j i hij x hx => hf j i hij x hx)
    (gLamQI_of_factor_bounded (gcomp b (gcomp g a)) a g b (fun _ _ => rfl) ha hb hg)

end ZInQ.Contrib.OneProof.Ms3StageInverse
