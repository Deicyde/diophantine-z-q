import ZInQKernel.Contrib.OneProof.Ms3StageInverse.AssemblyCore

/-!
# A map of Selmer data invertible on cohomology

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342): the identification of the full model of
the switch with the stage data changes the local conditions by maps invertible on cohomology and
is an isomorphism on the global and local cochains; the induced map of Selmer complexes is then
invertible on cohomology (the five lemma for `0 → L[−1] → Sel → G ⊕ U → 0`, by a direct chase).

* `selCx_d_apply` (PROVED): the differential of a Selmer complex, componentwise.
* `GCx.d_zero_congr` (PROVED): a cocycle condition does not depend on the target index proof.
* **`gLamQI_selMap_one`** (PROVED): for a map `Φ` of Selmer complexes acting by `φG`, `φU`, `φL`
  on the three components, with `φG`, `φL` bijective in every degree, commuting with `res` and
  `ι`, and `φU` of bound `1`, `Φ` has bound `1` in every degree.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {S : Type} [CommRing S]

/-- The differential of a Selmer complex, componentwise. PROVED. -/
theorem selCx_d_apply (D : SelData S) (i j : ℤ) (h : i + 1 = j) (c : (selCx D).X i) :
    (selCx D).d i j h c = ((D.G.d i j h) c.1, (D.U.d i j h) c.2.1,
      (D.res.f i (j - 1) (by omega)) c.1 - (D.ι.f i (j - 1) (by omega)) c.2.1 -
        (D.L.d (i - 1) (j - 1) (by omega)) c.2.2) :=
  rfl

/-- A cocycle condition does not depend on how the target index is written. PROVED. -/
theorem GCx.d_zero_congr (C : GCx S) {a b b' : ℤ} (h : a + 1 = b) (h' : a + 1 = b') (x : C.X a)
    (hx : C.d a b h x = 0) : C.d a b' h' x = 0 := by
  subst h
  subst h'
  exact hx

variable {D₁ D₂ : SelData S}

/-- **A map of Selmer data with bijective global and local components and a local-condition
component of bound `1` has bound `1`** on the Selmer complexes, in every degree. PROVED. -/
theorem gLamQI_selMap_one (Φ : GHom (selCx D₁) (selCx D₂)) (φG : GHom D₁.G D₂.G)
    (φU : GHom D₁.U D₂.U) (φL : GHom D₁.L D₂.L)
    (hΦ : ∀ (n : ℤ) (c : (selCx D₁).X n), Φ.f n n rfl c =
      ((φG.f n n rfl c.1, φU.f n n rfl c.2.1, φL.f (n - 1) (n - 1) rfl c.2.2) :
        (selCx D₂).X n))
    (hres : ∀ (i j : ℤ) (h : i = j) (a : D₁.G.X i),
      φL.f j j rfl (D₁.res.f i j h a) = D₂.res.f i j h (φG.f i i rfl a))
    (hι : ∀ (i j : ℤ) (h : i = j) (u : D₁.U.X i),
      φL.f j j rfl (D₁.ι.f i j h u) = D₂.ι.f i j h (φU.f i i rfl u))
    (hG : ∀ n, Function.Bijective (φG.f n n rfl)) (hL : ∀ n, Function.Bijective (φL.f n n rfl))
    (hU : GLamQI φU 1 Set.univ) : GLamQI Φ 1 Set.univ where
  ker j _ i hij x hx y hy := by
    obtain rfl : i = j - 1 := by omega
    obtain ⟨g, u, l⟩ := x
    obtain ⟨g', u', l'⟩ := y
    have hx' := (selCx_d_apply D₁ j (j + 1) rfl (g, u, l)).symm.trans hx
    have hu : D₁.U.d j (j + 1) rfl u = 0 := congrArg (fun c => c.2.1) hx'
    have hy' := (hΦ j (g, u, l)).symm.trans (hy.trans (selCx_d_apply D₂ (j - 1) j hij (g', u', l')))
    have hg' : φG.f j j rfl g = D₂.G.d (j - 1) j hij g' := congrArg Prod.fst hy'
    have hu' : φU.f j j rfl u = D₂.U.d (j - 1) j hij u' := congrArg (fun c => c.2.1) hy'
    have hl' : φL.f (j - 1) (j - 1) rfl l = D₂.res.f (j - 1) (j - 1) (by omega) g' -
        D₂.ι.f (j - 1) (j - 1) (by omega) u' - D₂.L.d (j - 1 - 1) (j - 1) (by omega) l' :=
      congrArg (fun c => c.2.2) hy'
    obtain ⟨a, ha⟩ := (hG (j - 1)).2 g'
    have hda : D₁.G.d (j - 1) j hij a = g := by
      apply (hG j).1
      rw [φG.comm (j - 1) j (j - 1) j rfl hij hij rfl a, ha, hg']
    obtain ⟨b0, hb0⟩ := hU.ker j (Set.mem_univ j) (j - 1) hij u hu u' hu'
    rw [one_smul] at hb0
    have hv : D₂.U.d (j - 1) (j - 1 + 1) rfl (φU.f (j - 1) (j - 1) rfl b0 - u') = 0 := by
      apply GCx.d_zero_congr D₂.U hij
      rw [map_sub, ← φU.comm (j - 1) j (j - 1) j rfl hij hij rfl b0, hb0, hu', sub_self]
    obtain ⟨w, hw, y'', hwy⟩ :=
      hU.coker (j - 1) (Set.mem_univ _) (j - 1 - 1) (by omega) _ hv
    rw [one_smul] at hwy
    have hw' : D₁.U.d (j - 1) j hij w = 0 := GCx.d_zero_congr D₁.U rfl hij w hw
    have hdb : D₁.U.d (j - 1) j hij (b0 - w) = u := by rw [map_sub, hb0, hw', sub_zero]
    have hφl₁ : φL.f (j - 1) (j - 1) rfl (l - D₁.res.f (j - 1) (j - 1) rfl a +
        D₁.ι.f (j - 1) (j - 1) rfl (b0 - w)) =
        D₂.L.d (j - 1 - 1) (j - 1) (by omega)
          (D₂.ι.f (j - 1 - 1) (j - 1 - 1) rfl y'' - l') := by
      rw [map_add, map_sub, hl', hres (j - 1) (j - 1) rfl a, ha, hι (j - 1) (j - 1) rfl (b0 - w),
        map_sub]
      simp only [map_sub]
      rw [← D₂.ι.comm (j - 1 - 1) (j - 1) (j - 1 - 1) (j - 1) rfl (by omega) (by omega) rfl y'']
      have e : D₂.U.d (j - 1 - 1) (j - 1) (by omega) y'' =
          φU.f (j - 1) (j - 1) rfl b0 - u' - φU.f (j - 1) (j - 1) rfl w := by
        rw [hwy]
        abel
      rw [e]
      simp only [map_sub]
      abel
    obtain ⟨c₀, hc₀⟩ := (hL (j - 1 - 1)).2 (D₂.ι.f (j - 1 - 1) (j - 1 - 1) rfl y'' - l')
    have hdc₀ : D₁.L.d (j - 1 - 1) (j - 1) (by omega) c₀ =
        l - D₁.res.f (j - 1) (j - 1) rfl a + D₁.ι.f (j - 1) (j - 1) rfl (b0 - w) := by
      apply (hL (j - 1)).1
      rw [φL.comm (j - 1 - 1) (j - 1) (j - 1 - 1) (j - 1) rfl (by omega) (by omega) rfl c₀, hc₀,
        hφl₁]
    refine ⟨((a, b0 - w, -c₀) : (selCx D₁).X (j - 1)), ?_⟩
    refine Eq.trans ?_ (one_smul S ((g, u, l) : (selCx D₁).X j)).symm
    refine (selCx_d_apply D₁ (j - 1) j hij _).trans ?_
    refine Prod.ext hda (Prod.ext hdb ?_)
    change D₁.res.f (j - 1) (j - 1) _ a - D₁.ι.f (j - 1) (j - 1) _ (b0 - w) -
      D₁.L.d (j - 1 - 1) (j - 1) _ (-c₀) = l
    rw [map_neg, sub_neg_eq_add, hdc₀]
    abel
  coker j _ i hij y hy := by
    obtain rfl : i = j - 1 := by omega
    obtain ⟨g₂, u₂, l₂⟩ := y
    have hy' := (selCx_d_apply D₂ j (j + 1) rfl (g₂, u₂, l₂)).symm.trans hy
    have hg₂ : D₂.G.d j (j + 1) rfl g₂ = 0 := congrArg Prod.fst hy'
    have hu₂ : D₂.U.d j (j + 1) rfl u₂ = 0 := congrArg (fun c => c.2.1) hy'
    have hl₂ : D₂.res.f j (j + 1 - 1) (by omega) g₂ - D₂.ι.f j (j + 1 - 1) (by omega) u₂ -
        D₂.L.d (j - 1) (j + 1 - 1) (by omega) l₂ = 0 := congrArg (fun c => c.2.2) hy'
    obtain ⟨g, hg⟩ := (hG j).2 g₂
    have hdg : D₁.G.d j (j + 1) rfl g = 0 := by
      apply (hG (j + 1)).1
      rw [φG.comm j (j + 1) j (j + 1) rfl rfl rfl rfl g, hg, hg₂, map_zero]
    obtain ⟨u, hu, y', huy⟩ := hU.coker j (Set.mem_univ j) (j - 1) hij u₂ hu₂
    rw [one_smul] at huy
    obtain ⟨l, hl⟩ := (hL (j - 1)).2 (l₂ + D₂.ι.f (j - 1) (j - 1) rfl y')
    have hcoc : D₁.res.f j (j + 1 - 1) (by omega) g - D₁.ι.f j (j + 1 - 1) (by omega) u -
        D₁.L.d (j - 1) (j + 1 - 1) (by omega) l = 0 := by
      apply (hL (j + 1 - 1)).1
      rw [map_sub, map_sub, hres j (j + 1 - 1) (by omega) g, hι j (j + 1 - 1) (by omega) u,
        φL.comm (j - 1) (j + 1 - 1) (j - 1) (j + 1 - 1) rfl (by omega) (by omega) rfl l, hl, hg,
        map_zero, map_add]
      have e : φU.f j j rfl u = u₂ - D₂.U.d (j - 1) j hij y' := by rw [huy]; abel
      rw [e, map_sub,
        D₂.ι.comm (j - 1) j (j - 1) (j + 1 - 1) rfl hij (by omega) (by omega) y']
      rw [← sub_eq_zero.mpr rfl] at hl₂
      linear_combination (norm := abel) hl₂
    refine ⟨((g, u, l) : (selCx D₁).X j), ?_, ((0, y', 0) : (selCx D₂).X (j - 1)), ?_⟩
    · exact (selCx_d_apply D₁ j (j + 1) rfl _).trans (Prod.ext hdg (Prod.ext hu hcoc))
    · refine (one_smul S ((g₂, u₂, l₂) : (selCx D₂).X j)).trans ?_
      refine Eq.trans ?_ (congrArg₂ (· + ·) (hΦ j _).symm (selCx_d_apply D₂ (j - 1) j hij _).symm)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change g₂ = φG.f j j rfl g + D₂.G.d (j - 1) j hij 0
        rw [map_zero, add_zero, hg]
      · change u₂ = φU.f j j rfl u + D₂.U.d (j - 1) j hij y'
        exact huy
      · change l₂ = φL.f (j - 1) (j - 1) rfl l + (D₂.res.f (j - 1) (j - 1) _ 0 -
          D₂.ι.f (j - 1) (j - 1) _ y' - D₂.L.d (j - 1 - 1) (j - 1) _ 0)
        rw [hl, map_zero, map_zero, zero_sub, sub_zero]
        abel

end ZInQ.Contrib.OneProof.Ms3StageInverse
