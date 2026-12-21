import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SelFive

/-!
# si · `sm_ι_factor`: a map of Selmer data with a bounded local-condition component

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342): the identification of the full model of
the switch with the stage data is an isomorphism on the global and local cochains and changes the
local conditions by maps whose kernels and cokernels on cohomology are killed by `μ` (at the places
of the chain, `μ = μ_j`, lane D4). The induced map of Selmer complexes then has bound `μ²`
(the five-lemma chase of `gLamQI_selMap_one`, with the scalars kept).

* **`gLamQI_selMap`** (PROVED).

Kinds: PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms3StageInverse (selCx_d_apply GCx.d_zero_congr)

variable {S : Type} [CommRing S] {D₁ D₂ : SelData S}

/-- **A map of Selmer data with bijective global and local components and a local-condition
component of bound `μ` has bound `μ²`** on the Selmer complexes, in every degree. PROVED. -/
theorem gLamQI_selMap (Φ : GHom (selCx D₁) (selCx D₂)) (φG : GHom D₁.G D₂.G)
    (φU : GHom D₁.U D₂.U) (φL : GHom D₁.L D₂.L) {μ : S}
    (hΦ : ∀ (n : ℤ) (c : (selCx D₁).X n), Φ.f n n rfl c =
      ((φG.f n n rfl c.1, φU.f n n rfl c.2.1, φL.f (n - 1) (n - 1) rfl c.2.2) :
        (selCx D₂).X n))
    (hres : ∀ (i j : ℤ) (h : i = j) (a : D₁.G.X i),
      φL.f j j rfl (D₁.res.f i j h a) = D₂.res.f i j h (φG.f i i rfl a))
    (hι : ∀ (i j : ℤ) (h : i = j) (u : D₁.U.X i),
      φL.f j j rfl (D₁.ι.f i j h u) = D₂.ι.f i j h (φU.f i i rfl u))
    (hG : ∀ n, Function.Bijective (φG.f n n rfl)) (hL : ∀ n, Function.Bijective (φL.f n n rfl))
    (hU : GLamQI φU μ Set.univ) : GLamQI Φ (μ * μ) Set.univ where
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
    have hv : D₂.U.d (j - 1) (j - 1 + 1) rfl (φU.f (j - 1) (j - 1) rfl b0 - μ • u') = 0 := by
      apply GCx.d_zero_congr D₂.U hij
      rw [map_sub, ← φU.comm (j - 1) j (j - 1) j rfl hij hij rfl b0, hb0, map_smul, hu', map_smul,
        sub_self]
    obtain ⟨w, hw, y'', hwy⟩ :=
      hU.coker (j - 1) (Set.mem_univ _) (j - 1 - 1) (by omega) _ hv
    have hw' : D₁.U.d (j - 1) j hij w = 0 := GCx.d_zero_congr D₁.U rfl hij w hw
    have hdb : D₁.U.d (j - 1) j hij (μ • b0 - w) = (μ * μ) • u := by
      rw [map_sub, map_smul, hb0, hw', sub_zero, smul_smul]
    have e : D₂.U.d (j - 1 - 1) (j - 1) (by omega) y'' =
        μ • (φU.f (j - 1) (j - 1) rfl b0 - μ • u') - φU.f (j - 1) (j - 1) rfl w := by
      rw [hwy]
      abel
    have hι'y : D₂.ι.f (j - 1) (j - 1) rfl (D₂.U.d (j - 1 - 1) (j - 1) (by omega) y'') =
        D₂.L.d (j - 1 - 1) (j - 1) (by omega) (D₂.ι.f (j - 1 - 1) (j - 1 - 1) rfl y'') :=
      D₂.ι.comm (j - 1 - 1) (j - 1) (j - 1 - 1) (j - 1) rfl (by omega) (by omega) rfl y''
    have key : φL.f (j - 1) (j - 1) rfl ((μ * μ) • l -
        D₁.res.f (j - 1) (j - 1) rfl ((μ * μ) • a) + D₁.ι.f (j - 1) (j - 1) rfl (μ • b0 - w)) =
        D₂.L.d (j - 1 - 1) (j - 1) (by omega)
          (D₂.ι.f (j - 1 - 1) (j - 1 - 1) rfl y'' - (μ * μ) • l') := by
      have hR : D₂.L.d (j - 1 - 1) (j - 1) (by omega)
          (D₂.ι.f (j - 1 - 1) (j - 1 - 1) rfl y'' - (μ * μ) • l') =
          D₂.ι.f (j - 1) (j - 1) rfl (μ • (φU.f (j - 1) (j - 1) rfl b0 - μ • u') -
            φU.f (j - 1) (j - 1) rfl w) - (μ * μ) • D₂.L.d (j - 1 - 1) (j - 1) (by omega) l' := by
        rw [map_sub, map_smul, ← hι'y, e]
      rw [hR, map_add, map_sub, map_smul, hl', hres (j - 1) (j - 1) rfl, map_smul, ha,
        hι (j - 1) (j - 1) rfl]
      simp only [map_sub, map_smul, smul_sub, smul_smul]
      abel
    obtain ⟨c₀, hc₀⟩ := (hL (j - 1 - 1)).2
      (D₂.ι.f (j - 1 - 1) (j - 1 - 1) rfl y'' - (μ * μ) • l')
    have hdc₀ : D₁.L.d (j - 1 - 1) (j - 1) (by omega) c₀ = (μ * μ) • l -
        D₁.res.f (j - 1) (j - 1) rfl ((μ * μ) • a) + D₁.ι.f (j - 1) (j - 1) rfl (μ • b0 - w) := by
      apply (hL (j - 1)).1
      rw [φL.comm (j - 1 - 1) (j - 1) (j - 1 - 1) (j - 1) rfl (by omega) (by omega) rfl c₀, hc₀,
        key]
    refine ⟨(((μ * μ) • a, μ • b0 - w, -c₀) : (selCx D₁).X (j - 1)), ?_⟩
    refine (selCx_d_apply D₁ (j - 1) j hij _).trans ?_
    refine Prod.ext ?_ (Prod.ext hdb ?_)
    · change D₁.G.d (j - 1) j hij ((μ * μ) • a) = (μ * μ) • g
      rw [map_smul, hda]
    · change D₁.res.f (j - 1) (j - 1) _ ((μ * μ) • a) - D₁.ι.f (j - 1) (j - 1) _ (μ • b0 - w) -
        D₁.L.d (j - 1 - 1) (j - 1) _ (-c₀) = (μ * μ) • l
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
    obtain ⟨l, hl⟩ := (hL (j - 1)).2 (μ • l₂ + D₂.ι.f (j - 1) (j - 1) rfl y')
    have hcoc : D₁.res.f j (j + 1 - 1) (by omega) (μ • g) - D₁.ι.f j (j + 1 - 1) (by omega) u -
        D₁.L.d (j - 1) (j + 1 - 1) (by omega) l = 0 := by
      apply (hL (j + 1 - 1)).1
      have hι2 := D₂.ι.comm (j - 1) j (j - 1) (j + 1 - 1) rfl hij (by omega) (by omega) y'
      have e : φU.f j j rfl u = μ • u₂ - D₂.U.d (j - 1) j hij y' := by rw [huy]; abel
      have e2 : μ • (D₂.res.f j (j + 1 - 1) (by omega) g₂ - D₂.ι.f j (j + 1 - 1) (by omega) u₂ -
          D₂.L.d (j - 1) (j + 1 - 1) (by omega) l₂) = 0 := by rw [hl₂, smul_zero]
      rw [map_sub, map_sub, hres j (j + 1 - 1) (by omega), hι j (j + 1 - 1) (by omega),
        φL.comm (j - 1) (j + 1 - 1) (j - 1) (j + 1 - 1) rfl (by omega) (by omega) rfl l, hl,
        map_smul, hg, map_zero, e, map_sub, hι2, map_add, map_smul, map_smul, ← e2]
      simp only [smul_sub, map_smul]
      abel
    refine ⟨((μ • μ • g, μ • u, μ • l) : (selCx D₁).X j), ?_,
      ((0, μ • y', 0) : (selCx D₂).X (j - 1)), ?_⟩
    · refine (selCx_d_apply D₁ j (j + 1) rfl _).trans (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change D₁.G.d j (j + 1) rfl (μ • μ • g) = 0
        rw [map_smul, map_smul, hdg, smul_zero, smul_zero]
      · change D₁.U.d j (j + 1) rfl (μ • u) = 0
        rw [map_smul, hu, smul_zero]
      · change D₁.res.f j (j + 1 - 1) _ (μ • μ • g) - D₁.ι.f j (j + 1 - 1) _ (μ • u) -
          D₁.L.d (j - 1) (j + 1 - 1) _ (μ • l) = 0
        rw [map_smul (D₁.res.f j (j + 1 - 1) _) μ (μ • g), map_smul (D₁.ι.f j (j + 1 - 1) _) μ u,
          map_smul (D₁.L.d (j - 1) (j + 1 - 1) _) μ l, ← smul_sub, ← smul_sub, hcoc, smul_zero]
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (hΦ j _).symm (selCx_d_apply D₂ (j - 1) j hij _).symm)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (μ * μ) • g₂ = φG.f j j rfl (μ • μ • g) + D₂.G.d (j - 1) j hij 0
        rw [map_zero, add_zero, map_smul, map_smul, hg, smul_smul]
      · change (μ * μ) • u₂ = φU.f j j rfl (μ • u) + D₂.U.d (j - 1) j hij (μ • y')
        rw [map_smul, map_smul, ← smul_add, ← huy, smul_smul]
      · change (μ * μ) • l₂ = φL.f (j - 1) (j - 1) rfl (μ • l) + (D₂.res.f (j - 1) (j - 1) _ 0 -
          D₂.ι.f (j - 1) (j - 1) _ (μ • y') - D₂.L.d (j - 1 - 1) (j - 1) _ 0)
        rw [map_smul, hl, map_zero, map_zero, zero_sub, sub_zero, map_smul, smul_add, smul_smul]
        abel

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
