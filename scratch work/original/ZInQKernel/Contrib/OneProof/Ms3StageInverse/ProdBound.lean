import ZInQKernel.Contrib.OneProof.Ms3StageInverse.AssemblyCore

/-!
# Bounds for products of maps of complexes

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342): the local-condition component of the
identification of the full model with the stage data is a product over the places of maps
invertible on cohomology; the product is then invertible on cohomology.

* `gLamQI_piMap` (PROVED): a product (over any index type) of maps of bound `μ` has bound `μ`.
* `gLamQI_prodMapG` (PROVED): the same for a product of two maps.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex (piCx piMap prodCx prodMapG)

variable {k : Type} [CommRing k]

/-- **A product of maps of bound `μ` has bound `μ`.** PROVED. -/
theorem gLamQI_piMap {ι : Type} {A B : ι → GCx k} (f : ∀ v, GHom (A v) (B v)) {μ : k}
    (hf : ∀ v, GLamQI (f v) μ Set.univ) : GLamQI (piMap f) μ Set.univ where
  ker j _ i hij x hx y hy := by
    have hxv : ∀ v, (A v).d j (j + 1) rfl (x v) = 0 := fun v => congrFun hx v
    have hyv : ∀ v, (f v).f j j rfl (x v) = (B v).d i j hij (y v) := fun v => congrFun hy v
    choose x' hx' using fun v => (hf v).ker j (Set.mem_univ j) i hij (x v) (hxv v) (y v) (hyv v)
    exact ⟨(x' : ∀ v, (A v).X i), funext fun v => hx' v⟩
  coker j _ i hij y hy := by
    have hyv : ∀ v, (B v).d j (j + 1) rfl (y v) = 0 := fun v => congrFun hy v
    choose x hx y' hxy using fun v => (hf v).coker j (Set.mem_univ j) i hij (y v) (hyv v)
    exact ⟨(x : ∀ v, (A v).X j), funext fun v => hx v, (y' : ∀ v, (B v).X i),
      funext fun v => hxy v⟩

/-- **A product of two maps of bound `μ` has bound `μ`.** PROVED. -/
theorem gLamQI_prodMapG {A A' B B' : GCx k} (f : GHom A A') (g : GHom B B') {μ : k}
    (hf : GLamQI f μ Set.univ) (hg : GLamQI g μ Set.univ) :
    GLamQI (prodMapG f g) μ Set.univ where
  ker j _ i hij x hx y hy := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, e⟩ := y
    obtain ⟨a', ha'⟩ := hf.ker j (Set.mem_univ j) i hij a (congrArg Prod.fst hx) c
      (congrArg Prod.fst hy)
    obtain ⟨b', hb'⟩ := hg.ker j (Set.mem_univ j) i hij b (congrArg Prod.snd hx) e
      (congrArg Prod.snd hy)
    exact ⟨((a', b') : (prodCx A B).X i), Prod.ext ha' hb'⟩
  coker j _ i hij y hy := by
    obtain ⟨c, e⟩ := y
    obtain ⟨a, ha, c', hc⟩ := hf.coker j (Set.mem_univ j) i hij c (congrArg Prod.fst hy)
    obtain ⟨b, hb, e', he⟩ := hg.coker j (Set.mem_univ j) i hij e (congrArg Prod.snd hy)
    exact ⟨((a, b) : (prodCx A B).X j), Prod.ext ha hb, ((c', e') : (prodCx A' B').X i),
      Prod.ext hc he⟩

end ZInQ.Contrib.OneProof.Ms3StageInverse
