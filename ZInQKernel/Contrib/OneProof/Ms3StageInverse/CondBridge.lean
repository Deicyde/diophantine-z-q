import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin

/-!
# Reading the terms of a cocycle condition on its cochain-complex side

The cocycle-condition complex of a submodule `Z` of continuous `1`-cocycles has degree-zero
term the full degree-zero cochains and degree-one term `Z ⊔ B¹`. These identity readings, stated
on the cochain-complex side (`toCC`) once and for all, with the differential `d⁰`.

* `condZeroCC`, `ofCondZeroCC`, `condOneCC`, `ofCondOneCC` (definitions);
* `condOneCC_d₀` (PROVED): `d⁰` is the cochain differential;
* `condOneCC_injective`, `condOneCC_ofCondOneCC`, `condOneCC_add`, `condOneCC_smul`,
  `condOneCC_sub`, `condOneCC_zero` (PROVED).

Kinds: definitions and PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]
  (Z : Submodule k (contCochain k G M 1)) (hZ : ∀ z ∈ Z, contD k G M 1 z = 0)

/-- A continuous `0`-cochain as an element of degree zero, cochain-complex side. Definition. -/
def ofCondZeroCC (c : contCochain k G M 0) : (cocycleCondition Z hZ).toCC.X 0 :=
  ofCondZero Z hZ c

/-- An element of degree one, cochain-complex side, read in `Z ⊔ B¹`. Definition. -/
def condOneCC (y : (cocycleCondition Z hZ).toCC.X 1) : ↥(Z ⊔ contB1 k G M) :=
  condOne Z hZ y

/-- An element of `Z ⊔ B¹` as an element of degree one, cochain-complex side. Definition. -/
def ofCondOneCC (x : ↥(Z ⊔ contB1 k G M)) : (cocycleCondition Z hZ).toCC.X 1 :=
  ofCondOne Z hZ x

/-- Reading back. PROVED. -/
theorem condOneCC_ofCondOneCC (x : ↥(Z ⊔ contB1 k G M)) :
    condOneCC Z hZ (ofCondOneCC Z hZ x) = x :=
  rfl

/-- **The differential out of degree zero is the cochain differential.** PROVED. -/
theorem condOneCC_d₀ (c : contCochain k G M 0) :
    (condOneCC Z hZ (((cocycleCondition Z hZ).toCC.d 0 1).hom (ofCondZeroCC Z hZ c)) :
      contCochain k G M 1) = contD k G M 0 c :=
  cocycleCondition_toCC_d₀ Z hZ (ofCondZeroCC Z hZ c)

/-- The reading in degree one is injective. PROVED. -/
theorem condOneCC_injective : Function.Injective (condOneCC Z hZ) :=
  fun _ _ h => h

/-- The reading in degree one is additive. PROVED. -/
theorem condOneCC_add (a b : (cocycleCondition Z hZ).toCC.X 1) :
    condOneCC Z hZ (a + b) = condOneCC Z hZ a + condOneCC Z hZ b :=
  rfl

/-- The reading in degree one subtracts. PROVED. -/
theorem condOneCC_sub (a b : (cocycleCondition Z hZ).toCC.X 1) :
    condOneCC Z hZ (a - b) = condOneCC Z hZ a - condOneCC Z hZ b :=
  rfl

/-- The reading in degree one is `k`-linear. PROVED. -/
theorem condOneCC_smul (r : k) (a : (cocycleCondition Z hZ).toCC.X 1) :
    condOneCC Z hZ (r • a) = r • condOneCC Z hZ a :=
  rfl

/-- The reading in degree one sends zero to zero. PROVED. -/
theorem condOneCC_zero : condOneCC Z hZ 0 = 0 :=
  rfl

/-- **Degree-one surjectivity from generators.** Let `e : X → U` be a map of two-term data into
the cocycle condition (cochain-complex side) with `e⁰` surjective and commuting with the
differentials. If `Z` is spanned by `Gen` and every generator is the reading of some `e¹ z` up
to a coboundary, then `e¹` is surjective. PROVED. -/
theorem surjective_of_generators {X0 X1 : Type} [AddCommGroup X0] [Module k X0] [AddCommGroup X1]
    [Module k X1] (dS : X0 →ₗ[k] X1) (e0 : X0 →ₗ[k] (cocycleCondition Z hZ).toCC.X 0)
    (e1 : X1 →ₗ[k] (cocycleCondition Z hZ).toCC.X 1)
    (hsq : ∀ z, e1 (dS z) = ((cocycleCondition Z hZ).toCC.d 0 1).hom (e0 z))
    (he0 : Function.Surjective e0) (Gen : Set (contCochain k G M 1))
    (hZgen : Z = Submodule.span k Gen)
    (hgen : ∀ g ∈ Gen, ∃ z, (condOneCC Z hZ (e1 z) : contCochain k G M 1) - g ∈ contB1 k G M) :
    Function.Surjective e1 := by
  have hB : ∀ c : contCochain k G M 0,
      ∃ z, (condOneCC Z hZ (e1 z) : contCochain k G M 1) = contD k G M 0 c := by
    intro c
    obtain ⟨z0, hz0⟩ := he0 (ofCondZeroCC Z hZ c)
    refine ⟨dS z0, ?_⟩
    rw [hsq, hz0]
    exact condOneCC_d₀ Z hZ c
  have hG : ∀ a ∈ Submodule.span k Gen,
      ∃ z, (condOneCC Z hZ (e1 z) : contCochain k G M 1) = a := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨z, hz⟩ := hgen g hg
      obtain ⟨c, hc⟩ := (mem_contB1_iff _).1 hz
      obtain ⟨z', hz'⟩ := hB c
      refine ⟨z - z', ?_⟩
      rw [map_sub, condOneCC_sub, Submodule.coe_sub, hz', hc, sub_sub_cancel]
    | zero => exact ⟨0, by rw [map_zero, condOneCC_zero]; rfl⟩
    | add g h _ _ hg hh =>
      obtain ⟨zg, hzg⟩ := hg
      obtain ⟨zh, hzh⟩ := hh
      refine ⟨zg + zh, ?_⟩
      rw [map_add, condOneCC_add, Submodule.coe_add, hzg, hzh]
    | smul r g _ hg =>
      obtain ⟨zg, hzg⟩ := hg
      refine ⟨r • zg, ?_⟩
      rw [map_smul, condOneCC_smul, Submodule.coe_smul, hzg]
  have hR : ∀ x ∈ Z ⊔ contB1 k G M,
      ∃ z, (condOneCC Z hZ (e1 z) : contCochain k G M 1) = x := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨cb, rfl⟩ := (mem_contB1_iff b).1 hb
    obtain ⟨zb, hzb⟩ := hB cb
    obtain ⟨za, hza⟩ := hG a (hZgen ▸ ha)
    refine ⟨za + zb, ?_⟩
    rw [map_add, condOneCC_add, Submodule.coe_add, hza, hzb]
  intro y
  obtain ⟨z, hz⟩ := hR _ (condOneCC Z hZ y).2
  exact ⟨z, condOneCC_injective Z hZ (Subtype.ext hz)⟩

end ZInQ.Contrib.OneProof.Ms3StageInverse
