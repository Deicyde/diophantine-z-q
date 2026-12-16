import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.KumCond

/-!
# clrIn-univ, Kummer places (K2, K3): change of twist parameter in the Kummer condition

Manuscript `diophantine_zq.tex`, tex 3413–3438 (the Kummer condition of the local twist
`B = E^{(h)}` over `F = K_v`, with coefficients extended along `ι = 1 ⊗ j⁻¹ ∘ φ_q`). For two twist
parameters `h₁, h₂` with square roots `q₁, q₂ ∈ F̄` FIXED by `G_F` (both twists are trivial over
`F`; at `v ∣ 2N`: `h₁ = 1` and `h₂ = h_x`, a local square, tex 3431–3433):

* (K2) `twτ := φ_{q₂}⁻¹ ∘ φ_{q₁} : B₁(F̄) ≃+ B₂(F̄)` is `G_F`-equivariant (`twτ_smul`), descends to
  `twD : B₁(F) → B₂(F)` (`basePt_twD`, `twD_surjective`; Galois descent `exists_basePt_of_fixed`), and
  the Kummer functions match up to the coboundary of an `m`-torsion point
  (`coe_kummerFun_twD`);
* (K3) for coefficient maps with `T ∘ ι₁ = ι₂ ∘ twτ` on `m`-torsion, the cochain map of `T` carries
  `kummerZ' ι₁ ⊔ B¹` onto `kummerZ' ι₂ ⊔ B¹` (`kumMaps`, `kumSurj`) — the inputs of `condMap`.

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ

open CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.UnramifiedComplex

/-! ### (K2) The twist comparison over `F` -/

section Twist

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] (W : WeierstrassCurve F)
  (h2 : (2 : F) ≠ 0) {h₁ h₂ : F} {q₁ q₂ : AlgebraicClosure F} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
  (hqh₁ : q₁ ^ 2 = algebraMap F (AlgebraicClosure F) h₁)
  (hqh₂ : q₂ ^ 2 = algebraMap F (AlgebraicClosure F) h₂)

omit [CharZero F] [DecidableEq F] in
/-- For a `G_F`-fixed square root, `twistPt` is `G_F`-equivariant. Kind: PROVED. -/
theorem twistPt_smul_fixed {h : F} {q : AlgebraicClosure F} (hq : q ≠ 0)
    (hqh : q ^ 2 = algebraMap F (AlgebraicClosure F) h)
    (hfix : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom q = q)
    (σ : Field.absoluteGaloisGroup F) (P : PtAlg F (twistK W h)) :
    twistPt W h h2 hq hqh (σ • P) = σ • twistPt W h h2 hq hqh P := by
  classical
  rw [twistPt_smul]
  simp only [twistSign, hfix σ, ↓reduceIte, Units.val_one, one_smul]

/-- **The twist comparison** `φ_{q₂}⁻¹ ∘ φ_{q₁} : B₁(F̄) ≃+ B₂(F̄)`. Kind: definition. -/
def twτ : PtAlg F (twistK W h₁) ≃+ PtAlg F (twistK W h₂) :=
  (twistPt W h₁ h2 hq₁ hqh₁).trans (twistPt W h₂ h2 hq₂ hqh₂).symm

variable (hf₁ : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom q₁ = q₁)
  (hf₂ : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom q₂ = q₂)

omit [CharZero F] [DecidableEq F] in
include hf₁ hf₂ in
/-- **The twist comparison is `G_F`-equivariant.** Kind: PROVED. -/
theorem twτ_smul (σ : Field.absoluteGaloisGroup F) (P : PtAlg F (twistK W h₁)) :
    twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (σ • P) = σ • twτ W h2 hq₁ hq₂ hqh₁ hqh₂ P := by
  apply (twistPt W h₂ h2 hq₂ hqh₂).injective
  rw [twistPt_smul_fixed W h2 hq₂ hqh₂ hf₂]
  simp only [twτ, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact twistPt_smul_fixed W h2 hq₁ hqh₁ hf₁ σ P

omit [CharZero F] in
include hf₁ hf₂ in
theorem twτ_basePt_fixed (P : (twistK W h₁).toAffine.Point) (σ : Field.absoluteGaloisGroup F) :
    σ • twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (basePt F _ P) = twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (basePt F _ P) := by
  rw [← twτ_smul W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂, smul_basePt]

/-- **The descended comparison** `B₁(F) → B₂(F)`. Kind: definition. -/
def twD (P : (twistK W h₁).toAffine.Point) : (twistK W h₂).toAffine.Point :=
  Classical.choose (exists_basePt_of_fixed (twτ_basePt_fixed W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P))

theorem basePt_twD (P : (twistK W h₁).toAffine.Point) :
    basePt F _ (twD W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P) =
      twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (basePt F _ P) :=
  Classical.choose_spec (exists_basePt_of_fixed (twτ_basePt_fixed W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P))

/-- **The descended comparison is surjective.** Kind: PROVED. -/
theorem twD_surjective : Function.Surjective (twD W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂) := by
  intro Q
  have hfix : ∀ σ : Field.absoluteGaloisGroup F,
      σ • (twτ W h2 hq₁ hq₂ hqh₁ hqh₂).symm (basePt F _ Q) =
        (twτ W h2 hq₁ hq₂ hqh₁ hqh₂).symm (basePt F _ Q) := fun σ => by
    apply (twτ W h2 hq₁ hq₂ hqh₁ hqh₂).injective
    rw [twτ_smul W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂, AddEquiv.apply_symm_apply, smul_basePt]
  obtain ⟨P, hP⟩ := exists_basePt_of_fixed hfix
  refine ⟨P, basePt_injective ?_⟩
  rw [basePt_twD, hP, AddEquiv.apply_symm_apply]

/-- The twist comparison on `m`-torsion. Kind: definition. -/
def twτT (m : ℕ) : TorsAlg F (twistK W h₁) m →+ TorsAlg F (twistK W h₂) m where
  toFun t := ⟨twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (t : PtAlg F (twistK W h₁)), by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 t.2,
      map_zero]⟩
  map_zero' := Subtype.ext (map_zero (twτ W h2 hq₁ hq₂ hqh₁ hqh₂))
  map_add' s t := Subtype.ext (map_add (twτ W h2 hq₁ hq₂ hqh₁ hqh₂) (s : PtAlg F (twistK W h₁))
    (t : PtAlg F (twistK W h₁)))

variable [(twistK W h₁).IsElliptic] [(twistK W h₂).IsElliptic] (m : ℕ) [NeZero m]

/-- The torsion defect of the descended division point. Kind: definition. -/
def twDefect (P : (twistK W h₁).toAffine.Point) : TorsAlg F (twistK W h₂) m :=
  ⟨divPt F _ m (twD W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P) -
      twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (divPt F _ m P), by
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, ← map_nsmul, nsmul_divPt, nsmul_divPt,
      basePt_twD, sub_self]⟩

/-- **The Kummer functions match up to a torsion coboundary**:
`κ_{twD P}(σ) = twτ(κ_P(σ)) + (σ T₀ − T₀)`. Kind: PROVED. -/
theorem kummerFun_twD (P : (twistK W h₁).toAffine.Point) (σ : Field.absoluteGaloisGroup F) :
    kummerFun F _ m (twD W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P) σ =
      twτT W h2 hq₁ hq₂ hqh₁ hqh₂ m (kummerFun F _ m P σ) +
        (σ • twDefect W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ m P -
          twDefect W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ m P) := by
  apply Subtype.ext
  change σ • divPt F _ m (twD W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P) -
      divPt F _ m (twD W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P) =
    twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (σ • divPt F _ m P - divPt F _ m P) +
      (σ • (divPt F _ m (twD W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P) -
        twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (divPt F _ m P)) -
        (divPt F _ m (twD W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂ P) -
          twτ W h2 hq₁ hq₂ hqh₁ hqh₂ (divPt F _ m P)))
  rw [map_sub, twτ_smul W h2 hq₁ hq₂ hqh₁ hqh₂ hf₁ hf₂, smul_sub]
  abel

end Twist

/-! ### (K3) The Kummer spans across a coefficient map -/

section Coef

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {B₁ B₂ : WeierstrassCurve F}
  [B₁.IsElliptic] [B₂.IsElliptic] {m : ℕ} [NeZero m] {k : Type} [CommRing k]
  {M₁ M₂ : Type} [AddCommGroup M₁] [Module k M₁] [DistribMulAction (Field.absoluteGaloisGroup F) M₁]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M₁]
  [AddCommGroup M₂] [Module k M₂] [DistribMulAction (Field.absoluteGaloisGroup F) M₂]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M₂]
  (ι₁ : TorsAlg F B₁ m →+ M₁) (ι₂ : TorsAlg F B₂ m →+ M₂)
  (hι₂ : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B₂ m), ι₂ (σ • t) = σ • ι₂ t)
  (T : M₁ →ₗ[k] M₂)
  (hT : ∀ (g : Field.absoluteGaloisGroup F) (x : M₁),
    T (ContinuousMonoidHom.id (Field.absoluteGaloisGroup F) g • x) = g • T x)
  (D : B₁.toAffine.Point → B₂.toAffine.Point) (tT : TorsAlg F B₁ m →+ TorsAlg F B₂ m)
  (δ : B₁.toAffine.Point → TorsAlg F B₂ m)
  (hκ : ∀ P σ, kummerFun F B₂ m (D P) σ = tT (kummerFun F B₁ m P σ) + (σ • δ P - δ P))
  (hTι : ∀ t, T (ι₁ t) = ι₂ (tT t))

include hι₂ hκ hTι in
/-- **Kummer naturality**: `T ∘ (ι₁ ∘ κ_P) = ι₂ ∘ κ_{D P} − d⁰(ι₂ δ_P)`. Kind: PROVED. -/
theorem cochΦ_kummerCocycleIn (a : k) (P : B₁.toAffine.Point) :
    ((cochΦ T hT).f 1).hom (kummerCocycleIn ι₁ a P) =
      kummerCocycleIn ι₂ a (D P) -
        contD k (Field.absoluteGaloisGroup F) M₂ 0 (constCochain (a • ι₂ (δ P))) := by
  apply Subtype.ext
  funext g
  have e1 := contCochainsMap_apply (ContinuousMonoidHom.id (Field.absoluteGaloisGroup F)) T
    continuous_of_discreteTopology hT 1 (kummerCocycleIn ι₁ a P) g
  have e2 := cfun_contD_constCochain (k := k) (G := Field.absoluteGaloisGroup F) (a • ι₂ (δ P)) g
  change _ = cfun (kummerCocycleIn ι₂ a (D P)) g -
    cfun (contD k (Field.absoluteGaloisGroup F) M₂ 0 (constCochain (a • ι₂ (δ P)))) g
  refine e1.trans ?_
  rw [e2, cfun_kummerCocycleIn]
  change T (a • ι₁ (kummerFun F B₁ m P (g 0))) = _
  rw [map_smul, hTι, hκ, map_add, map_sub, hι₂, smul_add, smul_sub, smul_comm (g 0) a]
  abel

omit [CharZero F] [DecidableEq F] [B₁.IsElliptic] [B₂.IsElliptic] [NeZero m] in
theorem cochΦ_contD (c : contCochain k (Field.absoluteGaloisGroup F) M₁ 0) :
    ((cochΦ T hT).f 1).hom (contD k (Field.absoluteGaloisGroup F) M₁ 0 c) =
      contD k (Field.absoluteGaloisGroup F) M₂ 0 (((cochΦ T hT).f 0).hom c) :=
  (congrArg (fun φ => φ.hom c) ((cochΦ T hT).comm 0 1)).symm

/-- The cochain map of `T`, typed on continuous cochains. Kind: definition. -/
def Φn (n : ℕ) : contCochain k (Field.absoluteGaloisGroup F) M₁ n →ₗ[k]
    contCochain k (Field.absoluteGaloisGroup F) M₂ n :=
  ((cochΦ T hT).f n).hom

include hι₂ hκ hTι in
theorem Φn_kummer (a : k) (P : B₁.toAffine.Point) :
    Φn T hT 1 (kummerCocycleIn ι₁ a P) = kummerCocycleIn ι₂ a (D P) -
      contD k (Field.absoluteGaloisGroup F) M₂ 0 (constCochain (a • ι₂ (δ P))) :=
  cochΦ_kummerCocycleIn ι₁ ι₂ hι₂ T hT D tT δ hκ hTι a P

omit [CharZero F] [DecidableEq F] [B₁.IsElliptic] [B₂.IsElliptic] [NeZero m] in
theorem Φn_contD (c : contCochain k (Field.absoluteGaloisGroup F) M₁ 0) :
    Φn T hT 1 (contD k (Field.absoluteGaloisGroup F) M₁ 0 c) =
      contD k (Field.absoluteGaloisGroup F) M₂ 0 (Φn T hT 0 c) :=
  cochΦ_contD T hT c

include hι₂ hκ hTι in
/-- **The cochain map carries `Z₁ ⊔ B¹` into `Z₂ ⊔ B¹`.** Kind: PROVED. -/
theorem kumMaps : ∀ z ∈ kummerZ' k ι₁ ⊔ contB1 k (Field.absoluteGaloisGroup F) M₁,
    Φn T hT 1 z ∈ kummerZ' k ι₂ ⊔ contB1 k (Field.absoluteGaloisGroup F) M₂ := by
  intro z hz
  have hle : kummerZ' k ι₁ ⊔ contB1 k (Field.absoluteGaloisGroup F) M₁ ≤
      (kummerZ' k ι₂ ⊔ contB1 k (Field.absoluteGaloisGroup F) M₂).comap (Φn T hT 1) := by
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨⟨a, P⟩, rfl⟩
      refine Submodule.mem_comap.2 ?_
      rw [Φn_kummer ι₁ ι₂ hι₂ T hT D tT δ hκ hTι]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨(a, D P), rfl⟩))
        (Submodule.mem_sup_right (LinearMap.mem_range.2 ⟨_, rfl⟩))
    · rintro _ ⟨c, rfl⟩
      refine Submodule.mem_comap.2 ?_
      rw [Φn_contD T hT c]
      exact Submodule.mem_sup_right (LinearMap.mem_range.2 ⟨_, rfl⟩)
  exact hle hz

include hι₂ hκ hTι in
/-- **The cochain map carries `Z₁ ⊔ B¹` onto `Z₂ ⊔ B¹`** (for `D` surjective and `T`
bijective). Kind: PROVED. -/
theorem kumSurj (hD : Function.Surjective D) (hTb : Function.Bijective T) :
    ∀ y ∈ kummerZ' k ι₂ ⊔ contB1 k (Field.absoluteGaloisGroup F) M₂,
      ∃ z ∈ kummerZ' k ι₁ ⊔ contB1 k (Field.absoluteGaloisGroup F) M₁, Φn T hT 1 z = y := by
  have hΦ0 : Function.Surjective (Φn T hT 0) := by
    exact (cochMapφ_bijective (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _)
      (fun _ => rfl) (fun _ => rfl) T hT hTb (Int.ofNat 0)).2
  intro y hy
  have hle : kummerZ' k ι₂ ⊔ contB1 k (Field.absoluteGaloisGroup F) M₂ ≤
      (kummerZ' k ι₁ ⊔ contB1 k (Field.absoluteGaloisGroup F) M₁).map (Φn T hT 1) := by
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨⟨a, Q⟩, rfl⟩
      obtain ⟨P, rfl⟩ := hD Q
      obtain ⟨c, hc⟩ := hΦ0 (constCochain (a • ι₂ (δ P)))
      refine ⟨kummerCocycleIn ι₁ a P + contD k (Field.absoluteGaloisGroup F) M₁ 0 c,
        add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨(a, P), rfl⟩))
          (Submodule.mem_sup_right (LinearMap.mem_range.2 ⟨c, rfl⟩)), ?_⟩
      rw [map_add, Φn_kummer ι₁ ι₂ hι₂ T hT D tT δ hκ hTι, Φn_contD T hT c, hc, sub_add_cancel]
    · rintro _ ⟨c, rfl⟩
      obtain ⟨c', rfl⟩ := hΦ0 c
      exact ⟨contD k (Field.absoluteGaloisGroup F) M₁ 0 c',
        Submodule.mem_sup_right (LinearMap.mem_range.2 ⟨c', rfl⟩), Φn_contD T hT c'⟩
  obtain ⟨z, hz, hzy⟩ := hle hy
  exact ⟨z, hz, hzy⟩

/-- **The Kummer pair map**: the cochain map of `T` restricts to a degreewise bijection of the
Kummer conditions, compatible with the inclusions. Kind: definition. -/
def kumPair
    (hι₁ : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B₁ m), ι₁ (σ • t) = σ • ι₁ t)
    (hD : Function.Surjective D) (hTb : Function.Bijective T) :
    PairMap (cochMapφ (ContinuousMonoidHom.id _) T hT)
      ⟨kummerConditionIn k ι₁ hι₁, kummerConditionInι k ι₁ hι₁⟩
      ⟨kummerConditionIn k ι₂ hι₂, kummerConditionInι k ι₂ hι₂⟩ :=
  ⟨condMap T hT _ (kummerZ'_cocycle k ι₁ hι₁) _ (kummerZ'_cocycle k ι₂ hι₂)
      (fun z hz => kumMaps ι₁ ι₂ hι₂ T hT D tT δ hκ hTι z hz),
    fun n => condMap_bijective T hT _ _ _ _ _
      (fun y hy => kumSurj ι₁ ι₂ hι₂ T hT D tT δ hκ hTι hD hTb y hy) hTb n,
    fun n u => condMap_comm T hT _ _ _ _ _ n u⟩

end Coef

/-- A pair map over a composite `ψL ∘ t` is a pair map over `ψL` for the pushed pair.
Kind: definition. -/
def PairMap.ofComp {k : Type} [CommRing k] {L₀ Ls Lt : GCx k} (t : GHom L₀ Ls)
    (ψL : GHom Ls Lt) (Φ : GHom L₀ Lt)
    (hΦ : ∀ n x, ψL.f n n rfl (t.f n n rfl x) = Φ.f n n rfl x) {U : GCx k} (i : GHom U L₀)
    {b : Σ V : GCx k, GHom V Lt} (m : PairMap Φ ⟨U, i⟩ b) :
    PairMap ψL ⟨U, ZInQ.Manuscript.RC.MsFamilySelmer.ghomComp t i⟩ b :=
  ⟨m.1, m.2.1, fun n u => (hΦ n (i.f n n rfl u)).trans (m.2.2 n u)⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
