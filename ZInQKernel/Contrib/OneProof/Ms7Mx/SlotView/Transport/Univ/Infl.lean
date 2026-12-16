import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.SpecRGood

/-!
# clrIn-univ, Pk/S₀ transport (1): torsion and coefficient modules across a support change

Manuscript `diophantine_zq.tex`, tex 3455–3463 (the coefficient module `M_i` built over
`G_{K,S₀}` and inflated to the Selmer support `S ⊇ S₀`), tex 2836–2838 (`E[2^∞]` rational over
`K_{S₀}`).

For `S₀ ⊆ S`:

* `inclKS hS : K_{S₀} → K_S`; `inflMap_apply_coe`, `galS_comp_inclKS`: the restriction
  `G_{K,S} → G_{K,S₀}` acts on `K_{S₀} ⊂ K_S` as the original element (PROVED);
* `torsInfl hS W N : E(K_{S₀})[N] → E(K_S)[N]`, equivariant along the restriction
  (`torsInfl_smul`), compatible with the local comparisons (`compTors_torsInfl`), bijective under
  `FullTorsion` (`torsInfl_bijective`); `torsInflEquiv`;
* **`tensInfl`**: `A_i ⊗ E(K_S)[2^i] ≃ A_i ⊗ E(K_{S₀})[2^i]` (`id ⊗ torsInfl⁻¹`), `A_i`-linear
  (`tensInfl_smul`) and intertwining `G_{K,S}` with its restriction (`tensInfl_baseChange`).

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ

open NumberField IsDedekindDomain TensorProduct WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct baseChangeAct_tmul)
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside unramifiedOutside_mono resAbs
  resAbs_surjective resAbs_apply_coe resUnr resUnr_comp)

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S)

/-- **The inclusion `K_{S₀} ⊂ K_S`**. Kind: definition. -/
def inclKS : KS K S₀ →ₐ[K] KS K S := IntermediateField.inclusion (unramifiedOutside_mono K hS)

omit [NumberField K] in
theorem coe_inclKS (x : KS K S₀) :
    ((inclKS hS x : KS K S) : AlgebraicClosure K) = (x : AlgebraicClosure K) :=
  IntermediateField.coe_inclusion _ x

/-- **The restriction acts on `K_{S₀}` as the original element.** Kind: PROVED. -/
theorem inflMap_apply_coe (τ : GKS K S) (x : KS K S₀) :
    ((galS K S₀ (inflMap K hS τ) x : KS K S₀) : AlgebraicClosure K) =
      ((galS K S τ (inclKS hS x) : KS K S) : AlgebraicClosure K) := by
  obtain ⟨σ, rfl⟩ := resAbs_surjective K S τ
  have h1 : inflMap K hS (resAbs K S σ) = resAbs K S₀ σ := resUnr_comp K hS σ
  rw [h1]
  change ((resAbs K S₀ σ x : unramifiedOutside K S₀) : AlgebraicClosure K) =
    ((resAbs K S σ (inclKS hS x) : unramifiedOutside K S) : AlgebraicClosure K)
  rw [resAbs_apply_coe, resAbs_apply_coe, coe_inclKS]

theorem galS_comp_inclKS (τ : GKS K S) :
    (galS K S τ).toAlgHom.comp (inclKS hS) = (inclKS hS).comp (galS K S₀ (inflMap K hS τ)).toAlgHom :=
  AlgHom.ext fun x => Subtype.ext (by
    change ((galS K S τ (inclKS hS x) : KS K S) : AlgebraicClosure K) =
      ((inclKS hS (galS K S₀ (inflMap K hS τ) x) : KS K S) : AlgebraicClosure K)
    rw [coe_inclKS, inflMap_apply_coe])

omit [NumberField K] in
theorem inclS_apply' (S' : Set (HeightOneSpectrum (𝓞 K))) (y : KS K S') :
    inclS K S' y = (y : AlgebraicClosure K) := by
  rw [inclS, IntermediateField.coe_val]

theorem embS_apply' (S' : Set (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K))
    (y : KS K S') : embS K S' v y = decompEmb K v (inclS K S' y) := by
  rw [embS, AlgHom.comp_apply]

theorem embS_comp_inclKS (v : HeightOneSpectrum (𝓞 K)) :
    (embS K S v).comp (inclKS hS) = embS K S₀ v :=
  AlgHom.ext fun x => by
    rw [AlgHom.comp_apply, embS_apply', embS_apply', inclS_apply', inclS_apply', coe_inclKS]

/-! ### The torsion -/

variable (W : WeierstrassCurve K) (N : ℤ)

/-- **`E(K_{S₀})[N] → E(K_S)[N]`** along `K_{S₀} ⊂ K_S`. Kind: definition. -/
def torsInfl : TorsS K S₀ W N →+ TorsS K S W N where
  toFun P := ⟨Affine.Point.map (W' := W) (inclKS hS) (P : (W.baseChange (KS K S₀)).toAffine.Point),
    by
      have hP' : N • (P : (W.baseChange (KS K S₀)).toAffine.Point) = 0 :=
        (Submodule.mem_torsionBy_iff _ _).mp P.2
      change _ ∈ Submodule.torsionBy ℤ _ N
      rw [Submodule.mem_torsionBy_iff, ← map_zsmul, hP', map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ _ _)

omit [NumberField K] in
theorem coe_torsInfl (P : TorsS K S₀ W N) :
    ((torsInfl hS W N P : TorsS K S W N) : (W.baseChange (KS K S)).toAffine.Point) =
      Affine.Point.map (W' := W) (inclKS hS) (P : (W.baseChange (KS K S₀)).toAffine.Point) := rfl

/-- **The torsion map is equivariant along the restriction.** Kind: PROVED. -/
theorem torsInfl_smul (τ : GKS K S) (P : TorsS K S₀ W N) :
    torsInfl hS W N (inflMap K hS τ • P) = τ • torsInfl hS W N P := by
  apply Subtype.ext
  rw [coe_torsInfl, coe_smul_torsS, coe_smul_torsS, coe_torsInfl, Affine.Point.map_map,
    Affine.Point.map_map]
  change Affine.Point.map ((inclKS hS).comp (galS K S₀ (inflMap K hS τ)).toAlgHom) _ =
    Affine.Point.map ((galS K S τ).toAlgHom.comp (inclKS hS)) _
  rw [galS_comp_inclKS]

/-- **The torsion map is compatible with the local comparisons.** Kind: PROVED. -/
theorem compTors_torsInfl (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) (P : TorsS K S₀ W n) :
    compTors W n v (torsInfl hS W n P) = compTors W n v P := by
  apply Subtype.ext
  change Affine.Point.map (embS K S v) (Affine.Point.map (W' := W) (inclKS hS) _) =
    Affine.Point.map (embS K S₀ v) _
  rw [Affine.Point.map_map, embS_comp_inclKS]

omit [NumberField K] in
theorem torsInfl_injective : Function.Injective (torsInfl hS W N) := fun _ _ h =>
  Subtype.ext (Affine.Point.map_injective (inclKS hS) (congrArg Subtype.val h))

omit [NumberField K] in
/-- **Under full torsion the torsion map is bijective.** Kind: PROVED. -/
theorem torsInfl_bijective [W.IsElliptic] (n : ℕ) [NeZero n] (hW₀ : FullTorsion K S₀ W n)
    (hW : FullTorsion K S W n) : Function.Bijective (torsInfl hS W (n : ℤ)) := by
  have hne : n ^ 2 ≠ 0 := pow_ne_zero _ (NeZero.ne n)
  have : Finite (TorsS K S₀ W n) := Nat.finite_of_card_ne_zero (by rw [hW₀]; exact hne)
  have : Finite (TorsS K S W n) := Nat.finite_of_card_ne_zero (by rw [hW]; exact hne)
  exact (torsInfl_injective hS W n).bijective_of_nat_card_le (by rw [hW, hW₀])

/-- The torsion identification. Kind: definition. -/
def torsInflEquiv [W.IsElliptic] (n : ℕ) [NeZero n] (hW₀ : FullTorsion K S₀ W n)
    (hW : FullTorsion K S W n) : TorsS K S₀ W n ≃+ TorsS K S W n :=
  AddEquiv.ofBijective (torsInfl hS W n) (torsInfl_bijective hS W n hW₀ hW)

theorem torsInflEquiv_symm_smul [W.IsElliptic] (n : ℕ) [NeZero n] (hW₀ : FullTorsion K S₀ W n)
    (hW : FullTorsion K S W n) (τ : GKS K S) (Q : TorsS K S W n) :
    (torsInflEquiv hS W n hW₀ hW).symm (τ • Q) =
      inflMap K hS τ • (torsInflEquiv hS W n hW₀ hW).symm Q := by
  apply (torsInflEquiv hS W n hW₀ hW).injective
  rw [AddEquiv.apply_symm_apply]
  change τ • Q = torsInfl hS W n (inflMap K hS τ • (torsInflEquiv hS W n hW₀ hW).symm Q)
  rw [torsInfl_smul]
  change τ • Q = τ • (torsInflEquiv hS W n hW₀ hW) ((torsInflEquiv hS W n hW₀ hW).symm Q)
  rw [AddEquiv.apply_symm_apply]

/-! ### The coefficient tensors -/

variable (i : ℕ)

/-- **The coefficient tensors across the support change**, `id ⊗ torsInfl⁻¹`. Kind: definition. -/
def tensInfl [W.IsElliptic] (hW₀ : FullTorsion K S₀ W (2 ^ i)) (hW : FullTorsion K S W (2 ^ i)) :
    Acoef i ⊗[ℤ] TorsS K S W ((2 ^ i : ℕ) : ℤ) ≃+ Acoef i ⊗[ℤ] TorsS K S₀ W ((2 ^ i : ℕ) : ℤ) :=
  (LinearEquiv.lTensor (Acoef i) (torsInflEquiv hS W (2 ^ i) hW₀ hW).symm.toIntLinearEquiv).toAddEquiv

omit [NumberField K] in
theorem tensInfl_tmul [W.IsElliptic] (hW₀ : FullTorsion K S₀ W (2 ^ i))
    (hW : FullTorsion K S W (2 ^ i)) (a : Acoef i) (t : TorsS K S W ((2 ^ i : ℕ) : ℤ)) :
    tensInfl hS W i hW₀ hW (a ⊗ₜ t) = a ⊗ₜ (torsInflEquiv hS W (2 ^ i) hW₀ hW).symm t :=
  rfl

omit [NumberField K] in
/-- `tensInfl` is `A_i`-linear. Kind: PROVED. -/
theorem tensInfl_smul [W.IsElliptic] (hW₀ : FullTorsion K S₀ W (2 ^ i))
    (hW : FullTorsion K S W (2 ^ i)) (a : Acoef i) (m : Acoef i ⊗[ℤ] TorsS K S W ((2 ^ i : ℕ) : ℤ)) :
    tensInfl hS W i hW₀ hW (a • m) = a • tensInfl hS W i hW₀ hW m := by
  induction m using TensorProduct.inductionOn with
  | tmul b t => rw [TensorProduct.smul_tmul', tensInfl_tmul, tensInfl_tmul, TensorProduct.smul_tmul']
  | add m m' hm hm' => rw [smul_add, map_add, hm, hm', map_add, smul_add]

/-- `tensInfl` intertwines `G_{K,S}` with its restriction to `G_{K,S₀}`. Kind: PROVED. -/
theorem tensInfl_baseChange [W.IsElliptic] (hW₀ : FullTorsion K S₀ W (2 ^ i))
    (hW : FullTorsion K S W (2 ^ i)) (τ : GKS K S)
    (m : Acoef i ⊗[ℤ] TorsS K S W ((2 ^ i : ℕ) : ℤ)) :
    tensInfl hS W i hW₀ hW (baseChangeAct (Acoef i) _ τ m) =
      baseChangeAct (Acoef i) _ (inflMap K hS τ) (tensInfl hS W i hW₀ hW m) := by
  induction m using TensorProduct.inductionOn with
  | tmul b t =>
    rw [baseChangeAct_tmul, tensInfl_tmul, tensInfl_tmul, baseChangeAct_tmul,
      torsInflEquiv_symm_smul]
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', map_add, map_add]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
