import ZInQKernel.Contrib.OneProof.Ms3StageInverse.GLam
import ZInQKernel.Contrib.RC53Assist.CentralUniversal.GenuineObjects
import ZInQKernel.Contrib.RC53Assist.IntegralDuality.TorsionFreeDualExactness
import ZInQKernel.Contrib.RC53Assist.DKLocalAdapter.CentralLocalMap

/-!
# Reduction modulo `2^s` of a quasi-isomorphism between torsion-free complexes

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5282–5283, 5336–5342: the comparison `M_K → C_K`
is used modulo every `2^s`).

If `f : E → F` is a chain map of complexes of torsion-free `ℤ₂`-modules whose mapping cone is
acyclic, the mapping cone of `ℤ₂/2^s ⊗ f` is acyclic: a cocycle modulo `2^s` lifts to a chain
whose boundary is divisible by `2^s`; the quotient is a cocycle (torsion-freeness), hence a
boundary, and the correction is a cocycle, hence a boundary. An acyclic cone gives the bound `1`
on the kernel and the cokernel on cohomology.

* `exists_one_tmul`, `eq_two_pow_smul_of_one_tmul_eq_zero`, `one_tmul_two_pow_smul` (PROVED):
  `ℤ₂/2^s ⊗ M = M/2^s M`, elementwise;
* `gAcyclic_cone_bcHom` (PROVED);
* `gLamQI_one_of_coneAcyclic` (PROVED);
* **`gLamQI_bcHom_of_quasiIso`** (PROVED): `ℤ₂/2^s ⊗ f` is invertible on cohomology.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GAcyclic)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom Rz)

section Quot

variable (s : ℕ) {M : Type*} [AddCommGroup M] [Module ℤ_[2] M]

/-- **Every element of `ℤ₂/2^s ⊗ M` is `1 ⊗ m`.** PROVED. -/
theorem exists_one_tmul (z : Rz s ⊗[ℤ_[2]] M) : ∃ m : M, (1 : Rz s) ⊗ₜ[ℤ_[2]] m = z := by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
    (quotTensorEquivQuotSMul M (twoAdicStage s) z)
  refine ⟨m, ?_⟩
  rw [← quotTensorEquivQuotSMul_symm_mk, hm, LinearEquiv.symm_apply_apply]

/-- **`1 ⊗ m = 0` in `ℤ₂/2^s ⊗ M` only if `m` is divisible by `2^s`.** PROVED. -/
theorem eq_two_pow_smul_of_one_tmul_eq_zero {m : M} (h : (1 : Rz s) ⊗ₜ[ℤ_[2]] m = 0) :
    ∃ m' : M, m = (2 : ℤ_[2]) ^ s • m' := by
  have h1 := congrArg (quotTensorEquivQuotSMul M (twoAdicStage s)) h
  have e1 : (1 : Rz s) = Ideal.Quotient.mk (twoAdicStage s) 1 := (map_one _).symm
  rw [map_zero, e1, quotTensorEquivQuotSMul_mk_tmul, one_smul,
    Submodule.Quotient.mk_eq_zero] at h1
  change m ∈ Ideal.span {(2 : ℤ_[2]) ^ s} • (⊤ : Submodule ℤ_[2] M) at h1
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨b, _, hb⟩ := h1
  exact ⟨b, hb.symm⟩

/-- **`1 ⊗ 2^s m = 0`** in `ℤ₂/2^s ⊗ M`. PROVED. -/
theorem one_tmul_two_pow_smul (m : M) :
    (1 : Rz s) ⊗ₜ[ℤ_[2]] ((2 : ℤ_[2]) ^ s • m) = 0 := by
  rw [← TensorProduct.smul_tmul]
  have e : (2 : ℤ_[2]) ^ s • (1 : Rz s) = 0 := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [e, TensorProduct.zero_tmul]

/-- Division by `2^s` in a torsion-free `ℤ₂`-module. PROVED. -/
theorem eq_zero_of_two_pow_smul [Module.IsTorsionFree ℤ_[2] M] {x : M}
    (h : (2 : ℤ_[2]) ^ s • x = 0) : x = 0 := by
  have hne : (2 : ℤ_[2]) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
  have hreg : IsRegular ((2 : ℤ_[2]) ^ s) :=
    ⟨fun _ _ hab => mul_left_cancel₀ hne hab, fun _ _ hab => mul_right_cancel₀ hne hab⟩
  exact Module.IsTorsionFree.isSMulRegular hreg (h.trans (smul_zero _).symm)

end Quot

section Cone

variable (s : ℕ) {E F : GCx ℤ_[2]} (f : GHom E F)

/-- The differential of the cone of `ℤ₂/2^s ⊗ f` on elements `1 ⊗ a`. PROVED. -/
theorem coneD_bc_tmul (i j : ℤ) (hij : i + 1 = j) (a : coneT f i) :
    (coneCx (bcHom (Rz s) f)).d i j hij ((1 : Rz s) ⊗ₜ[ℤ_[2]] a.1, (1 : Rz s) ⊗ₜ[ℤ_[2]] a.2) =
      ((1 : Rz s) ⊗ₜ[ℤ_[2]] ((coneCx f).d i j hij a).1,
        (1 : Rz s) ⊗ₜ[ℤ_[2]] ((coneCx f).d i j hij a).2) := by
  refine Prod.ext rfl ?_
  change _ - _ = (1 : Rz s) ⊗ₜ[ℤ_[2]] (_ - _)
  rw [TensorProduct.tmul_sub]
  rfl

/-- **The cone of `ℤ₂/2^s ⊗ f` is acyclic** when the cone of `f` is acyclic and the terms are
torsion-free. PROVED. -/
theorem gAcyclic_cone_bcHom (hE : ∀ n, Module.IsTorsionFree ℤ_[2] (E.X n))
    (hF : ∀ n, Module.IsTorsionFree ℤ_[2] (F.X n)) (h : GAcyclic (coneCx f)) :
    GAcyclic (coneCx (bcHom (Rz s) f)) := by
  have hT := ZInQ.Contrib.RC53Assist.IntegralDuality.coneCx_torsionFree f hE hF
  intro i j k hij hjk z hz
  obtain ⟨z1, z2⟩ := z
  obtain ⟨e, rfl⟩ := exists_one_tmul s z1
  obtain ⟨l, rfl⟩ := exists_one_tmul s z2
  rw [coneD_bc_tmul s f j k hjk (e, l)] at hz
  obtain ⟨e', he'⟩ := eq_two_pow_smul_of_one_tmul_eq_zero s (congrArg Prod.fst hz)
  obtain ⟨l', hl'⟩ := eq_two_pow_smul_of_one_tmul_eq_zero s (congrArg Prod.snd hz)
  have hd : (coneCx f).d j k hjk (@id ((coneCx f).X j) (e, l)) =
      (2 : ℤ_[2]) ^ s • @id ((coneCx f).X k) (e', l') :=
    Prod.ext he' hl'
  have hc : (coneCx f).d k (k + 1) rfl (@id ((coneCx f).X k) (e', l')) = 0 := by
    have hk := (coneCx f).d_d j k (k + 1) hjk rfl (@id ((coneCx f).X j) (e, l))
    rw [hd, map_smul] at hk
    have := hT (k + 1)
    exact eq_zero_of_two_pow_smul s hk
  obtain ⟨b, hb⟩ := h j k (k + 1) hjk rfl (@id ((coneCx f).X k) (e', l')) hc
  have hc' : (coneCx f).d j k hjk
      (@id ((coneCx f).X j) (e, l) - (2 : ℤ_[2]) ^ s • b) = 0 := by
    rw [map_sub, map_smul, hb, hd, sub_self]
  obtain ⟨a, ha⟩ := h i j k hij hjk _ hc'
  refine ⟨((1 : Rz s) ⊗ₜ[ℤ_[2]] a.1, (1 : Rz s) ⊗ₜ[ℤ_[2]] a.2), ?_⟩
  rw [coneD_bc_tmul s f i j hij a, ha]
  refine Prod.ext ?_ ?_
  · change (1 : Rz s) ⊗ₜ[ℤ_[2]] (e - (2 : ℤ_[2]) ^ s • b.1) = (1 : Rz s) ⊗ₜ[ℤ_[2]] e
    rw [TensorProduct.tmul_sub, one_tmul_two_pow_smul, sub_zero]
  · change (1 : Rz s) ⊗ₜ[ℤ_[2]] (l - (2 : ℤ_[2]) ^ s • b.2) = (1 : Rz s) ⊗ₜ[ℤ_[2]] l
    rw [TensorProduct.tmul_sub, one_tmul_two_pow_smul, sub_zero]

end Cone

section Conversion

variable {S : Type} [CommRing S] {E F : GCx S} (f : GHom E F)

/-- **An acyclic cone gives the bound `1`** on the kernel and the cokernel on cohomology, in
every degree. PROVED. -/
theorem gLamQI_one_of_coneAcyclic (h : GAcyclic (coneCx f)) (D : Set ℤ) : GLamQI f 1 D where
  ker j _ i hij x hx y hy := by
    obtain rfl : i = j - 1 := by omega
    have e2 : ∀ (m : ℤ) (h₁ : j = m) (h₂ : j - 1 + 1 = m),
        f.f j m h₁ x - F.d (j - 1) m h₂ y = 0 := by
      intro m h₁ h₂
      subst h₁
      rw [hy, sub_self]
    have hc : (coneCx f).d j (j + 1) rfl (x, y) = 0 := Prod.ext hx (e2 _ _ _)
    obtain ⟨a, ha⟩ := h (j - 1) j (j + 1) (by omega) rfl (x, y) hc
    exact ⟨a.1, by rw [one_smul]; exact congrArg Prod.fst ha⟩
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
      exact e
    have h2 : f.f (k - 1) (k - 1) rfl a.1 - F.d (k - 1 - 1) (k - 1) (by omega) a.2 = y :=
      congrArg Prod.snd ha
    refine ⟨a.1, h1 _ rfl, -a.2, ?_⟩
    rw [one_smul, map_neg, ← sub_eq_add_neg]
    exact h2.symm

end Conversion

/-- **Reduction modulo `2^s` of a quasi-isomorphism** between complexes of torsion-free
`ℤ₂`-modules is invertible on cohomology, in every degree. PROVED. -/
theorem gLamQI_bcHom_of_quasiIso (s : ℕ) {E F : GCx ℤ_[2]} (f : GHom E F)
    (hE : ∀ n, Module.IsTorsionFree ℤ_[2] (E.X n))
    (hF : ∀ n, Module.IsTorsionFree ℤ_[2] (F.X n))
    (hq : QuasiIso (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC f)) (D : Set ℤ) :
    GLamQI (bcHom (Rz s) f) 1 D :=
  gLamQI_one_of_coneAcyclic _ (gAcyclic_cone_bcHom s f hE hF
    ((ZInQ.Contrib.RC53Assist.DKLocalAdapter.quasiIso_toCC_iff_coneAcyclic f).mp hq)) D

/-- **`j ⊗ ℤ/2^s` is invertible on cohomology**, for the quasi-isomorphism `j : M_K → C_K` of S1:
the terms of the block model are free and those of `C_K` are torsion-free. PROVED. -/
theorem gLamQI_bcHom_kummerModel {K : Type} [Field K] [NumberField K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
    {W : WeierstrassCurve K} [W.IsElliptic]
    {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
    (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull) (s : ℕ) (D : Set ℤ) :
    GLamQI (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) 1 D :=
  gLamQI_bcHom_of_quasiIso s _
    (fun n => (inferInstance : Module.IsTorsionFree ℤ_[2]
      ((ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).idx n → ℤ_[2])))
    (fun n => ZInQ.Manuscript.RC53Assist.CentralUniversal.compactKummerTerm_isTorsionFree S W
      hFull n)
    (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom_quasiIso hP) D

end ZInQ.Contrib.OneProof.Ms3StageInverse
