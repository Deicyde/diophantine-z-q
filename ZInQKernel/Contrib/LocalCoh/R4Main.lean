import ZInQKernel.Contrib.LocalCoh.R4

/-!
# R4 at `K_v`: `H²(K_v, M_i) ≃ₗ[A_i] M_i ⧸ (σ − q)M_i` (lane C)

**`nonempty_locH2_equiv_quot`** (PROVED): at a place `v ∤ 2`, from the counted print
`DerivedKummer.MilneFiniteLocalDualityPrint` (`B.milneFiniteLocalDuality`), lane c-B's dictionary
`TwistDictHyp W i α v h` (`h ≠ 0`), inertia acting trivially on `M_i` (`hUr`, lane c-B), and an
arithmetic Frobenius `σ` for `q = |𝓞_K/v|` in Disk's sense:
`Nonempty (locH W i α v 2 ≃ₗ[Acoef i] Mcoef K S W i α ⧸ range (frobMinus W i α v σ q))`,
the second component of `Disk.UnramifiedQuotientPrint`. No `GoodReductionV` hypothesis is used.

Kinds: definitions and PROVED theorems; the print is a hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open NumberField IsDedekindDomain TensorProduct TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (IsArithFrobenius frobMinus)

/-- The subgroup and `ℤ`-submodule quotients by the range of an endomorphism agree. -/
def quotRangeIntEquiv {T : Type} [AddCommGroup T] (g : T →+ T) :
    T ⧸ g.range ≃+ T ⧸ LinearMap.range g.toIntLinearMap :=
  QuotientAddGroup.quotientAddEquivOfEq (by ext t; simp [AddMonoidHom.mem_range])

section R4Main

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α]
  (v : Places K S) {h : K}

omit [W.IsElliptic] [IsOpenKer α] in
/-- The dictionary carries `σ − q` to `1 ⊗ (σ − q)`. PROVED. -/
theorem dict_frobMinus (D : TwistDictHyp W i α v h) (σ : Gloc K v.1) (q : ℕ)
    (x : Mcoef K S W i α) :
    D.e (frobMinus W i α v σ q x) = LinearMap.lTensor (Acoef i)
      (subQ (DistribMulAction.toAddEquiv ((localTwist W h v.1).TorsionCoeff (2 ^ i))
        (absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion K) σ)) q).toIntLinearMap
      (D.e x) := by
  change D.e (locMap K S v.1 σ • x - (q : Acoef i) • x) = _
  rw [map_sub, D.he, map_smul, Nat.cast_smul_eq_nsmul]
  generalize D.e x = y
  induction y using TensorProduct.inductionOn with
  | tmul a t =>
    rw [baseChangeAct_tmul, LinearMap.lTensor_tmul]
    change _ = a ⊗ₜ[ℤ] (_ - q • t)
    rw [TensorProduct.tmul_sub]
    congr 1
    exact (map_nsmul (TensorProduct.mk ℤ (Acoef i) _ a) q t).symm
  | add y z hy hz => rw [map_add, map_add, smul_add, add_sub_add_comm, hy, hz]

omit [W.IsElliptic] [IsOpenKer α] in
/-- Inertia acts trivially on the twist's torsion when it does on `M_i`. PROVED. -/
theorem inertia_trivial_twistTors (D : TwistDictHyp W i α v h) (hi : i ≠ 0)
    (hUr : ∀ g : Gloc K v.1, urRes K v.1 g = 1 → ∀ x : Mcoef K S W i α, locMap K S v.1 g • x = x)
    (g : Field.absoluteGaloisGroup (v.1.adicCompletion K))
    (hg : g ∈ inertiaSubgroup (v.1.adicCompletion K))
    (t : (localTwist W h v.1).TorsionCoeff (2 ^ i)) :
    absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion K) g • t = t := by
  have hg' : urRes K v.1 g = 1 := ZInQ.Manuscript.RC.Local.mem_inertia_iff_resUr.mp hg
  apply tmul_one_injective hi (nsmul_torsionBy_eq_zero (2 ^ i))
  have h1 := D.he g (D.e.symm ((1 : Acoef i) ⊗ₜ t))
  rw [hUr g hg', LinearEquiv.apply_symm_apply, baseChangeAct_tmul] at h1
  exact h1.symm

/-- **R4: `H²(K_v, M_i) ≃ₗ[A_i] M_i ⧸ (σ − q)M_i`** at a place `v ∤ 2` with inertia trivial on
`M_i`, for an arithmetic Frobenius `σ`, from the counted print and the dictionary. PROVED. -/
theorem nonempty_locH2_equiv_quot
    (hP : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (D : TwistDictHyp W i α v h) (hh : h ≠ 0)
    (hUr : ∀ g : Gloc K v.1, urRes K v.1 g = 1 → ∀ x : Mcoef K S W i α, locMap K S v.1 g • x = x)
    (h2 : (2 : 𝓞 K) ∉ v.1.asIdeal) (σ : Gloc K v.1) (q : ℕ)
    (hq : Nat.card (𝓞 K ⧸ v.1.asIdeal) = q) (hσ : IsArithFrobenius σ q) :
    Nonempty (ZInQ.Contrib.RC53Assist.Calibration.locH W i α v 2 ≃ₗ[Acoef i]
      (Mcoef K S W i α ⧸ LinearMap.range (frobMinus W i α v σ q))) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]; exact inferInstanceAs (Subsingleton (ZMod 1))
    have : Subsingleton (Acoef 0) := inferInstance
    have : Subsingleton (ZInQ.Contrib.RC53Assist.Calibration.locH W 0 α v 2) :=
      Module.subsingleton (Acoef 0) _
    have : Subsingleton (Mcoef K S W 0 α ⧸ LinearMap.range (frobMinus W 0 α v σ q)) :=
      Module.subsingleton (Acoef 0) _
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  have hi0 : i ≠ 0 := hi.ne'
  have := isElliptic_localTwist W hh v.1
  let _ : DecidableEq (v.1.adicCompletion K) := Classical.decEq _
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hn : IsUnit (((2 ^ i : ℕ)) : v.1.adicCompletion K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
  have hlift : IsArithFrobeniusLift (v.1.adicCompletion K) σ :=
    isArithFrobeniusLift_of_isArithFrobenius v.1 (by rw [hq]; exact hσ)
  have hqres : q = Nat.card
      (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.1.adicCompletion K)).integer) := by
    rw [← hq]; exact (ZInQ.Manuscript.RC.Local.natCard_residueField_adicCompletion K v.1).symm
  have hp2 := ZInQ.Manuscript.RC.Local.ringChar_residueField_ne_two h2
  have hpprime : (ringChar
      (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.1.adicCompletion K)).integer)).Prime :=
    (CharP.char_is_prime_or_zero
      (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.1.adicCompletion K)).integer)
      _).resolve_right (CharP.char_ne_zero_of_finite
      (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.1.adicCompletion K)).integer) _)
  have hcop : (2 ^ i).Coprime (ringChar
      (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.1.adicCompletion K)).integer)) :=
    Nat.Coprime.pow_left i ((Nat.coprime_primes Nat.prime_two hpprime).mpr (Ne.symm hp2))
  have hcyc : ∀ x : KummerCoeff (v.1.adicCompletion K) (2 ^ i),
      absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion K) σ • x = q • x := fun x => by
    rw [hqres]; exact restrictEquiv_smul_kummerCoeff hlift hcop x
  have hfix := fixed_iff_of_isArithFrobeniusLift hlift
    (inertia_trivial_twistTors W i α v D hi0 hUr)
  have hqodd : Odd q := hqres ▸ ZInQ.Manuscript.RC.Local.odd_natCard_residueField h2
  have hqc : Nat.Coprime q (2 ^ i) := (Nat.coprime_two_right.mpr hqodd).pow_right i
  set u := ZMod.unitOfCoprime q hqc
  have hqq' : ((q * ((u⁻¹ : (ZMod (2 ^ i))ˣ) : ZMod (2 ^ i)).val : ℕ) : ZMod (2 ^ i)) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime q hqc, Units.mul_inv]
  obtain ⟨c⟩ := nonempty_h2Equiv_quot (localTwist W h v.1) (2 ^ i) hn hP
    (absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion K) σ) q _ hcyc hfix hqq'
  obtain ⟨Φ, hΦ⟩ := exists_h2Equiv_quot (F := v.1.adicCompletion K) i
    (nsmul_torsionBy_eq_zero (2 ^ i)) (M := LocMod W i α v)
    (show LocMod W i α v ≃ₗ[Acoef i] _ from D.e)
    (fun σ' m => by rw [ResMod.smul_def]; exact D.he σ' m) _
    (show LocMod W i α v →ₗ[Acoef i] LocMod W i α v from frobMinus W i α v σ q)
    (dict_frobMinus W i α v D σ q) (c.trans (quotRangeIntEquiv _))
  refine ⟨((locH2AddEquiv W i α v).trans Φ).toLinearEquiv (fun a x => ?_)⟩
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, locH2AddEquiv_smul, hΦ]
  exact rfl

end R4Main

end ZInQ.Contrib.LocalCoh
