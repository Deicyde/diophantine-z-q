import ZInQKernel.Contrib.LocalCoh.FrobH2

/-!
# Frobenius lifts: the action on `μ_n` and on unramified invariants (lane C, R4/R5 support)

For a nonarchimedean local field `F` and an arithmetic Frobenius lift `σ ∈ Gal(F̄/F)` (Tau Ceti's
`IsArithFrobeniusLift`), with `q = |k_F|` and `ρ = absoluteGaloisGroupRestrictEquiv F`:

* `restrictEquiv_smul_kummerCoeff` (PROVED): `ρ σ` acts on `μ_n` (for `n` prime to the residue
  characteristic) by `ζ ↦ ζ^q`, i.e. `ρ σ • x = q • x` on `KummerCoeff F n`;
* `fixed_iff_of_isArithFrobeniusLift` (PROVED): on a discrete module on which inertia acts
  trivially (through `ρ`), the `G_F`-invariants are the `ρ σ`-invariants (Tau Ceti's
  `topologicalClosure_zpowers_sup_inertiaSubgroup` and open stabilizers).

Kinds: PROVED. No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open TauCeti

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **A Frobenius lift acts on `μ_n` by `q = |k_F|`.** PROVED. -/
theorem restrictEquiv_smul_kummerCoeff {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobeniusLift F σ) {n : ℕ}
    (hn : n.Coprime (ringChar (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer)))
    (x : KummerCoeff F n) :
    absoluteGaloisGroupRestrictEquiv F σ • x =
      Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) • x := by
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass, toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
  apply Subtype.ext
  erw [absoluteGaloisGroupRestrictEquiv_apply, AlgEquiv.restrictNormalHom_apply]
  rw [hσ.apply_of_pow_eq_one hn]
  · exact (SubmonoidClass.coe_pow _ _).symm
  · have hu := (mem_rootsOfUnity n _).1 (x.toMul).2
    have := congrArg (fun u : (SeparableClosure F)ˣ =>
      (((u : SeparableClosure F) : AlgebraicClosure F))) hu
    simpa using this

/-- **Unramified invariants are Frobenius invariants**: on a discrete `G_F`-module on which inertia
acts trivially, `t` is `G_F`-invariant iff it is fixed by a Frobenius lift. PROVED. -/
theorem fixed_iff_of_isArithFrobeniusLift {T : Type} [AddCommGroup T]
    [DistribMulAction (AbsoluteGaloisGroup F) T] [TopologicalSpace T] [DiscreteTopology T]
    [ContinuousSMul (AbsoluteGaloisGroup F) T] {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobeniusLift F σ)
    (hI : ∀ g ∈ inertiaSubgroup F, ∀ t : T, absoluteGaloisGroupRestrictEquiv F g • t = t) (t : T) :
    (∀ g : AbsoluteGaloisGroup F, g • t = t) ↔ absoluteGaloisGroupRestrictEquiv F σ • t = t := by
  refine ⟨fun h => h _, fun h g => ?_⟩
  let ρ := absoluteGaloisGroupRestrictEquiv F
  let H : Subgroup (Field.absoluteGaloisGroup F) :=
    (MulAction.stabilizer (AbsoluteGaloisGroup F) t).comap ρ.toMonoidHom
  have hopen : IsOpen (H : Set (Field.absoluteGaloisGroup F)) :=
    (continuousSMul_iff_stabilizer_isOpen.1 inferInstance t).preimage ρ.continuous
  have hclosed : IsClosed (H : Set (Field.absoluteGaloisGroup F)) :=
    Subgroup.isClosed_of_isOpen H hopen
  have hle : Subgroup.zpowers σ ⊔ inertiaSubgroup F ≤ H :=
    sup_le (Subgroup.zpowers_le.2 h) (fun g hg => hI g hg t)
  have htop : (⊤ : Subgroup (Field.absoluteGaloisGroup F)) ≤ H := by
    rw [← hσ.topologicalClosure_zpowers_sup_inertiaSubgroup]
    exact Subgroup.topologicalClosure_minimal _ hle hclosed
  obtain ⟨g', rfl⟩ := ρ.surjective g
  exact htop (Subgroup.mem_top g')

end ZInQ.Contrib.LocalCoh
