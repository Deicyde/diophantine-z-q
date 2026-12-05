import ZInQKernel.Contrib.LocalCoh.FinDual
import ZInQKernel.Contrib.LocalCoh.Coef
import ZInQKernel.Contrib.RC53Assist.DerivedKummer.LocalDuality
import ZInQKernel.Contrib.RC53Assist.DerivedKummer.DegreeZero
import ZInQKernel.Contrib.CloudB3RC53.Duality.WeilPerfect

/-!
# The degree-two local cohomology of an unramified torsion module (lane C, R4 core)

For a nonarchimedean local field `F` of characteristic zero, an elliptic curve `B/F`, `n`
invertible in `F` and `T = B(Fˢ)[n]` (Tau Ceti's `TorsionCoeff`), let `σ ∈ G_F` act on `μ_n` by
`q` (`q` invertible mod `n`) and suppose the `G_F`-invariants of `T` are the `σ`-invariants (the
unramified case: `σ` a Frobenius lift and inertia trivial on `T`). Then

* `weilZ` (definition): the Weil pairing `T × T → ℤ/n` (Tau Ceti's `torsionCoeffWeilPairing`
  read through `kummerCoeffAddEquivZMod`); `weilZ_bijective` (PROVED, from main's
  `Duality.weilPairing_perfect`); `weilZ_smul` (PROVED): `w(σx, σy) = q · w(x, y)`;
* **`nonempty_h2Equiv_quot`** (PROVED, from the counted print
  `DerivedKummer.MilneFiniteLocalDualityPrint`):
  `H²(G_F, T) ≃+ T ⧸ (σ − q)T`, as the composite
  `H²(G_F, T) ≃ Hom(B(F)[n], ℚ/ℤ)` (print) `≃ Hom(T^{G_F}, ℚ/ℤ)` (`torsionH0Equiv`)
  `= Hom(ker(σ − 1), ℤ/n)` `≃ T ⧸ (σ − q)T` (`quotRangeSubQEquiv`, the Weil pairing).

Kinds: definitions and PROVED theorems; the print is a hypothesis (counted input
`B.milneFiniteLocalDuality`).
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open TauCeti TauCeti.ContCohomology

section Weil

variable {F : Type} [Field F] (B : WeierstrassCurve F) [B.IsElliptic] (n : ℕ)
  (hn : IsUnit (n : F))

/-- **The Weil pairing with values in `ℤ/n`.** -/
def weilZ : B.TorsionCoeff n →+ B.TorsionCoeff n →+ ZMod n :=
  (AddEquiv.addMonoidHomCongrRight (kummerCoeffAddEquivZMod (K := F) hn)).toAddMonoidHom.comp
    (B.torsionCoeffWeilPairing n hn)

theorem weilZ_apply (x y : B.TorsionCoeff n) :
    weilZ B n hn x y = kummerCoeffAddEquivZMod (K := F) hn (B.torsionCoeffWeilPairing n hn x y) :=
  rfl

/-- The `ℤ/n`-valued Weil pairing is perfect on the left. PROVED. -/
theorem weilZ_bijective : Function.Bijective (weilZ B n hn) :=
  (AddEquiv.addMonoidHomCongrRight (kummerCoeffAddEquivZMod (K := F) hn)).bijective.comp
    (ZInQ.Contrib.CloudB3RC53.Duality.weilPairing_perfect B n hn).1

/-- **`w(σx, σy) = q · w(x, y)`** when `σ` acts on `μ_n` by `q`. PROVED. -/
theorem weilZ_smul (σ : AbsoluteGaloisGroup F) (q : ℕ)
    (hcyc : ∀ x : KummerCoeff F n, σ • x = q • x) (x y : B.TorsionCoeff n) :
    weilZ B n hn (σ • x) (σ • y) = q • weilZ B n hn x y := by
  rw [weilZ_apply, weilZ_apply, B.torsionCoeffWeilPairing_smul, hcyc, map_nsmul]

end Weil

section H2

variable {F : Type} [Field F] [DecidableEq F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (B : WeierstrassCurve F) [B.IsElliptic] (n : ℕ)
  (hn : IsUnit (n : F))

/-- `σ` as an additive automorphism of the torsion module. -/
abbrev sigmaT (σ : AbsoluteGaloisGroup F) : B.TorsionCoeff n ≃+ B.TorsionCoeff n :=
  DistribMulAction.toAddEquiv (B.TorsionCoeff n) σ

omit [DecidableEq F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [B.IsElliptic] in
theorem torsionCoeff_nsmul_eq (t : B.TorsionCoeff n) : n • t = 0 :=
  nsmul_torsionBy_eq_zero n t

include hn in
omit [DecidableEq F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
theorem finite_torsionCoeff : Finite (B.TorsionCoeff n) :=
  Nat.finite_of_card_ne_zero (by
    rw [B.natCard_torsionCoeff hn]
    exact pow_ne_zero 2 (hn.neZero_natCast).out)

include hn in
/-- **`H²(G_F, T) ≃+ T ⧸ (σ − q)T`** for `σ` acting on `μ_n` by `q` (`q q' ≡ 1 mod n`), when the
`G_F`-invariants of `T` are its `σ`-invariants. PROVED, from the counted print. -/
theorem nonempty_h2Equiv_quot
    (hP : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (σ : AbsoluteGaloisGroup F) (q q' : ℕ) (hcyc : ∀ x : KummerCoeff F n, σ • x = q • x)
    (hfix : ∀ t : B.TorsionCoeff n, (∀ g : AbsoluteGaloisGroup F, g • t = t) ↔ σ • t = t)
    (hqq' : ((q * q' : ℕ) : ZMod n) = 1) :
    Nonempty (H2 (AbsoluteGaloisGroup F) (B.TorsionCoeff n) ≃+
      (B.TorsionCoeff n ⧸ (subQ (sigmaT B n σ) q).range)) := by
  have : NeZero n := hn.neZero_natCast
  have : Finite (B.TorsionCoeff n) := finite_torsionCoeff B n hn
  have hT := torsionCoeff_nsmul_eq B n
  have hqT : ∀ t : B.TorsionCoeff n, (q * q') • t = t := fun t => by
    let _ := AddCommGroup.zmodModule hT
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), hqq', one_smul]
  obtain ⟨-, -, -, e1, -⟩ := hP F B n hn
  have hK : H0 (AbsoluteGaloisGroup F) (B.TorsionCoeff n) = (subOne (sigmaT B n σ)).ker := by
    ext t
    rw [AddMonoidHom.mem_ker, subOne_apply, sub_eq_zero]
    exact hfix t
  have hKn : ∀ v : (subOne (sigmaT B n σ)).ker, n • v = 0 := fun v => Subtype.ext (by
    simp [hT v])
  let e2 : AddSubgroup.torsionBy B.toAffine.Point n ≃+ (subOne (sigmaT B n σ)).ker :=
    (ZInQ.Contrib.RC53Assist.DerivedKummer.DegreeZero.torsionH0Equiv B n).trans
      (AddEquiv.addSubgroupCongr hK)
  exact ⟨e1.trans ((AddEquiv.addMonoidHomCongrLeft e2).trans
    ((ZInQ.Contrib.RC53Assist.DerivedKummer.charactersToZMod n hKn).trans
      (quotRangeSubQEquiv hT (weilZ B n hn) (weilZ_bijective B n hn) (sigmaT B n σ) q
        (weilZ_smul B n hn σ q hcyc) q' hqT hqq').symm))⟩

end H2

end ZInQ.Contrib.LocalCoh
