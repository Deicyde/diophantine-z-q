import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves
import ZInQKernel.Contrib.OneProof.RC.EvenReading.DensityLeaf

/-! The address input in the form of Appendix G.4, beside `RCLeaves`

This module adds a second way to supply the address input of `RCLeaves`: the
post-leaves variant `PostLeavesGenuineEven` replaces the field `PostLeaves.address`
(the ELLIOT-clause form `AddressGenuine.AddressDensityLeaf`, a free reading `Rev`)
by `address_genuine_even`, the form `EvenReading.AddressDensityLeafGenuineEven`
that runs through the transported genuine even source, as Proposition
`ex:app-nonempty-seeds` does (tex 10259–10506, with the choice of `k` at tex
2595–2603). Every other field is copied with its type. `RCLeavesGenuineEven` is
`RCLeaves` with this variant in its `post` field, `toRCLeaves` completes it through
the proved bridge `EvenReading.addressDensityLeaf_of_genuineEven`, and the
receiver reaches `RestrictedConverseGenuine` through
`restrictedConverseGenuine_of_leaves`.

Add-only: the faithful form is stronger than or equal to the current field at the
same count. Genuine ⇒ current is proved (the bridge), while the converse is blocked:
the density models pin their reading, so the even models and the seed of a free
`Rev` say nothing about the genuine reading; the faithful form makes every prime of
`m₁` avoid `k`, while the current form gives one fresh prime; and the genuine source
is built from three Appendix E prints that are not fields of `Prints` or of
`RCLeaves`. Hence `RCLeaves`, `PostLeaves` and every field stay as they are. -/

set_option autoImplicit false
noncomputable section

namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology

attribute [local instance] Nat.fact_prime_two

/-- **The leaves at the chosen `h_*` and `δ_o`, with the address input in the form of
Appendix G.4.** A variant of `PostLeaves` (Leaves.lean:386): the same binders and field
order, every field copied with its type except `address`, which is replaced by
`address_genuine_even`. -/
structure PostLeavesGenuineEven {ℓ : ℕ} (W : WData ℓ) : Prop where
  /-- As `PostLeaves.companion` (Leaves.lean:392). -/
  companion : CompanionLeaf W
  /-- In the remaining branch (`¬ W.OddEmptyUnit`, tex 10268–10270, 10501–10505), the
  address inputs over the transported genuine even source (`AddressDensityLeafGenuineEven`):
  label data, an old support `Sold` containing the primes of `m₁` and prime to `k` (tex
  2595–2603, 10276–10286), a genuine even source `G` for `E^k` normalized at index 1 whose
  support `S` contains `Sold`, the primes of `k` and those of `m₂`, with `C.Lstar = W.Lstar`
  (tex 10288–10322), the odd density models and the odd and prepared filters, and, for the
  genuine reading `RevGen S G.r`, the even density models and the K-split seed (tex
  10323–10500). The K-split seed and the even density models stay ELLIOT clauses, now for
  the genuine reading. Constructing the source needs the three Appendix E prints
  (Waldspurger's nonvanishing and Corollaire 2, Ramsey's algebraic model) that are not
  fields of `Prints`. The bridge to `PostLeaves.address` discards the two inclusions
  `Sold ⊆ S` and the primes of `k` in `S`. -/
  address_genuine_even : ¬ W.OddEmptyUnit →
    ZInQ.Manuscript.RC.EvenReading.AddressDensityLeafGenuineEven W
  /-- As `PostLeaves.calibration` (Leaves.lean:427). -/
  calibration : CalibrationInputsH W.toRCData
  /-- As `PostLeaves.common_coordinate` (Leaves.lean:466). -/
  common_coordinate : CommonCoordinateInputsNF W.toRCData
  /-- As `PostLeaves.prim_regular` (Leaves.lean:501). -/
  prim_regular : PrimRegularityInputsHPK W.toRCData
  /-- As `PostLeaves.clearing_model` (Leaves.lean:534). -/
  clearing_model : ClearingInputsG3Q2 W.toRCData
  /-- As `PostLeaves.base_zero` (Leaves.lean:574). -/
  base_zero : BaseZeroLeafInputsText W.toRCData

/-- The variant gives the original `PostLeaves` (Leaves.lean:386): the address field
through the proved bridge `addressDensityLeaf_of_genuineEven`, with the structure's own
companion and the branch that guards the field; every other field copied. -/
theorem PostLeavesGenuineEven.toPostLeaves {ℓ : ℕ} {W : WData ℓ}
    (q : PostLeavesGenuineEven W) : PostLeaves W where
  companion := q.companion
  address := fun hU => ZInQ.Manuscript.RC.EvenReading.addressDensityLeaf_of_genuineEven
    q.companion hU (q.address_genuine_even hU)
  calibration := q.calibration
  common_coordinate := q.common_coordinate
  prim_regular := q.prim_regular
  clearing_model := q.clearing_model
  base_zero := q.base_zero

/-- **The remaining hypotheses of Theorem 5.3, with the address input in the form of
Appendix G.4.** A variant of `RCLeaves` (Leaves.lean:577): the same fields in the same
order, with `PostLeavesGenuineEven` in place of `PostLeaves` in `post`. -/
structure RCLeavesGenuineEven where
  /-- As `RCLeaves.hlPrint` (Leaves.lean:580). -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- As `RCLeaves.shimuraEmbeddings` (Leaves.lean:585). -/
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  /-- As `RCLeaves.carayolEulerFactors` (Leaves.lean:594). -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- As `RCLeaves.faltingsRigidity` (Leaves.lean:602). -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- As `RCLeaves.data` (Leaves.lean:606). -/
  data : ∀ ℓ : ℕ, ℤ → WData ℓ
  /-- As `RCLeaves.pre` (Leaves.lean:608). -/
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreLeaves ((data ℓ h).withHstar h)
  /-- As `RCLeaves.post` (Leaves.lean:615), with `PostLeavesGenuineEven` in place of
  `PostLeaves`. -/
  post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    ∀ δ : ℤ, IsLeast (data ℓ h).depthSet δ →
      PostLeavesGenuineEven ((data ℓ h).withChoices h δ)

/-- The variant gives the original `RCLeaves` (Leaves.lean:577): every field copied, `post`
mapped through `PostLeavesGenuineEven.toPostLeaves`. -/
def RCLeavesGenuineEven.toRCLeaves (L : RCLeavesGenuineEven) : RCLeaves where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun ℓ hadm hSel h hG δ hδ => (L.post ℓ hadm hSel h hG δ hδ).toPostLeaves

/-- **Theorem 5.3 from `Prints` and the variant leaves** (PROVED): the existing assembly
`restrictedConverseGenuine_of_leaves` at `L.toRCLeaves`. -/
theorem restrictedConverseGenuine_of_genuineEvenLeaves (P : Prints) (L : RCLeavesGenuineEven) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leaves P L.toRCLeaves

end ZInQ.Manuscript.RC.Wiring
