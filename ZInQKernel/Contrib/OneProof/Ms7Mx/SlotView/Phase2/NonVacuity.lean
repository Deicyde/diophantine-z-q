import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.Fidelity
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.E3V2

/-!
# Non-vacuity of the phase-2 types, and the transport from phase 1

Every type introduced in phase 2 is shown inhabited: concretely where it has a trivial instance,
and otherwise relative to the tree's existing data, with the coordinates preserved.

* `zeroChain` (definition), **`classHolds_zeroChain`**, **`holds_withFun_zeroChain`** (PROVED):
  concrete instances of `ClassHolds` and of the derived chain over `ℚ`;
* **`chainView_nonempty_of_limitSTE`** (PROVED): a chain view exists wherever the tree's
  inner-limit datum exists at an address with an unused prime (`ChainView.ofLimitSTE`, same
  values);
* `AddrSlotV2.ofV` (definition), **`AddrSlotV2.uPrim_ofV`** (PROVED): every phase-1 slot gives a
  phase-2 slot with the same primitive coordinate;
* `FamilyPackageV.toV2`, `GenuineSelmerPackageV.toV2` (definitions),
  **`genuineSelmerPackageV2_nonempty`** (PROVED): the phase-2 packages are inhabited wherever the
  phase-1 packages are.

The chain start pin `ChainStartF` is not in this file: like `StartPin0F`, its inhabitedness is
the start-pin witness.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)

/-! ### Concrete instances -/

/-- The zero matrix data over a commutative ring. Definition. -/
def zeroChain (R : Type) [CommRing R] (m0 m1 m2 : ℕ) : ChainMat R m0 m1 m2 where
  d0 := 0
  d1 := 0
  d2 := 0
  Q _ := 0
  V _ := 0
  B _ := 0
  zP0 := 0
  lP0 := 0
  z _ := 0
  l _ := 0
  w _ := 0
  ν _ := 0

/-- **`ClassHolds` is inhabited** (concretely, over `ℚ`, before the first step). PROVED. -/
theorem classHolds_zeroChain (f : FrobSeq ℚ) (m0 m1 m2 : ℕ) :
    ClassHolds (zeroChain ℚ m0 m1 m2) ⊥ f 0 where
  h10 := fun a b => by simp [zeroChain]
  h21 := fun a b => by simp [zeroChain]
  hQVB := fun i hi => absurd hi (Nat.not_lt_zero i)
  hB := fun i hi => absurd hi (Nat.not_lt_zero i)
  hzP0 := fun a => by simp [zeroChain]
  hz := fun i hi => absurd hi (Nat.not_lt_zero i)
  hnorm := fun i hi => absurd hi (Nat.not_lt_zero i)
  hnormN := fun i hi => absurd hi (Nat.not_lt_zero i)

/-- **The derived chain is inhabited with its identities** (concretely, over `ℚ`). PROVED. -/
theorem holds_withFun_zeroChain (f : FrobSeq ℚ) (m0 m1 m2 : ℕ) :
    (withFun (zeroChain ℚ m0 m1 m2) f 0).Holds ⊥ f 0 :=
  holds_withFun _ _ _ (classHolds_zeroChain f m0 m1 m2) (zero_vecMul _)
    fun i hi => absurd hi (Nat.not_lt_zero i)

section Relative

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

/-- **A chain view exists wherever the tree's inner-limit datum exists** at an address with an
unused prime. PROVED. -/
theorem chainView_nonempty_of_limitSTE (h : Nonempty (CommonCoordinateLimitSTE C D F x U hU))
    (hne : (unusedAt F x).Nonempty) : Nonempty (ChainView C D F x U hU) :=
  h.map fun L => ChainView.ofLimitSTE L hne

variable {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}

/-- **The phase-2 slot of a phase-1 slot**: the chain view of the address package's inner-limit
datum at a chain address, the same view at a no-chain address. Definition. -/
def AddrSlotV2.ofV : AddrSlotV C D F x Ψ U hU h28 hI → AddrSlotV2 C D F x U hU
  | .chain A hne => .chain (ChainView.ofLimitSTE (AddrSlot.chain A hne).toLimitSTE hne)
  | .noChain V => .noChain V

/-- **The transport keeps the primitive coordinate.** PROVED. -/
theorem AddrSlotV2.uPrim_ofV : ∀ A : AddrSlotV C D F x Ψ U hU h28 hI,
    (AddrSlotV2.ofV A).uPrim = A.uPrim
  | .chain _ hne => ChainView.uPrim_ofLimitSTE _ hne
  | .noChain _ => rfl

end Relative

/-- **The phase-2 family package of a phase-1 family package.** Definition. -/
def FamilyPackageV.toV2 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
    {D : RCData ℓ} {F : Family} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (P : FamilyPackageV C D F h28 hI) : FamilyPackageV2 C D F where
  U := P.U
  hU := P.hU
  Ψ := P.Ψ
  hex := P.hex
  addr := fun x => AddrSlotV2.ofV (P.addr x)

/-- **The phase-2 package of a phase-1 package.** Definition. -/
def GenuineSelmerPackageV.toV2 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (pkg : GenuineSelmerPackageV W) : GenuineSelmerPackageV2 W where
  milne := pkg.milne
  iwasawa := pkg.iwasawa
  C := pkg.C
  fam := fun Co Ce F hF => (pkg.fam Co Ce F hF).toV2

/-- **The phase-2 packages are inhabited wherever the phase-1 packages are.** PROVED. -/
theorem genuineSelmerPackageV2_nonempty {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (h : Nonempty (GenuineSelmerPackageV W)) : Nonempty (GenuineSelmerPackageV2 W) :=
  h.map GenuineSelmerPackageV.toV2

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
