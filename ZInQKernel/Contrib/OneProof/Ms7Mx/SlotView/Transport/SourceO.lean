import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.GenA
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Final

/-!
# Option A, A3: the clearing source's limit functional over `𝒪[G]`

Manuscript `diophantine_zq.tex`, tex 5509–5517 and 5603–5617 (the clearing over `S = 𝒪[G]`).

The clearing of the text is over `S = 𝒪[G]`, with the functional `μ = 2^a λ_z` integral over `S`.
The source keeps its family complexes over `Λ_i[G]`; its limit functional is taken over `𝒪[G]`
directly, closed on the family limit read over `𝒪[G]`.

* **`LimFunO`** (definition, data): the limit functional over `𝒪[G]`; `LimFunO.zero`
  (definition; non-vacuity: the zero functional; the genuine `μ` is forced by the comparison
  of T1, not by this record);
* `cycO`, `cycO_hz` (definition; PROVED): the limit class read over `𝒪[G]`;
* **`specCoordO`** (definition): the coordinate at `x`, literally the `kmCoord` that
  `clearingModel_of_core` consumes.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N]

/-- **The clearing source's limit functional over `𝒪[G]`** (tex 5514–5516): a functional on the
degree-two terms of the family limit read over `𝒪[G]`, closed. Definition (data). -/
structure LimFunO (src : HomotopyFamilySource b N) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) where
  mu : ((familyLimit src.models U hU).map (φO b)).D2 ⊕ ((familyLimit src.models U hU).map (φO b)).N →
    MonoidAlgebra OO (SignGroup b)
  hmu : mu ᵥ* ((familyLimit src.models U hU).map (φO b)).toFour.d1 = 0

/-- The zero functional (non-vacuity of `LimFunO`). Definition. -/
def LimFunO.zero (src : HomotopyFamilySource b N) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) : LimFunO src U hU where
  mu := 0
  hmu := Matrix.zero_vecMul _

/-- The limit class read over `𝒪[G]`. Definition. -/
def cycO (src : HomotopyFamilySource b N) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    ((familyLimit src.models U hU).map (φO b)).D1 ⊕ ((familyLimit src.models U hU).map (φO b)).N →
      MonoidAlgebra OO (SignGroup b) :=
  (φO b) ∘ src.models.limitCycle (ulimGA U hU)

theorem cycO_hz (src : HomotopyFamilySource b N) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) :
    ((familyLimit src.models U hU).map (φO b)).toFour.d1 *ᵥ cycO src U hU = 0 :=
  FullPreComplex.map_hz _ (φO b) (src.models.limit_hz (ulimGA U hU))

/-- **The coordinate of the `𝒪`-clearing at `x`**: the Knudsen–Mumford coordinate of the
`x`-specialization of the family limit read over `𝒪[G]`, with the limit class and the functional
`μ`. It is the `u_rel x` of `clearingModel_of_core`. Definition. -/
def specCoordO (src : HomotopyFamilySource b N) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (μ : LimFunO src U hU) (x : Addr b) : FractionRing OO :=
  kmCoord (Cev3 ((familyLimit src.models U hU).map (φO b)) x).toFour
    (evK (sgnChar x) ∘ cycO src U hU) (evK (sgnChar x) ∘ μ.mu)
    (hzev3 (cycO_hz src U hU) x) (hlamev3 μ.hmu x)
    (σFull src.models.m0 src.models.m1 src.models.m2 src.models.N)

/-- **At the limit row, the `𝒪`-coordinate is the tree's coordinate**: for `μ = φO ∘ limitRow`
(d1's `Clr.muO`), `specCoordO` is `specCoord` of the source (by `hrel_of_spec` at the model
pinned by `rfl`). So the `𝒪`-clearing changes only the integrality of the comparison bases, not
the coordinate. PROVED. -/
theorem specCoordO_eq_specCoord (src : HomotopyFamilySource b N) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (μ : LimFunO src U hU)
    (hμ : μ.mu = (φO b) ∘ src.models.limitRow (ulimGA U hU)) (x : Addr b) :
    specCoordO src U hU μ x = ZInQ.Contrib.OneProof.MsRetarget.specCoord src.models U hU x := by
  obtain ⟨mu, hmu⟩ := μ
  change mu = _ at hμ
  subst hμ
  exact ZInQ.Contrib.OneProof.MsRetarget.hrel_of_spec src.models U hU x
    (familyLimit src.models U hU) rfl

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
