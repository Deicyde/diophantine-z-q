import ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints

/-!
# hRank V1, Phase 1: the package interfaces (P-If)

Prop-valued statements of every package output of the Phase 1 split for the hRank twist route,
plus the curve `curveL` and the target `HRankV1Target`. Nothing here is proved; `Skeleton.lean`
proves `HRankV1Target` from the print rows R1–R5 (`HRankTwist.Prints`, `HRankTwist.LocalPrints`),
the live-row abstractions and the package Props below, as the check that the contract composes.

Package owners (design note, row owner, 2026-11-29):

* P-E: `CurveLFacts`.
* P-Gal: `TateRepExists`, `FrobeniusExists`, `CompletionEmbedding`.
* P-Tr: `GoodTraceDictionary`.
* P-BN: `TraceConjOfIrreducible`.
* P-Loc: `CondConjInvariant`, `UnramifiedCondZero`, `LocalAdditive`, `LocalMult`.
* P-Coef: `CoefIntOfPrimeInt`, `CoefOfPrimeAgreement`.
* P-Asm (hosted): `NewformOfBCDT` (from `BCDTThmAPrinted` and
  `NewformGlueG0.exists_newform_almost_all_prime_coeff`) and `CarayolAbstract` (from
  `carayolThmAFrob`).
* Open (no owner yet): `TateDetCyclotomic`, `det ρ_{E,ℓ} = ε_ℓ`. It needs the Weil pairing,
  which the tree lacks; it is printed as Darmon–Diamond–Taylor, Prop. 2.8 (a), p. 56.

Conventions: `ℚ̄ = PkgI4.Qbar`, `G_ℚ = PkgI4.GQ`, `G_{ℚ_p} = PkgI4.GQp p` mapped to `G_ℚ` by
`PkgI4.decomp p`, `ℓ`-adic representations are `PkgI4.GaloisRep ℓ 2` (continuous, entries in
`ℚ̄_ℓ = PadicAlgCl ℓ`), the local conductor is `localCond` (R2's `m_p`: `codim ρ^{I_p} +
∫₀^∞ codim ρ^{I_p^u} du`, LadicCond's `codimInv` over `inertiaSet` and `upperAbs`), and the
coefficient of a newform is its `q`-expansion coefficient of period one.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open scoped WeierstrassCurve

/-! ## The curve and the target -/

/-- `E_l : y² = x(x − l)(x + 3l) = x³ + 2l·x² − 3l²·x`, the consumer's curve. -/
def curveL (l : ℕ) : WeierstrassCurve ℚ := ⟨0, 2 * (l : ℚ), 0, -3 * (l : ℚ) ^ 2, 0⟩

/-- **The target.** For `l > 0` squarefree with `l ≡ 11 (mod 12)`, analytic rank one of `E_l`
(read through an entire `F` equal to `L(E_l, s)` on `Re s > 3/2`, with `F(1) = 0`,
`F'(1) ≠ 0`, exactly as in R1 `GZThm73NonTorsionAtLevel`) gives a point of infinite order on
`E_l(ℚ)`. Proved in `Skeleton.lean` from the rows and the packages. -/
def HRankV1Target : Prop :=
  ∀ l : ℕ, 0 < l → Squarefree l → l % 12 = 11 →
    ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = (curveL l).LSeries s) →
      F 1 = 0 → deriv F 1 ≠ 0 → ∃ P : (curveL l).toAffine.Point, ¬ IsOfFinAddOrder P

/-! ## P-E: the arithmetic of `E_l` -/

/-- **P-E.** The arithmetic of `E_l` for `l > 0` squarefree, `l ≡ 11 (mod 12)`, in exactly the
forms R2 (`DDTProp212a`) and R3 (`Serre1972Sec56a`) consume:
`Δ = 2⁸·3²·l⁶`, `c₄ = 2⁴·13·l²`, `Δ` a unit; and, given the (Prop-valued) elliptic instance,
`j = 2⁴·13³/3²`, integral coefficients, a minimal equation at every prime, good reduction at
`q ∤ 6l`, multiplicative reduction at 3, split there (the reduction mod 3 is `x²(x + 2l)`, node
tangents `y² = 2l·x² = x²` as `l ≡ 2 (mod 3)`), Mathlib's `a₃(E_l) = 1`, not semi-stable at
`q = 2` and at `q ∣ l` with Mathlib's `a_q(E_l) = 0` there, and `v_q(j) ≥ 0` for `q ≠ 3`.
Provable from the definitions (Mathlib's reduction classes, `WeierstrassCurve.LFunction`). -/
def CurveLFacts : Prop :=
  ∀ l : ℕ, 0 < l → Squarefree l → l % 12 = 11 →
    (curveL l).Δ = 2 ^ 8 * 3 ^ 2 * (l : ℚ) ^ 6 ∧ (curveL l).c₄ = 2 ^ 4 * 13 * (l : ℚ) ^ 2 ∧
    IsUnit (curveL l).Δ ∧
    ∀ [(curveL l).IsElliptic],
      (curveL l).j = 2 ^ 4 * 13 ^ 3 / 3 ^ 2 ∧
      (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, (curveL l).a₁ = a₁ ∧ (curveL l).a₂ = a₂ ∧ (curveL l).a₃ = a₃ ∧
        (curveL l).a₄ = a₄ ∧ (curveL l).a₆ = a₆) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ((curveL l).baseChange ℚ_[q]).IsMinimal ℤ_[q]) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ 6 * l →
        ((curveL l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ _ : Fact (Nat.Prime 3), ((curveL l).baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ((curveL l).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3]) ∧
      (curveL l).LFunction 3 = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ l) →
        ¬ (((curveL l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
          ((curveL l).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q])) ∧
      (∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ l) → (curveL l).LFunction q = 0) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 → 0 ≤ padicValRat q (curveL l).j)

/-! ## The `ℓ`-adic representation of an elliptic curve (P-Gal) -/

open Classical in
/-- `ρ` is the `ℓ`-adic representation of `E` (Tau Ceti's `tateModuleGaloisRepresentation` on
`T_ℓ E` over `ℚ̄`) in some `ℤ_ℓ`-basis `b` of `T_ℓ E`, read in `ℚ̄_ℓ`. -/
def IsTateRep (E : WeierstrassCurve ℚ) (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisRep ℓ 2) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E⁄Qbar).toAffine.Point),
    ∀ σ : GQ, ρ.mat σ =
      (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).map
        (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))

/-- **P-Gal.** `ρ_{E,ℓ}` as a continuous `GaloisRep ℓ 2`: it exists (`T_ℓ E` is free of rank 2,
the action is continuous, `WeierstrassCurve.finrank_tateModule`,
`continuous_tateModuleGaloisRepresentation_apply`), and every such `ρ` restricts at every `p`
to a matrix form `ρ'` of R2's `IsTateMatrixRep` with entries in `ℚ_ℓ`. -/
def TateRepExists : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime],
    (∃ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ) ∧
    ∀ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ → ∀ (p : ℕ) [Fact p.Prime],
      ∃ ρ' : GQp p →* GL (Fin 2) ℚ_[ℓ], IsTateMatrixRep E ℓ p ρ' ∧
        ∀ σ : GQp p, ((ρ.restrictLocal p σ : GL (Fin 2) (PadicAlgCl ℓ)) :
            Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
          ((ρ' σ : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map
            (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))

/-- **P-Gal.** Every prime has an arithmetic Frobenius at some place of `ℚ̄` above it. -/
def FrobeniusExists : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p ∧ IsArithFrob σ v p

/-- **P-Gal (for P-Asm).** For a number field `K` and an embedding `ιL : K → ℚ̄_ℓ`, the
completion of `K` at the induced prime is, as a topological field over `K`, the closure of
`ιL(K)` in `ℚ̄_ℓ`: there is a continuous `K`-algebra embedding of the adic completion into `ℚ̄_ℓ`
extending `ιL` whose image is the topological closure of `ιL(K)`. Used to transport
`carayolThmAFrob` (stated over a completion `K_λ`) to `CarayolAbstract`. Not used by the
skeleton. -/
def CompletionEmbedding : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (ιL : K →+* PadicAlgCl ℓ),
    ∃ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
      (e : v.adicCompletion K →+* PadicAlgCl ℓ),
      Continuous e ∧ (∀ x : K, e (x : v.adicCompletion K) = ιL x) ∧
      Set.range e = closure (Set.range ιL)

/-- **P-Gal (open, Weil pairing).** `det ρ_{E,ℓ} = ε_ℓ` on every decomposition group:
Darmon–Diamond–Taylor, Prop. 2.8 (a), p. 56 ("The determinant of `ρ_{E,ℓ}` is `ε_ℓ`"), proved
there by the Weil pairing, which the tree does not have. Needed by `LocalAdditive` (the inertia
image is in `SL₂`). -/
def TateDetCyclotomic : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisRep ℓ 2),
    IsTateRep E ℓ ρ → ∀ (p : ℕ) [Fact p.Prime] (σ : GQp p),
      ((ρ.restrictLocal p σ : GL (Fin 2) (PadicAlgCl ℓ)) :
          Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
        algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (epsLocal p ℓ σ)

/-! ## P-Tr: the trace dictionary at good primes -/

/-- **P-Tr.** For `E/ℚ` with a minimal equation of good reduction at `p` and `ℓ ≠ p`, `ρ_{E,ℓ}`
is unramified at `p` and its trace at every arithmetic Frobenius above `p` is Mathlib's
`a_p(E) = E.LFunction p` (from Tate 1974, Thm 2 and Thm 4, rows R6a/R6b, plus the
Galois-equivariance of reduction). -/
def GoodTraceDictionary : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime],
    (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ →
      ρ.UnramifiedAt p ∧
        ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
          (ρ.mat σ).trace = ((E.LFunction p : ℤ) : PadicAlgCl ℓ)

/-! ## P-BN: Chebotarev and Brauer–Nesbitt -/

/-- **P-BN.** Two continuous representations `G_ℚ → GL₂(ℚ̄_ℓ)`, both unramified outside a
finite set `S` with equal traces at every arithmetic Frobenius outside `S`, the first
irreducible (over `ℚ̄_ℓ`, `PkgI4.GaloisRep.IsIrreducible`), are conjugate in `GL₂(ℚ̄_ℓ)`. From
the tree's Chebotarev (`chebotarevExists`) and Brauer–Nesbitt (`brauerNesbittChar0`). -/
def TraceConjOfIrreducible : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ 2) (S : Finset ℕ), ρ₁.IsIrreducible →
    (∀ p : ℕ, p.Prime → p ∉ S → ρ₁.UnramifiedAt p ∧ ρ₂.UnramifiedAt p ∧
      ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
        (ρ₁.mat σ).trace = (ρ₂.mat σ).trace) →
    ∃ h : GL (Fin 2) (PadicAlgCl ℓ), ∀ σ : GQ, ρ₂.toHom σ = h * ρ₁.toHom σ * h⁻¹

/-! ## The live-row abstractions (P-Asm, hosted) -/

/-- The `n`-th coefficient of a newform (period-one `q`-expansion). -/
abbrev coeffN {M : ℕ} [NeZero M] (g : Newform M 2) (n : ℕ) : ℂ :=
  (qExpansion 1 g.toCuspForm).coeff n

/-- **P-Asm (hosted).** Modularity in newform form: for `E/ℚ` elliptic there is a newform `g` of
weight 2, some level `M`, trivial character, with `a_p(g) = a_p(E)` outside a finite set. From
`BCDTPrint.BCDTThmAPrinted` and the proved `NewformGlueG0.exists_newform_almost_all_prime_coeff`
(as in PR #218's `exists_newform_lseries_eq`, steps 1–2); `BCDTPrint.Statement` imports the held
`PoleS12.Leaves`, so the step is stated here and proved on the hosted side. -/
def NewformOfBCDT : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → coeffN g p = ((E.LFunction p : ℤ) : ℂ)

/-- The local conductor of R2: `codim ρ^{I_p} + ∫₀^∞ codim ρ^{I_p^u} du`. -/
def localCond {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (ρ : GQp p →* GL (Fin 2) k) : ℝ :=
  (codimInv ρ (inertiaSet : Set (GQp p)) : ℝ) +
    ∫ u in Set.Ioi (0 : ℝ), (codimInv ρ (upperAbs p u) : ℝ)

/-- `ρ` is a Carayol representation of `g` at `ℓ` (through `ιC`, `ιL`): irreducible over `ℚ̄_ℓ`,
unramified at `p ∤ Mℓ` with trace `ιL(α)` at every arithmetic Frobenius, `ιC(α) = a_p(g)`, and
local conductor `v_p(M)` at every `p ≠ ℓ`. -/
def IsCarayolRep {M : ℕ} [NeZero M] (g : Newform M 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (ρ : GaloisRep ℓ 2) : Prop :=
  ρ.IsIrreducible ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M * ℓ → ρ.UnramifiedAt p ∧
      ∃ α : Qbar, ιC α = coeffN g p ∧
        ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
          (ρ.mat σ).trace = ιL α) ∧
    ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → localCond (ρ.restrictLocal p) = (M.factorization p : ℝ)

/-- **P-Asm (hosted).** Carayol's theorem, abstracted: every newform of weight 2 with trivial
character has a Carayol representation at every `ℓ` for every pair of embeddings. From the live
row `carayolThmAFrob` through `CompletionEmbedding` and LadicCond's `SwanIntegral` glue (the
conductor there is `condExp`). -/
def CarayolAbstract : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2), g.χ = 1 →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ),
      ∃ ρ : GaloisRep ℓ 2, IsCarayolRep g ℓ ιC ιL ρ

/-! ## P-Loc: local comparisons -/

/-- **P-Loc.** The local conductor is invariant under conjugation in `GL₂(ℚ̄_ℓ)`. -/
def CondConjInvariant : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ 2) (h : GL (Fin 2) (PadicAlgCl ℓ)),
    (∀ σ : GQ, ρ₂.toHom σ = h * ρ₁.toHom σ * h⁻¹) →
    ∀ (p : ℕ) [Fact p.Prime], localCond (ρ₂.restrictLocal p) = localCond (ρ₁.restrictLocal p)

/-- **P-Loc / P-Gal.** A representation unramified at `p ≠ ℓ` (inertia at every place of `ℚ̄`
above `p` acts trivially) has local conductor 0 at `p` (`decomp p` maps `inertiaSet` and
`upperAbs p u`, `u > 0`, into inertia at a place above `p`). -/
def UnramifiedCondZero : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisRep ℓ 2) (p : ℕ) [Fact p.Prime], p ≠ ℓ →
    ρ.UnramifiedAt p → localCond (ρ.restrictLocal p) = 0

/-- **P-Loc.** Additive reduction with `j` integral (R3's case): the local conductor of
`ρ_{E,ℓ}` at `p ≠ ℓ` is at least 2. From R3 (finite inertia image, faithful on `E[ℓ^k]`,
`ℓ^k ≥ 3`, nontrivial), `TateDetCyclotomic` (the image lies in `SL₂`, `ε` being unramified at
`p ≠ ℓ`) and the fact that a finite subgroup of `SL₂` in characteristic 0 fixing a nonzero vector
is trivial, so `V^{I_p} = 0`. -/
def LocalAdditive : Prop :=
  Serre1972Sec56a → TateDetCyclotomic →
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆) →
    (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
    ∀ (p : ℕ) [Fact p.Prime],
      ¬ ((E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] ∨
        (E.baseChange ℚ_[p]).HasMultiplicativeReduction ℤ_[p]) →
      0 ≤ padicValRat p E.j →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ →
        2 ≤ localCond (ρ.restrictLocal p)

/-- **P-Loc.** Multiplicative reduction at `p ≠ ℓ` (R2's case): the local conductor of
`ρ_{E,ℓ}` at `p` is 1, and if a representation `ρ` conjugate to `ρ_{E,ℓ}` has the local form
`(χε ∗; 0 χ)` of R4 (e) with `χ` unramified and `χ(Frob_p) = c`, then `c = 1` for split and
`c = −1` for non-split reduction. From R2 (shape `(ε ∗; 0 1) ⊗ δ`, conductor 1), the existence
of the unramified quadratic character `δ` and of a local arithmetic Frobenius, `ε(Frob_p) = p`
on `ℓ`-power roots of unity, and the comparison of characteristic polynomials
(`{εδ, δ} = {χε, χ}`, `p² ≠ 1`). -/
def LocalMult : Prop :=
  DDTProp212a →
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime],
    (E.baseChange ℚ_[p]).HasMultiplicativeReduction ℤ_[p] →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ ρE : GaloisRep ℓ 2, IsTateRep E ℓ ρE →
      localCond (ρE.restrictLocal p) = 1 ∧
      ∀ (ρ : GaloisRep ℓ 2) (h : GL (Fin 2) (PadicAlgCl ℓ)),
        (∀ σ : GQ, ρ.toHom σ = h * ρE.toHom σ * h⁻¹) →
        ∀ (c : PadicAlgCl ℓ) (χ : GQp p →* (PadicAlgCl ℓ)ˣ), Continuous χ →
          (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) →
          (∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = c) →
          (∃ g : GL (Fin 2) (PadicAlgCl ℓ), ∀ σ : GQp p, ∃ c' : PadicAlgCl ℓ,
            ((g * ρ.restrictLocal p σ * g⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) :
                Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
              !![(χ σ : PadicAlgCl ℓ) * algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (epsLocal p ℓ σ), c';
                0, (χ σ : PadicAlgCl ℓ)]) →
          ((E.baseChange ℚ_[p]).HasSplitMultiplicativeReduction ℤ_[p] → c = 1) ∧
          (¬ (E.baseChange ℚ_[p]).HasSplitMultiplicativeReduction ℤ_[p] → c = -1)

/-! ## P-Coef: coefficients from primes -/

/-- **P-Coef.** A newform of weight 2 and trivial character whose prime coefficients are
integers has all coefficients integers (multiplicativity and the prime-power recursions,
`newform_prime_pow_recurrence`; `a₀ = 0`). -/
def CoefIntOfPrimeInt : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2), g.χ = 1 →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, coeffN g p = z) → ∀ n : ℕ, ∃ z : ℤ, coeffN g n = z

/-- **P-Coef.** A newform of weight 2 and trivial character with `a_p(g) = a_p(E)` at every
prime, for `E/ℚ` with a minimal equation at every prime, has `a_n(g) = a_n(E)` for every
`n ≥ 1` (Hecke recursion at `p ∤ M`, the `U_p`-eigenvalue at `p ∣ M` (R5 (ii)′ or the tree),
Mathlib's Euler factors of `E`). -/
def CoefOfPrimeAgreement : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2), g.χ = 1 →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
      (∀ p : ℕ, p.Prime → coeffN g p = ((E.LFunction p : ℤ) : ℂ)) →
      ∀ n : ℕ, 0 < n → coeffN g n = ((E.LFunction n : ℤ) : ℂ)

end ZInQ.Manuscript.PoleS12.HRankV1
