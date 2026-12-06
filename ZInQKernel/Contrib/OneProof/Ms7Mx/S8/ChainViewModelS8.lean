import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainView
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.BaseZeroS8

/-!
# Base zero at the chain view (Lemma 8.11 at class level, chain addresses)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with the retained
boundary (4.5) (tex 3895–3968), on the limit model of `C_∅` at the address `0` (tex 4391–4451), at an
address with an unused prime. Field for field `SlotView.BaseZeroViewModel` (the no-chain view), on a
`ChainView`: the base complex is `baseCx V.model hU V.f V.ps.length V.hs` (the view's own `hs`), and the
coordinate is read through `ChainView.uPrim_eq_uprim`.

* **`BaseZeroChainViewModel V`** (data); `central_eq`, `exists_regular`, `nonempty_text` (PROVED);
* **`textAnchor_of_chainViewModel`** (PROVED): the S8 base-zero text at a chain address.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt)
open ZInQ.Manuscript.RC.Limits (stageIdeal ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.MsProp96 (fcMap kmCoord_congr')
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (uprimAt)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open Classical

/-- The prime `(t)` of `Λ`. -/
local notation "tP" => Ideal.span {(PowerSeries.X : Lambda)}

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The base-zero model at the chain view of the address `0`** (tex 4330–4376, 3895–3968,
4391–4451): as `SlotView.BaseZeroViewModel`, on the chain view's stage matrices. Definition (data). -/
structure BaseZeroChainViewModel {D : RCData ℓ} {F : Family} (C : TateCoef (Ecurve ℓ))
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : ChainView C D F 0 U hU) : Type 1 where
  /-- the conductor-one Heegner point over the coefficient field -/
  P : (curveOver ℓ C.K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (D.kfin : ℚ) C.K P
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)
  /-- the central comparison of the central fibre with `K₀` (Lemma 8.8) -/
  central : CentralKummerDims (fourMap rhoT (baseCx V.model hU V.f V.ps.length V.hs))
    (kummerK0 ‹_› C.K S hFull)
  /-- the degree-one central comparison `ι` (tex 3952–3966) -/
  iota : kummerH1Q ‹_› C.K S hFull →ₗ[ℚ_[2]] (cD1 V.m0 V.m1 0 → ℚ_[2])
  /-- its values are central cycles -/
  hcyc : ∀ x, (fourMap rhoT (baseCx V.model hU V.f V.ps.length V.hs)).d1 *ᵥ iota x = 0
  /-- it is injective into the central cohomology -/
  hiota : ∀ x, (∃ w, iota x = (fourMap rhoT (baseCx V.model hU V.f V.ps.length V.hs)).d0 *ᵥ w) →
    x = 0
  /-- the retained boundaries (4.5) on the view's stage matrices -/
  stages : PackageStages45 V.model U P
  /-- the limit Kummer coordinates of `P` represent `ι(c_K(P))` up to a central boundary -/
  hkappa : ∃ w : Fin V.m0 → ℚ_[2], toQ (ulimVec U stages.jay) =
    iota (ratKummer ‹_› C.K S hFull hdiv P) +
      (fourMap rhoT (baseCx V.model hU V.f V.ps.length V.hs)).d0 *ᵥ w

namespace BaseZeroChainViewModel

variable {D : RCData ℓ} {F : Family} {C : TateCoef (Ecurve ℓ)} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {V : ChainView C D F 0 U hU} (M : BaseZeroChainViewModel C V)

/-- **"The boundary (4.5) gives `z₀ = i(LmP)`"** (tex 3968), as
`BaseZeroViewModel.central_eq`. PROVED. -/
theorem central_eq : ∃ w : Fin V.m0 → ℚ_[2],
    (fun a => rhoT (baseZ V.model U a)) =
      ((M.stages.L : ℚ_[2]) * (M.stages.mu : ℚ_[2])) •
          M.iota (ratKummer ‹_› C.K M.S M.hFull M.hdiv M.P) +
        (fourMap rhoT (baseCx V.model hU V.f V.ps.length V.hs)).d0 *ᵥ w := by
  obtain ⟨w, hw⟩ := M.hkappa
  set lm : ℚ_[2] := (M.stages.L : ℚ_[2]) * (M.stages.mu : ℚ_[2])
  refine ⟨lm • w + toQ (ulimVec U M.stages.vv), ?_⟩
  rw [centralCycle_eq, M.stages.limit_identity_rat hU,
    ← centralD0_eq V.model hU V.f V.ps.length V.hs, hw, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_add, add_assoc]

/-- **Regularity at `(t)`** (tex 4353–4369), as `BaseZeroViewModel.exists_regular`: `u_{prim,0}` is
the `t`-expansion of some `a ∈ Λ_(t)` with `ρ(a) = L · μ(P)`. PROVED. -/
theorem exists_regular :
    ∃ a : LambdaT, IsTExpansion (ιF a) (D.uPrim F 0) ∧
      ∃ (μ : kummerH1Q ‹_› C.K M.S M.hFull →ₗ[ℚ_[2]] ℚ_[2]) (L : ℤ), L ≠ 0 ∧
        rhoT a = (L : ℚ_[2]) * μ (ratKummer ‹_› C.K M.S M.hFull M.hdiv M.P) := by
  classical
  obtain ⟨lamT, hr⟩ := V.start.hrep tP height_span_X span_X_ne_span_two
  have hlamT : lamT ᵥ* (baseCx V.model hU V.f V.ps.length V.hs).d1 = 0 := hr.1
  obtain ⟨a, ha, φ, hφ0, hφ⟩ := fourTerm_baseZero_core (F := FractionRing Lambda) rhoT
    rhoT_maximalIdeal rhoT_surjective (baseCx V.model hU V.f V.ps.length V.hs)
    (centralRanks_of_kummer M.central) (baseZ_cycle V.model hU V.f V.ps.length V.hs) hlamT
    (σV V.m0 V.m1 V.m2)
  refine ⟨a, ?_, ?_⟩
  · have h := V.uPrim_isTExpansion
    rw [V.uPrim_eq_uprim (V.start.exists_genRep tP height_span_X span_X_ne_span_two),
      ← V.start.uprim_eq_rep _ tP hr] at h
    convert h using 1
    rw [← ha]
    unfold uprimAt
    apply kmCoord_congr'
    · apply ZInQ.Manuscript.RC.Wiring.fourCx_eq_of <;>
        · ext i j
          exact algebraMap_lambdaT_lambda _
    · ext i
      simp only [Function.comp_apply, baseZ, V.hz]
      exact algebraMap_lambdaT_lambda _
    · ext i
      exact ιF_eq_toFracAt (lamT i)
  · obtain ⟨w, hw⟩ := M.central_eq
    refine ⟨(M.stages.mu : ℚ_[2]) • (φ ∘ₗ M.iota), M.stages.L, M.stages.hL, ?_⟩
    rw [hφ, hw, map_add, hφ0, add_zero, map_smul, smul_eq_mul, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    ring

/-- **The current core from the chain view's model**, as `BaseZeroViewModel.nonempty_text`: the
one-dimensional model `[A --0--> A]` with retained cycle the regular coordinate `a`. PROVED. -/
theorem nonempty_text (hSel : SelmerCorankOneOverK ℓ D.kfin) :
    Nonempty (BaseZeroCoreText D F M.P) := by
  classical
  obtain ⟨a, ha, μ, L, hL, hρ⟩ := M.exists_regular
  let κ1 : (curveOver ℓ C.K).toAffine.Point →+ (Fin (0 + 1) → ℚ_[2]) :=
    AddMonoidHom.mk' (fun Q _ => μ (ratKummer ‹_› C.K M.S M.hFull M.hdiv Q)) fun Q Q' => by
      funext i; simp
  have hlim : Nonempty (InnerLimit45Base M.P (0 + 1) (fun _ => rhoT a)) :=
    nonempty_innerLimit45Base_iff.mpr ⟨κ1, L, hL, by
      funext i
      simp [κ1, hρ]⟩
  exact ⟨{
    m := 0
    Dm := 0
    central := (centralSelmerComparison_of_selmer hSel).some
    z := fun _ => a
    hz := by simp
    CU := BaseZeroLam.exCU
    C' := BaseZeroLam.exCU
    C := BaseZeroLam.exCU
    e1 := BaseZeroLam.exE 1
    e2 := BaseZeroLam.exE 2
    hd := BaseZeroLam.exHd
    pd1 := BaseZeroLam.exPd 1 2
    pd2 := BaseZeroLam.exPd 2 1
    ε := 1
    hL1 := BaseZeroLam.exHL1
    ψ := CategoryTheory.CategoryStruct.id BaseZeroLam.exCU
    cz := (1 : LambdaT)
    hcz := BaseZeroLam.exCz
    uprim := ιF a
    hu := by
      rw [BaseZeroLam.exRow]
      unfold Central.IsClassFunctionalCoord
      ext i k
      obtain rfl : i = k := Subsingleton.elim i k
      simp [vecMulVec_apply, adjugate_fin_one]
    limit := hlim.some
    hprimId := ha }⟩

end BaseZeroChainViewModel

/-- **The S8 base-zero text at a chain address from a chain-view model** (the reader): a model whose
point is the anchor's base point gives `BaseZeroTextAnchorS8`. PROVED. -/
theorem textAnchor_of_chainViewModel {D : RCData ℓ} {F : Family} {C : TateCoef (Ecurve ℓ)}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {V : ChainView C D F 0 U hU}
    (M : BaseZeroChainViewModel C V) (hSel : SelmerCorankOneOverK ℓ D.kfin)
    {cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ)}
    {emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    {Dh : ZInQ.Manuscript.RC.PrintsArith.HeegnerPointData (Ecurve ℓ)}
    (hA : ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ Dh)
    (hP : M.P = anchorBasePoint hA) : BaseZeroTextAnchorS8 D F cp emb κ :=
  ⟨Dh, hA, hP ▸ M.heegner, hP ▸ M.nonempty_text hSel⟩

end ZInQ.Contrib.OneProof.Ms7Mx.S8
