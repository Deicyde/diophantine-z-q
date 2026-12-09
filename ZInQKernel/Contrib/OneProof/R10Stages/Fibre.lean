import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreClass
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreComparison
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Class

/-!
# The fibre `t = 0` of the no-chain complex `C_∅`: class map, comparison, exactness

Manuscript `diophantine_zq.tex`, display (4.5) "in the fibre `t = 0`" (tex 3895–3925, 3912–3916)
at an address with no unused prime (tex 4150: no chain, the complex `C_∅` over `S₀(s)`).

The fibre layer of the staged presentation (`Ms2Heegner.fibPt`, `fibCochain1`, `fibCls`,
`fibCls_exact`, `fibreCochainInjective`, `torsionFromSupport_of_inputs`) re-read over the no-chain
presentation `N` (`Ms7E9.NoChainPres`): the support of the stage complex is `S₀(s)` itself (the
inclusion `S₀(s) ⊆ S₀(s)`), and there is no chain place.

* `ncSelData`, `ncFibreData` (definitions): the Selmer data of `C_∅ = cx0 N s` and its fibre
  `t = 0`; `cx0_eq` (PROVED, `rfl`);
* `ncFibPt`, `ncFibCochain1`, `ncFibCls` (definitions): the fibre of the coefficient module, the
  comparison of the fibre global complex with `E(K_{S₀})`-valued cochains and the class map;
* `ncAlphaF_reduces`, `ncFibCochain1_d_const0` (PROVED, for `h_x = 1`);
* **`ncFibreCochainInjective`**, **`ncTorsion_of_inputs`** (PROVED) and **`ncFibCls_exact`**
  (PROVED): a cocycle of the fibre global complex with zero class is a coboundary.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE cx0 hwE
  NoChainE2Inputs)
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

/-- **The Selmer data of `C_∅` at the stage `s`** (tex 3455–3498, 4142–4150): global cochains
over `G_{K,S₀(s)}`, the old local conditions, no chain place. Kind: definition. -/
abbrev ncSelData [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) :=
  suppDataS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famM0 N s s) (famConds0 N s s) (placeE N s)
    (famXE N s s) (famEUE N s s) ∅

/-- `C_∅` is the cone of its Selmer data (definitional). PROVED. -/
theorem cx0_eq [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) :
    cx0 N s = selCx (ncSelData N s) := rfl

/-- **The Selmer data of the fibre `t = 0` of `C_∅`** (tex 3912–3916): the base change along
`fib0 s : A_s → ℤ₂/2^s`. Kind: definition. -/
abbrev ncFibreData [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) : SelData (Rz s) :=
  letI := (fib0 s).toAlgebra
  SelData.bc (Rz s) (ncSelData N s)

/-- **The fibre `t = 0` of the coefficient module** `M_s → E[2^s] ⊂ E(K_{S₀(s)})`.
Kind: definition. -/
def ncFibPt (s : ℕ) [NeZero s] : famM0 N s s →+ PtS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) :=
  (torsInclS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s).toAddMonoidHom.comp
    (fibT ((Ecurve ℓ).baseChange C.K) s (N.alphaF s s))

omit [(Ecurve ℓ).IsElliptic] in
theorem ncFibPt_kill (s : ℕ) [NeZero s] (m : famM0 N s s) : (2 ^ s : ℕ) • ncFibPt N s m = 0 := by
  change (2 ^ s : ℕ) • torsInclS (Set.Subset.refl (N.S₀ s)) _ s (fibT _ s (N.alphaF s s) m) = 0
  rw [← map_nsmul, tors_kill, map_zero]

omit [(Ecurve ℓ).IsElliptic] in
theorem ncFibPt_smul (s : ℕ) [NeZero s] (a : StageRing s) (m : famM0 N s s) :
    ncFibPt N s (a • m) =
      (c0 s (ZInQ.Manuscript.RC.Limits.stageEquiv s a)).val • ncFibPt N s m := by
  change (torsInclS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s) (fibT _ s
    (N.alphaF s s) (ZInQ.Manuscript.RC.Limits.stageEquiv s a • (show Mcoef C.K (N.S₀ s) _ s
      (N.alphaF s s) from m))) = _
  rw [fibT_smul, map_nsmul]
  rfl

/-- The function `(b, c, g) ↦ b · fib(c g)`. Kind: definition. -/
def ncFibFun [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s] (b : Rz s)
    (c : (ncSelData N s).G.X 1) (g : GKS C.K (N.S₀ s)) :
    PtS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) :=
  (nu s b).val • ncFibPt N s (gval (show (globalCx (StageRing s) (GKS C.K (N.S₀ s))
    (famM0 N s s)).X 1 from c) (fun _ => g))

theorem ncFibFun_add_left [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s]
    (b b' : Rz s) (c : (ncSelData N s).G.X 1) (g : GKS C.K (N.S₀ s)) :
    ncFibFun N s (b + b') c g = ncFibFun N s b c g + ncFibFun N s b' c g := by
  unfold ncFibFun
  rw [map_add]
  exact (vsmul s _ (ncFibPt_kill N s _)).map_add _ _

theorem ncFibFun_add_right [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s]
    (b : Rz s) (c c' : (ncSelData N s).G.X 1) (g : GKS C.K (N.S₀ s)) :
    ncFibFun N s b (c + c') g = ncFibFun N s b c g + ncFibFun N s b c' g := by
  unfold ncFibFun
  rw [show (show (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 1 from c + c') =
    (show (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 1 from c) +
    (show (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 1 from c') from rfl,
    gval_add, Pi.add_apply, map_add, nsmul_add]

/-- **The comparison of the fibre global complex with `E(K_{S₀})`-valued `1`-cochains**
(tex 3912–3916): `b ⊗ c ↦ (g ↦ b · fib(c(g)))`. Kind: definition. -/
def ncFibCochain1 [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s] :
    (ncFibreData N s).G.X 1 →+
      (GKS C.K (N.S₀ s) → PtS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)) :=
  letI := (fib0 s).toAlgebra
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun c g => ncFibFun N s b c g)
      (fun c c' => funext fun g => ncFibFun_add_right N s b c c' g))
      (fun b b' => AddMonoidHom.ext fun c => funext fun g => ncFibFun_add_left N s b b' c g))
    (fun r b c => by
      funext g
      change ncFibFun N s (r • b) c g = ncFibFun N s b (r • c) g
      unfold ncFibFun
      rw [show (show (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 1 from r • c) =
        r • (show (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 1 from c) from rfl,
        gval_smul, Pi.smul_apply, ncFibPt_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        map_mul, nu_fib0, val_mul_nsmul s (ncFibPt_kill N s _), smul_comm])

theorem ncFibCochain1_tmul [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s]
    (b : Rz s) (c : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 1)
    (g : GKS C.K (N.S₀ s)) :
    letI := (fib0 s).toAlgebra
    ncFibCochain1 N s (b ⊗ₜ[StageRing s] c) g = (nu s b).val • ncFibPt N s (gval c (fun _ => g)) := by
  let _ := (fib0 s).toAlgebra
  unfold ncFibCochain1
  erw [TensorProduct.liftAddHom_tmul]
  rfl

/-- **The class map of the fibre** `cls = [·] ∘ ncFibCochain1` (tex 3912–3916).
Kind: definition. -/
def ncFibCls [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s] :
    (ncFibreData N s).G.X 1 →+
      KumH1 (GKS C.K (N.S₀ s)) (PtS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)) (2 ^ s) :=
  (QuotientAddGroup.mk' _).comp (ncFibCochain1 N s)

omit [(Ecurve ℓ).IsElliptic] in
/-- **For `h_x = 1` the character `χ_{h_x}(1 + t)^{ξ_s}` reduces to `1` at `t = 0`**
(tex 2726, 2781–2783, 3912–3916). Kind: PROVED. -/
theorem ncAlphaF_reduces (hh : F.h x = 1) (s : ℕ) [NeZero s] (g : GKS C.K (N.S₀ s)) :
    c0 s (N.alphaF s s g : Acoef s) = 1 := by
  have hq : quadChar (N.sh s) (N.hs s) (N.hs0 s) g = 1 :=
    quadChar_eq_one (N.sh s) (by rw [N.hs s, hh]) (N.hs0 s) g
  change c0 s (((intUnitsTo (Acoef s)) (quadChar (N.sh s) (N.hs s) (N.hs0 s) g) *
    N.ψf s s (N.ξ s g) : (Acoef s)ˣ) : Acoef s) = 1
  rw [hq, map_one, one_mul, N.hψf s]
  change c0 s (((onePlusT s) ^ (Multiplicative.toAdd (N.ξ s g)).val : (Acoef s)ˣ) : Acoef s) = 1
  rw [Units.val_pow_eq_pow_val, map_pow, c0_onePlusT, one_pow]

/-- **The comparison commutes with `d⁰`** where the character reduces (tex 3912–3916).
Kind: PROVED. -/
theorem ncFibCochain1_d_const0 [∀ s, DecidableEq (Places C.K (N.S₀ s))] (hh : F.h x = 1)
    (s : ℕ) [NeZero s] (m : famM0 N s s) :
    letI := (fib0 s).toAlgebra
    ncFibCochain1 N s ((ncFibreData N s).G.d 0 1 rfl ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
      (const0 m : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 0))) =
      cobHom (GKS C.K (N.S₀ s)) (PtS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)) (ncFibPt N s m) := by
  let _ := (fib0 s).toAlgebra
  funext g
  change ncFibCochain1 N s (((globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).d 0 1
    rfl).baseChange (ℤ_[2] ⧸ twoAdicStage s) ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
      (const0 m : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 0))) g = _
  rw [LinearMap.baseChange_tmul]
  erw [ncFibCochain1_tmul]
  rw [map_one, val_one_nsmul, gval_d_const0, map_sub, cobHom_apply]
  congr 1
  change (torsInclS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s) (fibT _ s
    (N.alphaF s s) (inflMap C.K (Set.Subset.refl (N.S₀ s)) g •
      (show Mcoef C.K (N.S₀ s) _ s (N.alphaF s s) from m))) = _
  rw [fibT_galois _ s _ _ (ncAlphaF_reduces N hh s _)]
  exact ptMap_smul (Set.Subset.refl (N.S₀ s)) _ g
    (torsIncl C.K (N.S₀ s) _ s (fibT _ s (N.alphaF s s) m))

/-- **The degree-one comparison is injective** (statement). Kind: definition of a `Prop`. -/
def NcFibreCochainInjective [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s] : Prop :=
  ∀ c : (ncFibreData N s).G.X 1, ncFibCochain1 N s c = 0 → c = 0

/-- **The `2^s`-torsion of `E(K_{S₀})` is the coefficient torsion** (statement).
Kind: definition of a `Prop`. -/
def NcTorsion (s : ℕ) : Prop :=
  ∀ m : PtS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K), ((2 ^ s : ℕ) : ℤ) • m = 0 →
    ∃ t : TorsT (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s,
      torsInclS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s t = m

/-- **The degree-one comparison is injective** (PROVED, the proof of
`Ms2Heegner.fibreCochainInjective` over `S₀(s)`). -/
theorem ncFibreCochainInjective [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) [NeZero s] :
    NcFibreCochainInjective N s := by
  classical
  let _ := (fib0 s).toAlgebra
  intro c hc
  obtain ⟨c₁, hc₁⟩ := exists_one_tmul s c
  have hv : ∀ y : Fin 1 → GKS C.K (N.S₀ s),
      fibT ((Ecurve ℓ).baseChange C.K) s (N.alphaF s s)
        (gval (A := StageRing s) (G := GKS C.K (N.S₀ s)) (M := famM0 N s s) c₁ y) = 0 := by
    intro y
    have h := congrFun hc (y 0)
    rw [hc₁] at h
    erw [ncFibCochain1_tmul] at h
    rw [map_one, val_one_nsmul] at h
    have hy : (fun _ : Fin 1 => y 0) = y := funext fun j => by rw [Subsingleton.elim j 0]
    rw [hy] at h
    exact Subtype.ext (ptMap_injective (Set.Subset.refl (N.S₀ s)) _ h)
  set σ : famM0 N s s → famM0 N s s := fun m =>
    if hm : ∃ m' : Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s (N.alphaF s s),
      Xa s • m' = m then hm.choose else 0 with hσ
  have hσX : ∀ y, Xa s • σ (gval (A := StageRing s) (G := GKS C.K (N.S₀ s)) (M := famM0 N s s)
      c₁ y) = gval (A := StageRing s) (G := GKS C.K (N.S₀ s)) (M := famM0 N s s) c₁ y := by
    intro y
    have hex := fibT_ker s ((Ecurve ℓ).baseChange C.K) (N.alphaF s s) _ (hv y)
    rw [hσ]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  have hcont : Continuous (fun y => σ (gval (A := StageRing s) (G := GKS C.K (N.S₀ s))
      (M := famM0 N s s) c₁ y)) :=
    (continuous_of_discreteTopology (f := σ)).comp
      ((contSubCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).el c₁).2
  set c' : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 1 :=
    (contSubCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).ofSub
      ⟨(fun y => σ (gval (A := StageRing s) (G := GKS C.K (N.S₀ s)) (M := famM0 N s s) c₁ y) :
        (Fin 1 → GKS C.K (N.S₀ s)) → famM0 N s s), hcont⟩ with hc'
  have hXc' : stageMk s PowerSeries.X • c' =
      (show (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 1 from c₁) := by
    apply gval_injective
    rw [gval_smul]
    funext y
    rw [Pi.smul_apply]
    change ZInQ.Manuscript.RC.Limits.stageEquiv s (stageMk s PowerSeries.X) • σ (gval c₁ y) =
      gval c₁ y
    rw [stageEquiv_X]
    exact hσX y
  have hXc : (stageMk s PowerSeries.X • (show (ncSelData N s).G.X 1 from c') :
      (ncSelData N s).G.X 1) = c₁ := hXc'
  rw [hc₁, ← hXc, ← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    fib0_X, zero_mul, TensorProduct.zero_tmul]
  rfl

/-- **The `2^s`-torsion of `E(K_{S₀(t+1)})` is the coefficient torsion**, from the inputs of the
stage (the primes above `2` lie in `S₀` and `E` has good reduction outside `S₀`; the proof of
`Ms2Heegner.torsionFromSupport_of_inputs` over `S₀(t + 1)`). Kind: PROVED. -/
theorem ncTorsion_of_inputs {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {N : NoChainPres C D F x G.toFamily} (t : ℕ) (I : NoChainE2Inputs N t) :
    NcTorsion N (t + 1) := by
  intro m hm
  have hm' : (2 ^ (t + 1) : ℕ) • m = 0 := by rw [← natCast_zsmul]; exact hm
  have hR : (2 ^ (t + 1) : ℕ) • WeierstrassCurve.Affine.Point.map
      (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside C.K (N.S₀ (t + 1))).val m =
      ZInQ.Contrib.CloudB3E2.DivisionPointsF.basePt ((Ecurve ℓ).baseChange C.K)
        (toAlgClosure (TauCeti.ClassFieldTheory.ringClassField
          (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder C.K 1))) 0 := by
    rw [← map_nsmul, hm', map_zero]
    exact (map_zero _).symm
  have hcond : ∀ v : HeightOneSpectrum (𝓞 C.K),
      v.asIdeal ∣ (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder C.K 1).conductor →
        v ∈ N.S₀ (t + 1) :=
    cond_primes 1 fun v hv => absurd ((Ideal.eq_top_iff_one _).2 (by exact_mod_cast hv))
      v.isPrime.ne_top
  obtain ⟨Q, hQ⟩ := ZInQ.Contrib.CloudB3E2.DivisionPointsF.exists_supportPoint_ringClassField
    ((Ecurve ℓ).baseChange C.K) (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder C.K 1) hcond
    (pow_ne_zero _ two_ne_zero)
    (fun v hv => NoChainE2Inputs.htwo (N := N) (t := t) v
      (v.isPrime.mem_of_pow_mem _ (by exact_mod_cast hv))) I.hgood 0 _ hR
  have hQt : Q ∈ AddSubgroup.torsionBy
      (((Ecurve ℓ).baseChange C.K).baseChange (KS C.K (N.S₀ (t + 1)))).toAffine.Point
      ((2 ^ (t + 1) : ℕ) : ℤ) := by
    refine AddSubgroup.torsionBy.nsmul_iff.2 (WeierstrassCurve.Affine.Point.map_injective
      (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside C.K (N.S₀ (t + 1))).val ?_)
    rw [map_nsmul, hQ, map_zero, ← map_nsmul, hm', map_zero]
  refine ⟨⟨Q, hQt⟩, WeierstrassCurve.Affine.Point.map_injective
    (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
    (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside C.K (N.S₀ (t + 1))).val ?_⟩
  rw [torsInclS_apply, map_ptMap]
  exact hQ

/-- **`hexact` for the no-chain class map** (tex 3917–3918): a cocycle of the fibre global complex
with zero class is a coboundary. Kind: PROVED (from the comparison). -/
theorem ncFibCls_exact [∀ s, DecidableEq (Places C.K (N.S₀ s))] (hh : F.h x = 1) (s : ℕ)
    [NeZero s] (hT : NcTorsion N s) (c : (ncFibreData N s).G.X 1)
    (_hc : (ncFibreData N s).G.d 1 2 rfl c = 0) (h0 : ncFibCls N s c = 0) :
    ∃ g : (ncFibreData N s).G.X 0, (ncFibreData N s).G.d 0 1 rfl g = c := by
  let _ := (fib0 s).toAlgebra
  obtain ⟨m, hm, hmc⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  obtain ⟨t, rfl⟩ := hT m hm
  set y : famM0 N s s := (CoefMod.equiv (Acoef s) (N.alphaF s s) _ ((1 : Acoef s) ⊗ₜ t) :
    Mcoef C.K (N.S₀ s) _ s (N.alphaF s s))
  have hy : ncFibPt N s y = torsInclS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s t := by
    change torsInclS (Set.Subset.refl (N.S₀ s)) _ s (fibT _ s (N.alphaF s s)
      (CoefMod.equiv (Acoef s) (N.alphaF s s) _ ((1 : Acoef s) ⊗ₜ t))) = _
    rw [fibT_tmul, map_one, val_one_nsmul]
  refine ⟨(1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
    (const0 y : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 0), ?_⟩
  have hd := ncFibCochain1_d_const0 N hh s y
  rw [hy] at hd
  have key : ncFibCochain1 N s (c - (ncFibreData N s).G.d 0 1 rfl
      ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
        (const0 y : (globalCx (StageRing s) (GKS C.K (N.S₀ s)) (famM0 N s s)).X 0))) = 0 := by
    rw [map_sub, hd]
    exact sub_eq_zero.2 hmc.symm
  exact (sub_eq_zero.1 (ncFibreCochainInjective N s _ key)).symm

end ZInQ.Contrib.OneProof.R10Stages
