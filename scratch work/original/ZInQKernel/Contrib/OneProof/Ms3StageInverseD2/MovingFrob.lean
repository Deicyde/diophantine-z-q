import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.SwitchStage
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.FrobBaseChange
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate17Actual
import ZInQKernel.Contrib.RC53Assist.NoetherianInjective.GenuineInjective

/-!
# si · D2: the Frobenius data of the moving-prime switch

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5340–5353), tex 4176–4184, 4209–4213: at the moving
prime `r` (split in `K`, places `w`, `w̄ = κ w` outside the old support `S`), the coefficient
module of the central fibre is `M₀ = k ⊗ E(K_S)[2^s]`, untwisted (`h_x = 1`, `t = 0`), and the
Frobenius at `w` and at `w̄` has the matrix of `E` at `r`, reduced to `k`.

* `movM`: `M₀ = CoefMod k 1 (Lev C.K S E_K s)` (main's `CoefMod`, trivial character);
* **`movFr`**: the named Frobenius matrix `(frobMatStage C r s).map φ` along a ring map
  `φ : StageRing s →+* k`; the points are `z = zi = 1`, the residue cardinality is `q = r`;
* `exists_movBases`: bases of `M₀` at `w` and at `w̄` in which the Frobenius is `movFr` (main's
  `exists_frobMatrixAt_at` at both places, base-changed along `φ` by the clrIn lane's
  `frobMatrixAt_baseChange`);
* **`movingSwitch_retract_frob`**: the quotient of the moving-prime switch retracts onto
  `twoSingCx movFr r 1 1` (inputs `MilneADT_I_2_8`, `IwasawaGenerators`);
* **`movFr_trace`**, **`movFr_det`**: `tr movFr = φ(a_r)` (from the counted `FrobeniusTrace` and
  good reduction at `r`, main's `trace_det_frobMat`) and `det movFr = r` (main's `det_frobMat`).

The differential of `twoSingCx movFr r 1 1` in degree `1 → 2` is main's `twoSingD12_eq` /
`twoSing_matrix`: multiplication by `twoPlaceBlock movFr r 1 1 = diag(movFr − r, movFr − r)`.

Data hypotheses (to be discharged at the headline by the consumer): `r` prime, `r ≠ 2`,
`FrobQFixes C r`, `SplitPair Cc.κ r w w̄` for an `ActualConj Cc` on `S`, `GoodAt E r` (trace only).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseD2

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (CoefMod ActualConj newPlace InflMod)
open ZInQ.Manuscript.RC.LambdaCoef (Lev HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Limits (SplitInclusion MilneADT_I_2_8 GRetract)
open ZInQ.Manuscript.RC.Local (twoSingCx IwasawaGenerators)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr (baseChangeBasis frobMatrixAt_baseChange)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (C : TateCoef (Ecurve ℓ))
  {S S' : Set (HeightOneSpectrum (𝓞 C.K))}
  [HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K)]
  (s : ℕ) (k : Type) [CommRing k]

variable (S) in
/-- **The coefficient module at the moving prime**: `k ⊗ E(K_S)[2^s]` with the untwisted
action (main's `CoefMod` at the trivial character). Kind: definition. -/
abbrev movM : Type :=
  CoefMod k (1 : GKS C.K S →* kˣ) (Lev C.K S ((Ecurve ℓ).baseChange C.K) s)

variable {k} (φ : StageRing s →+* k)

/-- **The Frobenius matrix at the moving prime `r`** (named data): the stage image of the
leaf's matrix `frobMat C r`, mapped along `φ`. Kind: definition. -/
def movFr (r : ℕ) : Matrix (Fin 2) (Fin 2) k := (frobMatStage C r s).map φ

/-- **Bases at `w` and `w̄` with the Frobenius matrix `movFr`** (tex 4176–4184): main's
`exists_frobMatrixAt_at` at both places of the split prime `r` (the second through
`SplitPair.symm`), base-changed along `φ`. Kind: PROVED. -/
theorem exists_movBases (Cc : ActualConj C.K S) {r : ℕ} (hr : r.Prime) (hfix : FrobQFixes C r)
    {w wb : NewPlaces C.K S S'} (hpl : SplitPair Cc.κ r w.1 wb.1) :
    ∃ e₁ e₂ : k ⊗[ℤ] Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃ₗ[k] (Fin 2 → k),
      FrobMatrixAt e₁ w (movFr C s φ r) ∧ FrobMatrixAt e₂ wb (movFr C s φ r) := by
  obtain ⟨e₁, he₁⟩ := exists_frobMatrixAt_at C Cc hr hfix hpl s
  obtain ⟨e₂, he₂⟩ := exists_frobMatrixAt_at C Cc hr hfix (hpl.symm (actualConj_kappa_kappa Cc)) s
  exact ⟨baseChangeBasis φ e₁, baseChangeBasis φ e₂,
    fun x => frobMatrixAt_baseChange φ e₁ _ _ he₁ x,
    fun x => frobMatrixAt_baseChange φ e₂ _ _ he₂ x⟩

omit [(Ecurve ℓ).IsElliptic] [HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K)] in
/-- **The Frobenius of the untwisted module in a Frobenius basis** is `1 • F`
(main's `coefMod_smul_toLin'` at the trivial character). Kind: PROVED. -/
theorem movM_frob {w : NewPlaces C.K S S'} {F : Matrix (Fin 2) (Fin 2) k}
    {e : k ⊗[ℤ] Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃ₗ[k] (Fin 2 → k)}
    (he : FrobMatrixAt e w F) (v : movM C S s k) :
    e (urFrobElt C.K w • v) = Matrix.toLin' ((1 : k) • F) (e v) := by
  have h := coefMod_smul_toLin' (1 : GKS C.K S →* kˣ) e (urFrobElt C.K w) F he v
  rw [MonoidHom.one_apply, Units.val_one] at h
  exact h

omit [(Ecurve ℓ).IsElliptic] [HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K)] in
/-- The trivial character has open kernel. Kind: PROVED. -/
theorem isOpenKer_one : ZInQ.Manuscript.RC.CoefModules.IsOpenKer (1 : GKS C.K S →* kˣ) :=
  ⟨by rw [MonoidHom.ker_one]; exact isOpen_univ⟩

attribute [local instance] isOpenKer_one

include φ in
/-- **The coefficient module at the moving prime is free** over `k`: the base change along `φ`
of main's stage basis of `StageRing s ⊗ E(K_S)[2^s]`. Kind: PROVED. -/
theorem movM_free : Module.Free k (movM C S s k) :=
  Module.Free.of_equiv (show (Fin 2 → k) ≃ₗ[k] movM C S s k from
    (baseChangeBasis φ (stageBasis (tateBasisAt C S) s)).symm)

/-- **The moving-prime switch retracts onto the two singular disks with the Frobenius data of
`E` at `r`** (tex 5340–5353, 4176–4184): the quotient of the switch (unramified to full at the
two places `w`, `w̄ = κ w` above the split prime `r`) is a `GRetract` of
`twoSingCx movFr r 1 1`. PROVED from `movingSwitch_retract` and `exists_movBases`; the inputs are
`MilneADT_I_2_8` and `IwasawaGenerators` (counted headline inputs); `GenuineCochainsInjective` is
discharged by main's proved `genuineCochainsInjective_proved`. -/
theorem movingSwitch_retract_frob [TopologicalSpace k] [DiscreteTopology k] [Finite k]
    [IsNoetherianRing k] [Module.Injective k k] [Module.Free k (movM C S s k)] (hS : S ⊆ S')
    (w wb : Places C.K S') (hw : w.1 ∉ S) (hwb : wb.1 ∉ S)
    (Δ : LocalConditions k (GKS C.K S') (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S' v.1) (InflMod hS (movM C S s k)))
    [DecidableEq (Places C.K S)] (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (Cc : ActualConj C.K S) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hfix : FrobQFixes C r)
    (hpl : SplitPair Cc.κ r w.1 wb.1) :
    Nonempty (GRetract (movSw hS k (movM C S s k) w wb hw hwb Δ).quotientCx
      (twoSingCx (movFr C s φ r) r 1 1)) := by
  obtain ⟨e₁, e₂, he₁, he₂⟩ :=
    exists_movBases C s φ Cc hr hfix (w := newPlace w hw) (wb := newPlace wb hwb) hpl
  exact movingSwitch_retract hS k (movM C S s k) w wb hw hwb Δ h28 hI
    ZInQ.Manuscript.RC.Local.genuineCochainsInjective_proved
    (exists_two_pow_smul_inflMod hS ((Ecurve ℓ).baseChange C.K) s (1 : GKS C.K S →* kˣ))
    r (hr.odd_of_ne_two hr2) hpl.card.symm hpl.card'.symm (movFr C s φ r) 1 1
    e₁ (movM_frob C s he₁) e₂ (movM_frob C s he₂)

omit [HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K)] in
/-- **The trace of the moving Frobenius is `a_r`** (tex 4209–4213): from the counted
`FrobeniusTrace` and good reduction at `r` (main's `trace_det_frobMat`). Kind: PROVED. -/
theorem movFr_trace (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ)) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) r) :
    (movFr C s φ r).trace = φ (stageC s ((apE ℓ r : ℤ) : ℤ_[2])) := by
  have h := (trace_det_frobMat C hT hr hr2 hgood).1
  simp only [movFr, frobMatStage, stageC, Matrix.trace, Matrix.diag, Matrix.map_apply,
    RingHom.comp_apply] at h ⊢
  rw [← h, map_sum, map_sum, map_sum]

omit [HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K)] in
/-- **The determinant of the moving Frobenius is `r`** (main's `det_frobMat`; no further input).
Kind: PROVED. -/
theorem movFr_det {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : (movFr C s φ r).det = (r : k) := by
  have h := det_frobMat C hr hr2
  have e1 : (movFr C s φ r).det = φ (stageMk s (PowerSeries.C (frobMat C r).det)) := by
    rw [movFr, frobMatStage, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
  rw [e1, h, map_natCast, map_natCast, map_natCast]

end ZInQ.Contrib.OneProof.Ms3StageInverseD2
