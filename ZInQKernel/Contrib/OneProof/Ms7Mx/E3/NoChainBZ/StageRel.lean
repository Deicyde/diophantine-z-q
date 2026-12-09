import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.XSide
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.KappaClass
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeFromHE

/-!
# Rank 10: the stage relation of a cone map factoring through the Kummer comparison

A stage map `f : M_K ⊗ ℤ₂/2^s → Y` that factors as `blockG ≫ (kummerModelHom ⊗ ℤ₂/2^s) ≫ T` sends the
reduction of a model cycle `κ` with `kummerModelHom κ = x + d b` to `T(1 ⊗ x)` plus the `Y`-boundary
of `T(1 ⊗ b)`: `fk1_of_factor`. With `T(1 ⊗ x)` the stage Kummer cycle `J_s`, this is the stagewise
compatibility `J_s ≡ f₁ κ̄` that `ulimVec_eq_of_stages` turns into the limit relation of `hkappa`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open CategoryTheory Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Manuscript.RC.CalPoint

/-- The reduction of an integral vector is `1 ⊗ v` under the scalar base-change equivalence. -/
theorem piScalarRight_symm_algebraMap {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → A) :
    (TensorProduct.piScalarRight A B B ι).symm (fun i => algebraMap A B (v i)) =
      (1 : B) ⊗ₜ[A] v := by
  rw [LinearEquiv.symm_apply_eq, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  funext i
  rw [Algebra.smul_def, mul_one]

/-- The reduction of an integral vector is `1 ⊗ v` under the block base-change equivalence. -/
theorem blockEquiv_one_algebraMap {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (D : BlockComplex A) (v : Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → A) :
    blockEquiv B D 1 (fun i => algebraMap A B (v i)) = (1 : B) ⊗ₜ[A] v :=
  piScalarRight_symm_algebraMap v

/-- The degree-1 component of a cochain map into a block complex, as a coordinate vector. -/
def degVec1 {s : ℕ} {Y : BlockComplex (Rz s)} {Z : CochainComplex (ModuleCat (Rz s)) ℤ}
    (T : Z ⟶ Y.toGCx.toCC) (z : Z.X 1) : Fin Y.m0 ⊕ Unit ⊕ Fin Y.m1 → Rz s :=
  (T.f 1).hom z

/-- The degree-0 component of a cochain map into a block complex, as a coordinate vector. -/
def degVec0 {s : ℕ} {Y : BlockComplex (Rz s)} {Z : CochainComplex (ModuleCat (Rz s)) ℤ}
    (T : Z ⟶ Y.toGCx.toCC) (z : Z.X 0) : Fin Y.m0 → Rz s :=
  (T.f 0).hom z

/-- The reduction modulo `2^s` of an integral degree-1 vector of a block complex. -/
def redVec (s : ℕ) {D : BlockComplex ℤ_[2]} (κ : Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → ℤ_[2]) :
    ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre.I1 (bcBlock (algebraMap ℤ_[2] (Rz s)) D) → Rz s :=
  fun j => algebraMap ℤ_[2] (Rz s) (κ j)

/-- `y ↦ 1 ⊗ y` in degree one, typed on the cochain complexes. -/
def oneT1 (s : ℕ) {X : GCx ℤ_[2]} (y : X.toCC.X 1) : (bcCx (Rz s) X).toCC.X 1 :=
  (1 : Rz s) ⊗ₜ[ℤ_[2]] (show X.X 1 from y)

/-- `y ↦ 1 ⊗ y` in degree zero, typed on the cochain complexes. -/
def oneT0 (s : ℕ) {X : GCx ℤ_[2]} (y : X.toCC.X 0) : (bcCx (Rz s) X).toCC.X 0 :=
  (1 : Rz s) ⊗ₜ[ℤ_[2]] (show X.X 0 from y)

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull) (s : ℕ)

/-- **The stage relation of a factored cone map.** -/
theorem fk1_of_factor {Y : BlockComplex (Rz s)}
    (f : GHom (bcBlock (algebraMap ℤ_[2] (Rz s))
      (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).toGCx Y.toGCx)
    (T : (bcCx (Rz s) (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData S W hFull))).toCC ⟶ Y.toGCx.toCC)
    (hf : GHom.toCC f = GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)) ≫
      GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) ≫ T)
    {P : W.toAffine.Point} {Rt : ℕ → (W.baseChange (KS K S)).toAffine.Point}
    (hR : IsGlobalDivTower W P Rt)
    (κ : Fin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).m0 ⊕ Unit ⊕
      Fin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).m1 → ℤ_[2])
    (b : (CK S W hFull).X 0)
    (hb : ((CK S W hFull).d 0 1).hom b =
        ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom κ - kx hR) :
    ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre.fk f 1 (redVec s κ) =
      degVec1 T (oneT1 s (kx hR)) + Y.d0 *ᵥ degVec0 T (oneT0 s b) := by
  have hbl : ((GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP))).f 1).hom
      (redVec s κ) = (1 : Rz s) ⊗ₜ[ℤ_[2]] κ :=
    blockEquiv_one_algebraMap _ κ
  have hbc : ((GHom.toCC (bcHom (Rz s)
      (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP))).f 1).hom ((1 : Rz s) ⊗ₜ[ℤ_[2]] κ) =
      (1 : Rz s) ⊗ₜ[ℤ_[2]] (((GHom.toCC
        (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom κ) := by
    change (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1 1 rfl _ = _
    exact (ZInQ.Contrib.OneProof.MsHeegnerStages.bcHom_f (Rz s) _ 1 _).trans
      (LinearMap.baseChange_tmul _ _ _)
  have hx : ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom κ =
      kx hR + ((CK S W hFull).d 0 1).hom b := by
    rw [hb, add_sub_cancel]
  have hd : (1 : Rz s) ⊗ₜ[ℤ_[2]] ((CK S W hFull).d 0 1).hom b =
      ((bcCx (Rz s) (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
        (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData S W hFull))).toCC.d 0 1).hom
        ((1 : Rz s) ⊗ₜ[ℤ_[2]] b) := by
    refine (congrArg _ (GCx.toCC_d_hom (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData S W hFull)) 0 1 rfl b)).trans ?_
    refine Eq.trans ?_ (GCx.toCC_d_hom (bcCx (Rz s) (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData S W hFull))) 0 1 rfl
      ((1 : Rz s) ⊗ₜ[ℤ_[2]] b)).symm
    exact ((ZInQ.Contrib.OneProof.MsHeegnerStages.bcCx_d (Rz s) _ 0 1 rfl _).trans
      (LinearMap.baseChange_tmul _ _ _)).symm
  have hcomm := congrArg (fun g => g.hom ((1 : Rz s) ⊗ₜ[ℤ_[2]] b)) (T.comm 0 1)
  simp only [ModuleCat.hom_comp] at hcomm
  have h1 : ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre.fk f 1
      (redVec s κ) =
      (T.f 1).hom (((GHom.toCC (bcHom (Rz s)
        (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP))).f 1).hom
        (((GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP))).f 1).hom
          (redVec s κ))) := by
    change ((GHom.toCC f).f 1).hom _ = _
    rw [hf]
    rfl
  refine h1.trans ((congrArg (fun z => (T.f 1).hom (((GHom.toCC (bcHom (Rz s)
    (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP))).f 1).hom z)) hbl).trans ?_)
  refine (congrArg (T.f 1).hom hbc).trans ?_
  refine (congrArg (fun z => (T.f 1).hom ((1 : Rz s) ⊗ₜ[ℤ_[2]] z)) hx).trans ?_
  refine (congrArg (T.f 1).hom (TensorProduct.tmul_add _ _ _)).trans ?_
  refine (map_add _ _ _).trans (congrArg _ ?_)
  exact (congrArg (T.f 1).hom hd).trans hcomm.symm

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
