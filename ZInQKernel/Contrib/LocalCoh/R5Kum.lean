import ZInQKernel.Contrib.LocalCoh.R5V
import ZInQKernel.Contrib.LocalCoh.R4Main

/-!
# R5 at `M_i`: the Kummer condition in coordinates (lane C)

* `locH1AddEquiv_homologyπ` (PROVED): R1 in degree one on the class of a cycle.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open CategoryTheory NumberField IsDedekindDomain TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)

section Pi

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α]
  (v : Places K S)

/-- The `ℕ`-indexed `1`-cycle of a `1`-cycle of the extension by zero. -/
abbrev natC1 (c : (natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.cycles 1) :
    (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v)).cycles 1 :=
  (ZInQ.Contrib.CloudB3RC53.GenuineInst.natCyc1 _).hom c

theorem iCycles_natC1
    (c : (natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.cycles 1) :
    ((contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v)).iCycles 1).hom (natC1 W i α v c) =
      ((natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.iCycles 1).hom c :=
  congrArg (fun f => ModuleCat.Hom.hom f c)
    (ZInQ.Contrib.CloudB3RC53.GenuineInst.natCyc1_i
      (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v)))

/-- **R1 on the class of a cycle**: `locH1AddEquiv [c]` is the class of `g ↦ c(g)`. PROVED. -/
theorem locH1AddEquiv_homologyπ
    (c : (natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.cycles 1) :
    locH1AddEquiv W i α v
        (((natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.homologyπ 1).hom c) =
      H1pi (Gloc K v.1) (LocMod W i α v)
        ⟨_, mem_Z1_of_cycles (natC1 W i α v c)⟩ := by
  have h1 : (ZInQ.Contrib.CloudB3RC53.GenuineInst.natH1Iso
        (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).hom.hom
        (((natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.homologyπ 1).hom c) =
      ((contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v)).homologyπ 1).hom
        (natC1 W i α v c) :=
    congrArg (fun f => ModuleCat.Hom.hom f c)
      (ZInQ.Contrib.CloudB3RC53.GenuineInst.π_natH1Iso_hom
        (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v)))
  change contH1AddEquiv (Acoef i) (Gloc K v.1) (LocMod W i α v)
    ((ZInQ.Contrib.CloudB3RC53.GenuineInst.natH1Iso _).hom.hom _) = _
  rw [h1, contH1AddEquiv_homologyπ]

/-- The values of the cocycle of `locH1AddEquiv_homologyπ`. -/
theorem natC1_apply
    (c : (natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.cycles 1)
    (g : Gloc K v.1) :
    asFun (Acoef i) (Gloc K v.1) (LocMod W i α v)
        ((contSubCx (Acoef i) (Gloc K v.1) (LocMod W i α v)).el
          (((contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v)).iCycles 1).hom
            (natC1 W i α v c)) :
          (groupCohomology.inhomogeneousCochains
            (rep (Acoef i) (Gloc K v.1) (LocMod W i α v))).X 1) (fun _ => g) =
      cfun (((natCx (contCochains (Acoef i) (Gloc K v.1) (LocMod W i α v))).toCC.iCycles 1).hom c :
        contCochain (Acoef i) (Gloc K v.1) (LocMod W i α v) 1) (fun _ => g) := by
  rw [iCycles_natC1]

end Pi

section KumCycle

open ZInQ.Manuscript.RC.KummerMaps

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {B : WeierstrassCurve F} [B.IsElliptic]
  {m : ℕ} [NeZero m] (k : Type) [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  (ι : TorsAlg F B m →+ M)
  (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)

/-- **The Kummer class with coefficients in `M` is the class of the cycle `ι ∘ κ_P`.** PROVED. -/
theorem exists_cycle_kummerMapIn (P : B.toAffine.Point) :
    ∃ c : (natCx (contCochains k (Field.absoluteGaloisGroup F) M)).toCC.cycles 1,
      ((natCx (contCochains k (Field.absoluteGaloisGroup F) M)).toCC.iCycles 1).hom c =
        kummerCocycleIn ι 1 P ∧
      kummerMapIn k ι hι P =
        ((natCx (contCochains k (Field.absoluteGaloisGroup F) M)).toCC.homologyπ 1).hom c := by
  obtain ⟨c, hc1, hc2⟩ := cocycleCondition_homologyMap_inv_mk (kummerZ' k ι)
    (kummerZ'_cocycle k ι hι) (kummerEltIn k ι hι P)
  exact ⟨c, hc1, hc2⟩

end KumCycle

end ZInQ.Contrib.LocalCoh
