import ZInQKernel.Contrib.OneProof.Ms7E3.Construction
import ZInQKernel.Contrib.OneProof.Ms2Retained.FamFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RelaxedCount

/-!
# (R2) The genuine homotopy family source, padded by external unit disks

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451; the retained
family model, tex 4444–4448) and Lemma 9.7 (tex 5394–5420: "Add to `C'` the same unit disks
`E_R`").

The tree's retained family sources need either the full-condition budget `hbud`
(`Ms3Gap_familyBudget`, not a statement of the manuscript) or internal disk supplies of a strict
retract (`Ms3Gap_diskSupply`). Neither is needed here. The homotopy source keeps the actual family
stage complexes `famCxU P s … ∅` and adds the unit disks EXTERNALLY, as a homotopy model
(`Padding.concretePaddedModel`), which is what the manuscript does.

* `ix1Equiv`, `ix2Equiv` (definitions): the coordinate shapes from the padded ranks
  (`r₀ + 1 + |N|` disks; the Euler characteristic gives the degree-two count);
* **`exists_homotopySource_famCxU`** (PROVED from the prints `pr`, the pinned support and
  `k < 0`): a homotopy family source whose stage complexes are the family stage complexes at the
  support `∅`, with the given cycles and closed functionals, the genuine-source pin
  `E3Gap_genuineStageSource`, and a `U`-large retained set.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Retained
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famCxU SquaresFixedAbove2N)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7E3

/-- The degree-one coordinate shape from `r₁ + k` coordinates, `k = r₀ + 1 + |N|`. -/
def ix1Equiv (r0 r1 : ℕ) (N : Type) [Fintype N] :
    Fin r1 ⊕ Fin (r0 + 1 + Fintype.card N) ≃ Ix1 r0 r1 N :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum]; omega)

/-- The degree-two coordinate shape from `r₂ + k` coordinates, given `r₁ + r₃ = r₀ + r₂`. -/
def ix2Equiv (r0 r1 r2 r3 : ℕ) (N : Type) [Fintype N] (he : r1 + r3 = r0 + r2) :
    Fin r2 ⊕ Fin (r0 + 1 + Fintype.card N) ≃ Ix2 r1 r3 N :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum]; omega)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (P : StagedPresentation C D F x Ψ)
  (sq : ∀ i, F.Q → CoefModules.KS C.K (P.S₀ i))
  (hsq : ∀ i (q : F.Q), sq i q ^ 2 =
    algebraMap C.K (CoefModules.KS C.K (P.S₀ i)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ i (q : F.Q), sq i q ≠ 0) (hfix : ∀ i, SquaresFixedAbove2N P i (sq i))
  [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The genuine homotopy family source at a support `T`**, padded externally by unit disks
(tex 4391–4451, 5394–5420), given the Euler characteristic `heul` of the address complexes at
`T`. PROVED from the prints, the pinned support and `k < 0`; no budget and no internal disk
supply. -/
theorem exists_homotopySource_famCxU_at (pr : RIPrints) [Finite P.ι]
    (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) (T : Finset P.ι)
    (heul : ∀ s, resRk (fun s => stagedCx P s T) s 0 + resRk (fun s => stagedCx P s T) s 2 =
      resRk (fun s => stagedCx P s T) s 1 + resRk (fun s => stagedCx P s T) s 3)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (N : Type) [Fintype N] [DecidableEq N]
    (z : ∀ i, ((famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).X 1 : Type))
    (hz : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).d 1 2 (by norm_num) (z i) = 0)
    (lam : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).X 2 →ₗ[FamRing i F.b]
      FamRing i F.b)
    (hlam : ∀ i, lam i ∘ₗ (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).d 1 2 rfl = 0) :
    ∃ src : HomotopyFamilySource F.b N,
      (∀ i, src.X i = famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T) ∧
      E3Gap_genuineStageSource (C := C) (D := D) src ∧
      (∀ᶠ s in (U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) := by
  obtain ⟨r, G', hpos, hG', hrk, ⟨RM⟩⟩ :=
    exists_famCxU_retained' P sq hsq hsq0 hfix T pr hpl hk0 hpin U hU
  obtain ⟨s, hsG⟩ := hG'.exists
  have h0 := hrk s hsG 0
  have h1 := hrk s hsG 1
  have h2 := hrk s hsG 2
  have h3 := hrk s hsG 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2 h3
  have h3' : resRk (fun s => stagedCx P s T) s 3 = r 3 := h3
  have he := heul s
  have hE : r 1 + r 3 = r 0 + r 2 := by omega
  let k := r 0 + 1 + Fintype.card N
  refine ⟨{ X := fun i => famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T
            G := G'
            m0 := r 0
            m1 := r 1
            m2 := r 3
            RM := fun i hi => Padding.homotopyModelReindex
              (Padding.concretePaddedModel (RM i hi) k)
              (Equiv.refl _) (ix1Equiv (r 0) (r 1) N) (ix2Equiv (r 0) (r 1) (r 2) (r 3) N hE)
              (Equiv.refl _)
            z := z
            hz := hz
            lam := lam
            hlam := hlam }, fun _ => rfl, ⟨x, Ψ, P, sq, hsq, hsq0, hfix, T, fun _ => rfl⟩, hG', hpos⟩

/-- **The genuine homotopy family source at the support `∅`**: the Euler characteristic is the
tree's `StartShape.staged_heul`. PROVED from the prints, the pinned support and `k < 0`. -/
theorem exists_homotopySource_famCxU (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (N : Type) [Fintype N] [DecidableEq N]
    (z : ∀ i, ((famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).X 1 : Type))
    (hz : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).d 1 2 (by norm_num) (z i) = 0)
    (lam : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).X 2 →ₗ[FamRing i F.b]
      FamRing i F.b)
    (hlam : ∀ i, lam i ∘ₗ (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).d 1 2 rfl = 0) :
    ∃ src : HomotopyFamilySource F.b N,
      (∀ i, src.X i = famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅) ∧
      E3Gap_genuineStageSource (C := C) (D := D) src ∧
      (∀ᶠ s in (U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) :=
  exists_homotopySource_famCxU_at P sq hsq hsq0 hfix pr hpl hk0 hpin ∅
    (fun s => StartShape.staged_heul P pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd pr.hloc
      pr.hglob hpl hk0 hpin (MattuckCount.stagedKummerResidualCount_of_silverman pr.hS P) s)
    U hU N z hz lam hlam

/-- **The genuine homotopy family source at any support `T`**: the Euler characteristic at `T`
is the tree's `MQ.stagedT_heul`. PROVED from the prints, the pinned support and `k < 0`. -/
theorem exists_homotopySource_famCxU_T (pr : RIPrints) [Finite P.ι]
    (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) (T : Finset P.ι)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (N : Type) [Fintype N] [DecidableEq N]
    (z : ∀ i, ((famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).X 1 : Type))
    (hz : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).d 1 2 (by norm_num) (z i) = 0)
    (lam : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).X 2 →ₗ[FamRing i F.b]
      FamRing i F.b)
    (hlam : ∀ i, lam i ∘ₗ (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).d 1 2 rfl = 0) :
    ∃ src : HomotopyFamilySource F.b N,
      (∀ i, src.X i = famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T) ∧
      E3Gap_genuineStageSource (C := C) (D := D) src ∧
      (∀ᶠ s in (U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) :=
  exists_homotopySource_famCxU_at P sq hsq hsq0 hfix pr hpl hk0 hpin T
    (fun s => Ms7Mx.MQ.stagedT_heul P pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd pr.hloc
      pr.hglob hpl hk0 hpin (MattuckCount.stagedKummerResidualCount_of_silverman pr.hS P) T s)
    U hU N z hz lam hlam

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
