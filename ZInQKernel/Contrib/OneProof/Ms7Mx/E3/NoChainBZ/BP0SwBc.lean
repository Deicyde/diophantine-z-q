import ZInQKernel.Contrib.OneProof.Ms7Mx.Shared.UrHomotopyQI
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPMain

/-!
# Rank 10, `b′` at `P₀`: the corrected switch on the fibre (BP0SwBc)

Manuscript `diophantine_zq.tex`, tex 3470–3498, on the fibre `Rz s`. A corrected switch between two
Selmer data with the same global and local complexes (`selHomH` with identities there) base-changes
along any algebra to a corrected switch of the base-changed data, and stays a quasi-isomorphism when
its condition map is a homotopy equivalence (base change of linear maps keeps the identities; then
MsLemma88's sequence, as in `plSwitch_quasiIso`). Base change does not commute with the product over
places, so the homotopies are taken at the product level.

* `swBc`, `swBc_quasiIso` (generic; definition, PROVED);
* `plSwitchBc`: `selCx (SelData.bc (Rz s) (midΔg …)) ⟶ selCx (stageFibreData P s)`;
* `plSwitchBc_fst` (PROVED, `rfl`): the global component is `z.1`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC idGHom quasiIso_τ₂)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcHom_f SelData.bc Rz)
open ZInQ.Contrib.OneProof.MsLemma88 (selSES selSES_shortExact)
open ZInQ.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy

section Generic

variable {S : Type} [CommRing S] (B : Type) [CommRing B] [Algebra S B]
  {G L U₁ U₂ : GCx S} (res : GHom G L) (ι₁ : GHom U₁ L) (ι₂ : GHom U₂ L) (φU : GHom U₁ U₂)
  (H : (n : ℤ) → U₁.X n →ₗ[S] L.X (n - 1))
  (hH : ∀ i₁ (u : U₁.X (i₁ - 1)), H i₁ (U₁.d (i₁ - 1) i₁ (by omega) u) +
      L.d (i₁ - 1 - 1) (i₁ - 1) (by omega) (H (i₁ - 1) u) =
    ι₁.f (i₁ - 1) (i₁ - 1) rfl u - ι₂.f (i₁ - 1) (i₁ - 1) rfl (φU.f (i₁ - 1) (i₁ - 1) rfl u))

/-- **The corrected switch, base-changed**: identities on the global and local complexes, `φU ⊗ B`
on the conditions, correction `H ⊗ B`. Definition. -/
def swBc : GHom (selCx (SelData.bc B ⟨G, U₁, L, res, ι₁⟩))
    (selCx (SelData.bc B ⟨G, U₂, L, res, ι₂⟩)) :=
  selHomH (idGHom _) (bcHom B φU) (idGHom _) (fun n => (H n).baseChange B) (fun _ _ => rfl)
    (fun i₁ u => by
      have key : H i₁ ∘ₗ U₁.d (i₁ - 1) i₁ (by omega) +
          L.d (i₁ - 1 - 1) (i₁ - 1) (by omega) ∘ₗ H (i₁ - 1) =
          ι₁.f (i₁ - 1) (i₁ - 1) rfl - ι₂.f (i₁ - 1) (i₁ - 1) rfl ∘ₗ φU.f (i₁ - 1) (i₁ - 1) rfl :=
        LinearMap.ext (hH i₁)
      have := LinearMap.congr_fun (congrArg (LinearMap.baseChange B) key) u
      simp only [LinearMap.baseChange_add, LinearMap.baseChange_sub, LinearMap.baseChange_comp] at this
      exact this)

/-- The two-sided homotopy identity of a map with a backwards map, base-changed, on cycles. -/
theorem bc_cycleHomotopy {X Y : GCx S} (f : GHom X Y) (g : GHom Y X)
    (h : ∀ i j, X.X i →ₗ[S] X.X j)
    (hgf : ∀ j (x : X.X j), g.f j j rfl (f.f j j rfl x) =
      h (j + 1) j (X.d j (j + 1) rfl x) + X.d (j - 1) j (by omega) (h j (j - 1) x) + x)
    (j : ℤ) (x : TensorProduct S B (X.X j)) (hx : (X.d j (j + 1) rfl).baseChange B x = 0) :
    (g.f j j rfl).baseChange B ((f.f j j rfl).baseChange B x) =
      x + (X.d (j - 1) j (by omega)).baseChange B ((h j (j - 1)).baseChange B x) := by
  have key : g.f j j rfl ∘ₗ f.f j j rfl = h (j + 1) j ∘ₗ X.d j (j + 1) rfl +
      X.d (j - 1) j (by omega) ∘ₗ h j (j - 1) + LinearMap.id := LinearMap.ext (hgf j)
  have e := LinearMap.congr_fun (congrArg (LinearMap.baseChange B) key) x
  simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_id,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero, zero_add] at e
  exact e.trans (add_comm _ _)

/-- **The base-changed switch is a quasi-isomorphism when `φU` is a homotopy equivalence.** PROVED. -/
theorem swBc_quasiIso (g : GHom U₂ U₁) (h₁ : ∀ i j, U₁.X i →ₗ[S] U₁.X j)
    (h₂ : ∀ i j, U₂.X i →ₗ[S] U₂.X j)
    (hgf : ∀ j (x : U₁.X j), g.f j j rfl (φU.f j j rfl x) =
      h₁ (j + 1) j (U₁.d j (j + 1) rfl x) + U₁.d (j - 1) j (by omega) (h₁ j (j - 1) x) + x)
    (hfg : ∀ j (y : U₂.X j), φU.f j j rfl (g.f j j rfl y) =
      h₂ (j + 1) j (U₂.d j (j + 1) rfl y) + U₂.d (j - 1) j (by omega) (h₂ j (j - 1) y) + y) :
    QuasiIso (GHom.toCC (swBc B res ι₁ ι₂ φU H hH)) := by
  have hq : QuasiIso (GHom.toCC (bcHom B φU)) :=
    ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota.quasiIso_of_gLamQI_one _
      (gLamQI_of_cycleHomotopy (bcHom B φU) (bcHom B g) (fun j => (h₁ j (j - 1)).baseChange B)
        (fun j => (h₂ j (j - 1)).baseChange B) (fun j x hx => bc_cycleHomotopy B φU g h₁ hgf j x hx)
        (fun j y hy => bc_cycleHomotopy B g φU h₂ hfg j y hy))
  let Φ : selSES (bcCx B G) (bcCx B L) (bcHom B res) (bcHom B ι₁) ⟶
      selSES (bcCx B G) (bcCx B L) (bcHom B res) (bcHom B ι₂) :=
    { τ₁ := 𝟙 _
      τ₂ := GHom.toCC (swBc B res ι₁ ι₂ φU H hH)
      τ₃ := GHom.toCC (bcHom B φU)
      comm₁₂ := by
        ext n c
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · show (0 : (bcCx B U₂).X n) = (bcHom B φU).f n n rfl (0 : (bcCx B U₁).X n)
          exact (map_zero _).symm
        exact ((congrArg (fun z => c.2 + z) (map_zero ((H n).baseChange B))).trans
          (add_zero _)).symm
      comm₂₃ := rfl }
  have hτ₁ : QuasiIso Φ.τ₁ := by
    change QuasiIso (𝟙 (selSES (bcCx B G) (bcCx B L) (bcHom B res) (bcHom B ι₁)).X₁)
    infer_instance
  exact quasiIso_τ₂ Φ (selSES_shortExact _ _ _ _) (selSES_shortExact _ _ _ _) hτ₁ hq

end Generic

section Place

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.TameModel
  ZInQ.Contrib.CloudB3RC53.RankCounts

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  {k : Type} [CommRing k] [TopologicalSpace k] [IsNoetherianRing k]
  (w : Places K S) (X : TopRep.{0} k (GUr K w.1)) [ContinuousSMul (GUr K w.1) X.V]
  [DiscreteTopology X.V] [Finite X.V] [Module.Injective k X.V]

/-- `urSelf ∘ ev = h d + d h + 1` on the unramified cochains, read on `plU`. PROVED. -/
theorem plEv_full (j : ℤ) (x : (plU K S w X).X j) :
    (ofCCHom (urSelf (eUr K w.1) X)).f j j rfl ((plEv K S w X).f j j rfl x) =
      (show (plU K S w X).X j from ((urHomotopy (eUr K w.1) X (urSelf_galois_quasiIso K w.1 X)).hom
        (j + 1) j).hom ((plU K S w X).d j (j + 1) rfl x)) + (plU K S w X).d (j - 1) j (by omega)
        (((urHomotopy (eUr K w.1) X (urSelf_galois_quasiIso K w.1 X)).hom j (j - 1)).hom x) + x := by
  refine (urHomotopy_apply K S w X _ j x).trans ?_
  rw [GCx.toCC_d_hom (plU K S w X) j (j + 1) rfl]
  exact congrArg (fun z => _ + z + x) (GCx.toCC_d_hom (plU K S w X) (j - 1) j (by omega) _)

end Place

/-! ### The switch at the chain places, on the fibre -/

section Stage

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.TameModel
  ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Contrib.OneProof.MsHeegnerStages
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
  ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.fibAlg0 famX_injective

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {Fam : Family} {x : Addr Fam.b}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam x Ψ) (s : ℕ)

/-- `plSwitchP`'s intermediate conditions (`midΔg` at `urId`). -/
abbrev midΔP := midΔg C.K (P.S s) (P.S₀ s) (famConds P s s) (P.place s) (famX P s s)
  (fun j => urId (P.hS s) (StageRing s) (Mcoef C.K (P.S₀ s)
    ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s (P.alphaF s s)) (newPlace (P.place s j) (P.hwp s j)))
  (fun j => urId_compat (P.hS s) (StageRing s) (Mcoef C.K (P.S₀ s)
    ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s (P.alphaF s s)) (P.place s j) (P.hwp s j))

/-- `plSwitchP`'s source data. -/
abbrev midDataP : SelData (StageRing s) :=
  selData (StageRing s) (GKS C.K (P.S s)) (presGv C.K (P.S₀ s) (P.S s) (P.place s))
    (presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (famM P s s) (midΔP P s)

/-- `plSwitchP`'s target conditions. -/
abbrev condP := presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
  (P.place s) (famX P s s) (famEU P s s) ∅

/-- `plSwitchP`'s condition map: the identity at the old places, `ev` at the chain places. -/
abbrev φUP : GHom (midDataP P s).U (stageSelData P s).U :=
  piMap fun v => match v with
    | .inl _ => idGHom _
    | .inr j => plEv C.K (P.S s) (P.place s j) (famX P s s j)

/-- **The corrected switch at the chain places, on the fibre** (`plSwitchP`'s data, base-changed to
`Rz s`); its target is `stageFibreData P s` literally. Definition. -/
def plSwitchBc : GHom (selCx (SelData.bc (Rz s) (midDataP P s))) (selCx (stageFibreData P s)) := by
  refine swBc (Rz s) (stageSelData P s).res (midDataP P s).ι (stageSelData P s).ι (φUP P s)
    (plHAll C.K (P.S s) (P.S₀ s) (famConds P s s) (P.place s) (famX P s s) _ _ (famEU P s s))
    (fun i₁ u => funext fun v => ?_)
  match v with
  | .inl v₀ =>
    have hz : ∀ (C : GCx (StageRing s)) (a : C.X (i₁ - 1)),
        (0 : C.X (i₁ - 1)) + C.d (i₁ - 1 - 1) (i₁ - 1) (by omega) 0 = a - a :=
      fun C a => by rw [map_zero, add_zero, sub_self]
    exact hz _ _
  | .inr j =>
    have h := plH_spec C.K (P.S s) (P.place s j) (famX P s s j)
      (urId (P.hS s) (StageRing s) (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange
        C.K) s (P.alphaF s s)) (newPlace (P.place s j) (P.hwp s j)))
      (urId_compat (P.hS s) (StageRing s) (Mcoef C.K (P.S₀ s)
        ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s (P.alphaF s s)) (P.place s j) (P.hwp s j))
      i₁ (u (.inr j))
    rw [← famEU_i P s s j] at h
    exact h

/-- **The global component of `plSwitchBc` is `z.1`.** PROVED. -/
theorem plSwitchBc_fst (n : ℤ) (z : (selCx (SelData.bc (Rz s) (midDataP P s))).X n) :
    ((plSwitchBc P s).f n n rfl z).1 = z.1 :=
  rfl

/-- **`plSwitchBc` is a quasi-isomorphism**: `ev` is inverse to `urSelf` up to `urHomotopy`,
`urHomotopy'` at the chain places (zero homotopies at the old places), at the product level.
PROVED. -/
theorem plSwitchBc_quasiIso : QuasiIso (GHom.toCC (plSwitchBc P s)) := by
  have hq := fun j => urSelf_galois_quasiIso C.K (P.place s j).1 (famX P s s j)
  unfold plSwitchBc
  refine swBc_quasiIso (Rz s) _ _ _ (φUP P s) _ _
    (piMap fun v => match v with
      | .inl _ => idGHom _
      | .inr j => ofCCHom (urSelf (eUr C.K (P.place s j).1) (famX P s s j)))
    (fun i j => LinearMap.pi fun v => match v with
      | .inl _ => 0
      | .inr j' => ((urHomotopy (eUr C.K (P.place s j').1) (famX P s s j') (hq j')).hom i j).hom ∘ₗ
          LinearMap.proj (Sum.inr j'))
    (fun i j => LinearMap.pi fun v => match v with
      | .inl _ => 0
      | .inr j' => ((urHomotopy' (eUr C.K (P.place s j').1) (famX P s s j') (hq j')).hom i j).hom ∘ₗ
          LinearMap.proj (Sum.inr j'))
    (fun j x => funext fun v => ?_) (fun j y => funext fun v => ?_)
  · match v with
    | .inl v₀ =>
      show x (.inl v₀) = 0 + GCx.d ((midΔP P s).U (.inl v₀)) (j - 1) j (by omega) 0 + x (.inl v₀)
      rw [map_zero, zero_add, zero_add]
    | .inr j' => exact plEv_full C.K (P.S s) (P.place s j') (famX P s s j') j (x (.inr j'))
  · match v with
    | .inl v₀ =>
      show y (.inl v₀) = 0 + GCx.d ((condP P s).U (.inl v₀)) (j - 1) j (by omega) 0 + y (.inl v₀)
      rw [map_zero, zero_add, zero_add]
    | .inr j' => exact urHomotopy'_apply C.K (P.S s) (P.place s j') (famX P s s j') (hq j') j (y (.inr j'))

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
