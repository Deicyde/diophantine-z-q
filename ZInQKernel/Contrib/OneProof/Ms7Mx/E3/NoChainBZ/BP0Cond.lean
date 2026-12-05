import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Coef

/-!
# Rank 10, b′ at `P₀`: the model's conditions (BP0Cond)

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342), Nekovář 7.8.8(ii). The model `MdMid` is D1's
support change `S₀(s) ⊆ S(s)` (main's `newSelData`).

* `MdMidUpl`, `MdMid_U`, `MdMidUr`, `MdMid_ι_new`: the new-place glue, read in the model's own generic context
  (rebuilt at a presentation, instances are synthesized differently and unify slowly).
* `kummerPkInput_addr0`; the old-place maps `bUoldK` (Kummer, via `E4.oldCondMap`) and `bUoldF` (full), generic
  in the local map `β`, with bijectivity and ι squares; `condCast_*`, `oldPairMap_bijective`. Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules

section Glue
variable {K : Type} [Field K] [NumberField K]
  {Pk S₀ Sp : Set (HeightOneSpectrum (𝓞 K))} (hPkS₀ : Pk ⊆ S₀) (hS₀Sp : S₀ ⊆ Sp)
  {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K Pk) M] [SMulCommClass (GKS K Pk) k M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul (GKS K Pk) M] [Finite M] [Module.Injective k k]
  (Δ : LocalConditions k (GKS K Pk) (fun v : Places K Pk => Gloc K v.1) (fun v => locMap K Pk v.1) M)

/-- The model's unramified condition complex at a new place `q`. -/
abbrev MdMidUpl (q : NewPlaces K S₀ Sp) : GCx k :=
  natCx (contCochains k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
    (ResMod (urFactor K q) (InflMod hPkS₀ M)))

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- The model's conditions: `MdSwΔ` at the old places, `MdMidUpl` at the new ones. PROVED. -/
theorem MdMid_U :
    (MdMid hPkS₀ hS₀Sp Δ).U =
      prodCx (piCx (MdSwΔ hPkS₀ Δ).U)
        (piCx (fun q : NewPlaces K S₀ Sp => MdMidUpl hPkS₀ (k := k) (M := M) q)) :=
  rfl

/-- The model's inflation condition at a new place `q` (main's `urCond`). -/
abbrev MdMidUr (q : NewPlaces K S₀ Sp) :
    GHom (MdMidUpl hPkS₀ (k := k) (M := M) q)
      (natCx (contCochains k (Gloc K q.1)
        (ResMod (locMap K Sp q.1) (InflMod hS₀Sp (InflMod hPkS₀ M))))) :=
  natHom (urCond (k := k) (M := InflMod hPkS₀ M)
    (fun (q : NewPlaces K S₀ Sp) g => (locMap_compat K hS₀Sp q.1 g).trans (urFactor_spec K q g)) q)

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- The model's `ι` at a new place is `MdMidUr`. PROVED. -/
theorem MdMid_ι_new (i : ℤ) (u : (MdMid hPkS₀ hS₀Sp Δ).U.X i) (q : NewPlaces K S₀ Sp) :
    ((MdMid hPkS₀ hS₀Sp Δ).ι.f i i rfl u).2 q = (MdMidUr hPkS₀ hS₀Sp (k := k) (M := M) q).f i i rfl (u.2 q) :=
  rfl

end Glue

/-! ### Transports of conditions -/

section Cast
variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))} {k : Type} [CommRing k]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M]
  {w : Places K S'} {c c' : CondAt K S' k M w} (h : c = c') (i : ℤ)

/-- A transport of conditions is bijective. PROVED. -/
theorem condCast_bijective :
    Function.Bijective ((ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.condCast h).f i i rfl) := by
  subst h
  exact ⟨fun _ _ hab => hab, fun b => ⟨b, rfl⟩⟩

/-- A transport of conditions carries the condition map along. PROVED. -/
theorem condCast_i (u : c.U.X i) :
    c.i.f i i rfl u = c'.i.f i i rfl ((ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.condCast h).f i i rfl u) := by
  subst h
  rfl

end Cast

section Pair
variable {k : Type} [CommRing k] {GS GS' : Type} [Group GS] [TopologicalSpace GS] [Group GS']
  [TopologicalSpace GS'] {infl : GS' →ₜ* GS} {ι : Type} {Gv : ι → Type} [∀ v, Group (Gv v)]
  [∀ v, TopologicalSpace (Gv v)] [∀ v, IsTopologicalGroup (Gv v)] {loc : ∀ v, Gv v →ₜ* GS}
  {loc' : ∀ v, Gv v →ₜ* GS'} {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction GS M]
  [SMulCommClass GS k M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
  [ContinuousSMul GS M] (hloc : ∀ v (g : Gv v), infl (loc' v g) = loc v g) (v : ι) (i : ℤ)
/-- D1's transport of cochains to the larger support is bijective (generic: cheap). PROVED. -/
theorem oldPairMap_bijective : Function.Bijective ((natHom (oldPairMap (k := k) (M := M) hloc v)).f i i rfl) := by
  cases i with
  | negSucc m => exact ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _, fun b => ⟨b, Subsingleton.elim (α := PUnit) _ _⟩⟩
  | ofNat m => exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

end Pair

/-! ### The Kummer input at the address `0` -/

section Kummer
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam 0 Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)

/-- **The Kummer input of main's chain-side conditions holds at the address `0`** (`h_0 = 1`): main's
`E4.oldCondMap` takes it as a hypothesis; here it is discharged by main's `E4.stageCoef_kummer_mem`.
PROVED. -/
theorem kummerPkInput_addr0 : ZInQ.Contrib.OneProof.Ms7Mx.E4.KummerPkInput P hFull n := by
  intro v₀ hv _ Q
  have := ZInQ.Manuscript.RC.KummerMaps.isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ZInQ.Manuscript.RC.KummerMaps.ne_zero_of_sqrt (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1))) v₀.1
  exact ZInQ.Contrib.OneProof.Ms7Mx.E4.stageCoef_kummer_mem P hFull (n + 1)
    (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam) hv v₀.2 Q

/-! ### The old-place condition maps -/

open ZInQ.Manuscript.RC.LambdaCoef (levTop continuousSMul_lev)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (oldCondMap coefModTLoc famCond fib0_algebraMap fib0_t bcSl_square)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (condCast bcHom_condCast_i bcHom_condCast_bijective
  bcHom_id_apply)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp)
attribute [local instance] levTop continuousSMul_lev ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.fibAlg0
  discreteTopology_Rz finite_Rz injective_Rz
variable (h₁ : P.Pk ⊆ P.S₀ (n + 1)) (hloc : ∀ (v : Places C.K (P.S₀ (n + 1))) (g : Gloc C.K v.1),
    inflMap C.K (P.hS (n + 1)) (locMap C.K (P.S (n + 1)) v.1 g) = locMap C.K (P.S₀ (n + 1)) v.1 g)
  (v₀ : Places C.K (P.S₀ (n + 1)))

/-- D2's switched old condition of the model at `v₀`. -/
abbrev mdOld := mdSwCond h₁ (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)) v₀

/-- The model's local complex at `v₀` (domain of a local map `β`). -/
abbrev LmdOld : GCx (Rz (n + 1)) := natCx (contCochains (Rz (n + 1)) (Gloc C.K v₀.1)
  (ResMod (locMap C.K (P.S (n + 1)) v₀.1)
    (InflMod (P.hS (n + 1)) (InflMod h₁ (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))))))
/-- The stage's local complex at `v₀`, base changed (codomain of `β`). -/
abbrev LstOld : GCx (Rz (n + 1)) := bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1))
  (Gloc C.K v₀.1) (ResMod (locMap C.K (P.S (n + 1)) v₀.1) (famM P (n + 1) (n + 1)))))

/-- **The old-place condition map at a Kummer place**: main's `E4.oldCondMap`, base changed. -/
def bUoldK (hv : v₀.1 ∈ P.Pk) : GHom (mdOld P hFull n h₁ v₀).U (bcCx (Rz (n + 1)) (famCond P n v₀).U) :=
  ghomComp (condCast (mdSwCond_old h₁ _ v₀ hv))
    ((oldCondMap P hFull n (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam) (h₁.trans (P.hS (n + 1)))
      (kummerPkInput_addr0 P hFull n) v₀).F.bc (fib0_algebraMap (n + 1)) (fib0_t (n + 1)))

/-- `bUoldK` is bijective, given the bijectivity of main's base-changed Kummer map (BP0Bij). PROVED. -/
theorem bUoldK_bijective (hv : v₀.1 ∈ P.Pk) (i : ℤ)
    (hbij : Function.Bijective (((oldCondMap P hFull n (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam)
      (h₁.trans (P.hS (n + 1))) (kummerPkInput_addr0 P hFull n) v₀).F.bc (fib0_algebraMap (n + 1))
        (fib0_t (n + 1))).f i i rfl)) :
    Function.Bijective ((bUoldK P hFull n h₁ v₀ hv).f i i rfl) :=
  hbij.comp (condCast_bijective _ i)

open scoped Classical in
/-- **The ι square at a Kummer place**, for any local map `β` that agrees with main's stage coefficient
map on the inflated Kummer conditions (b′'s `bLoc0_oldΔ` shape; BP0Mid proves it for `bLoc`). PROVED. -/
theorem bUoldK_ι (hv : v₀.1 ∈ P.Pk) (β : GHom (LmdOld P n h₁ v₀) (LstOld P n v₀))
    (hβ : ∀ i y, β.f i i rfl ((natHom (oldPairMap hloc v₀)).f i i rfl
      (((ZInQ.Contrib.OneProof.Ms3StageInverseD2.oldΔ C.K h₁ (Rz (n + 1)) _
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))).i ⟨v₀.1, hv⟩).f i i rfl y)) =
      ((coefModTLoc P hFull (n + 1) (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam)
        (h₁.trans (P.hS (n + 1))) v₀.1).bc (fib0_algebraMap (n + 1)) (fib0_t (n + 1))).f i i rfl
        ((bcHom (Rz (n + 1)) (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerConditionι
          ((Ecurve ℓ).baseChange C.K) hFull v₀.1)).f i i rfl y))
    (i : ℤ) (u : (mdOld P hFull n h₁ v₀).U.X i) :
    β.f i i rfl ((natHom (oldPairMap hloc v₀)).f i i rfl ((mdOld P hFull n h₁ v₀).i.f i i rfl u)) =
      (bcHom (Rz (n + 1)) (famCond P n v₀).i).f i i rfl ((bUoldK P hFull n h₁ v₀ hv).f i i rfl u) :=
  (congrArg (fun x => β.f i i rfl ((natHom (oldPairMap hloc v₀)).f i i rfl x))
    (condCast_i (mdSwCond_old h₁ _ v₀ hv) i u)).trans ((hβ i _).trans
      (bcSl_square (algebraMap ℤ_[2] (StageRing (n + 1))) (fib0_algebraMap (n + 1)) (fib0_t (n + 1)) _ _ _ _
        ((oldCondMap P hFull n (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam) (h₁.trans (P.hS (n + 1)))
          (kummerPkInput_addr0 P hFull n) v₀).hι i) _).symm)

/-- Off the Kummer places main's stage condition is the full one. PROVED. -/
theorem famCond_full (hv : v₀.1 ∉ P.Pk) : fullAt C.K (P.S (n + 1)) (StageRing (n + 1))
    (famM P (n + 1) (n + 1)) ⟨v₀.1, P.hS (n + 1) v₀.2⟩ = famCond P n v₀ := by
  unfold famCond ZInQ.Contrib.CloudB3E2.NormCochain.condK
  split
  · exact absurd ‹_› hv
  · rfl

/-- **The old-place condition map off the Kummer places**, for a local map `β` (BP0Mid: `bLoc`). -/
def bUoldF (hv : v₀.1 ∉ P.Pk) (β : GHom (LmdOld P n h₁ v₀) (LstOld P n v₀)) :
    GHom (mdOld P hFull n h₁ v₀).U (bcCx (Rz (n + 1)) (famCond P n v₀).U) :=
  ghomComp (condCast (mdSwCond_new h₁ _ v₀ hv)) (ghomComp (natHom (oldPairMap hloc v₀))
    (ghomComp β (bcHom (Rz (n + 1)) (condCast (famCond_full P n v₀ hv)))))

/-- `bUoldF` is bijective when `β` is. PROVED. -/
theorem bUoldF_bijective (hv : v₀.1 ∉ P.Pk) (β : GHom (LmdOld P n h₁ v₀) (LstOld P n v₀))
    (hβ : ∀ i, Function.Bijective (β.f i i rfl)) (i : ℤ) :
    Function.Bijective ((bUoldF P hFull n h₁ hloc v₀ hv β).f i i rfl) :=
  (((bcHom_condCast_bijective (Rz (n + 1)) (famCond_full P n v₀ hv) i).comp (hβ i)).comp
    (oldPairMap_bijective hloc v₀ i)).comp (condCast_bijective (mdSwCond_new h₁ _ v₀ hv) i)

/-- **The ι square off the Kummer places** (by definition: both conditions are full). PROVED. -/
theorem bUoldF_ι (hv : v₀.1 ∉ P.Pk) (β : GHom (LmdOld P n h₁ v₀) (LstOld P n v₀)) (i : ℤ)
    (u : (mdOld P hFull n h₁ v₀).U.X i) :
    β.f i i rfl ((natHom (oldPairMap hloc v₀)).f i i rfl ((mdOld P hFull n h₁ v₀).i.f i i rfl u)) =
      (bcHom (Rz (n + 1)) (famCond P n v₀).i).f i i rfl ((bUoldF P hFull n h₁ hloc v₀ hv β).f i i rfl u) :=
  (congrArg (fun x => β.f i i rfl ((natHom (oldPairMap hloc v₀)).f i i rfl x))
    (condCast_i (mdSwCond_new h₁ _ v₀ hv) i u)).trans
    ((bcHom_condCast_i (Rz (n + 1)) (famCond_full P n v₀ hv) i _).trans (bcHom_id_apply (Rz (n + 1)) _ i _)).symm

end Kummer

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
