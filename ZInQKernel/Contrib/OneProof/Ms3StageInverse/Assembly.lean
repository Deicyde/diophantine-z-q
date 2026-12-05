import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Reduction
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.AssemblyCore
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Bound

/-!
# The stage inverse from the factorization through the switch at the moving prime

Manuscript `diophantine_zq.tex`, (5.7c) and (B) (tex 5315–5353). At `U`-many retained stages,
the stage comparison `ιₛ` factors as a quasi-isomorphism, the split inclusion replacing the
unramified condition at the moving prime `r_s` by the full one, and a quasi-isomorphism; the
quotient of the split inclusion retracts onto the two singular disks of the Frobenius matrix at
the moving prime (trace `a_s`, determinant `r_s`). If the moving primes are odd with
`2^(c+1) ∤ 1 − a_s + r_s`, then `StageInverseInput` is inhabited, with `μₛ = (r_s(r_s+1−a_s))²`
and `B = 20 c`.

* `GLamQI.mono` (PROVED);
* **`nonempty_stageInverseInput_of_factors`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Manuscript.RC.Limits (SplitInclusion GRetract)
open ZInQ.Manuscript.RC.Local (twoSingCx)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms3StageMaps
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)

/-- A bound on all degrees restricts to any set of degrees. PROVED. -/
theorem GLamQI.mono {S : Type} [CommRing S] {E F : GCx S} {f : GHom E F} {μ : S} {D D' : Set ℤ}
    (h : GLamQI f μ D) (hD : D' ⊆ D) : GLamQI f μ D' where
  ker j hj := h.ker j (hD hj)
  coker j hj := h.coker j (hD hj)

/-- **`j ⊗ ℤ/2^s` is a quasi-isomorphism** (categorical form of `gLamQI_bcHom_kummerModel`).
PROVED. -/
theorem quasiIso_bcHom_kummerModel {K : Type} [Field K] [NumberField K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
    {W : WeierstrassCurve K} [W.IsElliptic]
    {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
    (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull) (s : ℕ) :
    QuasiIso (GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP))) :=
  (ZInQ.Contrib.RC53Assist.DKLocalAdapter.quasiIso_toCC_iff_coneAcyclic _).mpr
    (gAcyclic_cone_bcHom s _
      (fun n => (inferInstance : Module.IsTorsionFree ℤ_[2]
        ((ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).idx n → ℤ_[2])))
      (fun n => ZInQ.Manuscript.RC53Assist.CentralUniversal.compactKummerTerm_isTorsionFree S W
        hFull n)
      ((ZInQ.Contrib.RC53Assist.DKLocalAdapter.quasiIso_toCC_iff_coneAcyclic _).mp
        (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom_quasiIso hP)))

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}
  {K : Type} [Field K] [NumberField K] [(curveOver ℓ K).IsElliptic]
  {S : Set (HeightOneSpectrum (𝓞 K))}
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)}
  {Q : GenuineStageSTURS P h28 hI hInj U hU G HC}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S (curveOver ℓ K) hFull)
  (I : StageMapsInput Q K S hFull)

/-- **The stage inverse input from the factorization through the switch** (tex 5315–5353).
PROVED. -/
theorem nonempty_stageInverseInput_of_factors (c : ℕ) (r : ∀ s, s ∈ G → ℕ)
    (a : ∀ s, s ∈ G → ℤ) (hr : ∀ s hs, Odd (r s hs))
    (htb : ∀ s hs, ¬ (2 : ℤ) ^ (c + 1) ∣ 1 - a s hs + (r s hs : ℤ))
    (hfac : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
      ∃ (X Y : GCx (Rz s))
        (α : GHom (bcCx (Rz s) (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
          S (curveOver ℓ K) hFull))) X)
        (σ : SplitInclusion X Y)
        (β : GHom Y (selCx (ZInQ.Contrib.OneProof.MsHeegnerStages.stageFibreData P s)))
        (Fr : Matrix (Fin 2) (Fin 2) (Rz s)),
        (∀ (n : ℤ) (z : (bcCx (Rz s) (selCx
          (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
          S (curveOver ℓ K) hFull))).X n), (I.ι s hs).f n n rfl z =
          β.f n n rfl (σ.i.f n n rfl (α.f n n rfl z))) ∧
        QuasiIso (GHom.toCC α) ∧ QuasiIso (GHom.toCC β) ∧
        Nonempty (GRetract σ.quotientCx (twoSingCx Fr (r s hs) 1 1)) ∧
        Fr.trace = ((a s hs : ℤ) : Rz s) ∧ Fr.det = ((r s hs : ℕ) : Rz s)) :
    Nonempty (StageInverseInput hP I) := by
  refine nonempty_stageInverseInput hP I
    (fun s hs => (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))) *
      (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))))
    (20 * c) (Filter.Eventually.of_forall fun s hs => ?_) ?_
  · exact diskBound_pow_dvd ((Int.odd_coe_nat _).mpr (hr s hs)) (htb s hs)
  · filter_upwards [hfac] with s hs' hs
    obtain ⟨X, Y, α, σ, β, Fr, hf, ha, hb, ⟨R⟩, htr, hdet⟩ := hs' hs
    have hT := gKilled_twoSingCx_frob Fr (r s hs) htr hdet
    have h := gLamQI_of_factor (I.ι s hs) α σ β hf ha hb R hT
    have e : algebraMap ℤ_[2] (Rz s)
        ((((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))) *
          (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2])))) =
        (((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))) *
          (((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))) := by
      simp only [map_mul, map_sub, map_add, map_one, map_intCast, map_natCast, Int.cast_natCast]
    rw [e]
    exact h.mono (Set.subset_univ _)

/-- **The switch bound transported to another model of the switch** (D2's strict square): if
`σ' ∘ β = β' ∘ σ.i` componentwise, with `β`, `β'` quasi-isomorphisms and `σ` a split inclusion
whose quotient retracts onto the two singular disks of `Fr` (trace `a`, determinant `q`), then
`σ'` has bound `(q (q + 1 − a))²`. PROVED. -/
theorem gLamQI_switch_of_square {R' : Type} [CommRing R'] {A B A' B' : GCx R'}
    (σ : SplitInclusion A B) (σ' : GHom A' B') (β : GHom A A') (β' : GHom B B')
    (hsq : ∀ (n : ℤ) (x : A.X n), σ'.f n n rfl (β.f n n rfl x) = β'.f n n rfl (σ.i.f n n rfl x))
    (hβ : QuasiIso (GHom.toCC β)) (hβ' : QuasiIso (GHom.toCC β'))
    (Fr : Matrix (Fin 2) (Fin 2) R') (q : ℕ) {a : R'} (ha : Fr.trace = a) (hq : Fr.det = (q : R'))
    (R : GRetract σ.quotientCx (twoSingCx Fr q 1 1)) :
    GLamQI σ' (((q : R') * ((q : R') + 1 - a)) * ((q : R') * ((q : R') + 1 - a))) Set.univ :=
  gLamQI_of_square σ.i σ' β β' hsq hβ hβ'
    (gLamQI_splitInclusion σ (gKilled_of_gRetract R (gKilled_twoSingCx_frob Fr q ha hq)))

/-- **The stage inverse input from a factorization through any bounded middle map** (the form
fed by D2's strict square on D1's model). PROVED. -/
theorem nonempty_stageInverseInput_of_bounded_factors (c : ℕ) (r : ∀ s, s ∈ G → ℕ)
    (a : ∀ s, s ∈ G → ℤ) (hr : ∀ s hs, Odd (r s hs))
    (htb : ∀ s hs, ¬ (2 : ℤ) ^ (c + 1) ∣ 1 - a s hs + (r s hs : ℤ))
    (hfac : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
      ∃ (X Y : GCx (Rz s))
        (α : GHom (bcCx (Rz s) (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
          S (curveOver ℓ K) hFull))) X)
        (g : GHom X Y)
        (β : GHom Y (selCx (ZInQ.Contrib.OneProof.MsHeegnerStages.stageFibreData P s))),
        (∀ (n : ℤ) (z : (bcCx (Rz s) (selCx
          (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
          S (curveOver ℓ K) hFull))).X n), (I.ι s hs).f n n rfl z =
          β.f n n rfl (g.f n n rfl (α.f n n rfl z))) ∧
        QuasiIso (GHom.toCC α) ∧ QuasiIso (GHom.toCC β) ∧
        GLamQI g ((((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))) *
          (((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))))
          Set.univ) :
    Nonempty (StageInverseInput hP I) := by
  refine nonempty_stageInverseInput hP I
    (fun s hs => (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))) *
      (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))))
    (20 * c) (Filter.Eventually.of_forall fun s hs => ?_) ?_
  · exact diskBound_pow_dvd ((Int.odd_coe_nat _).mpr (hr s hs)) (htb s hs)
  · filter_upwards [hfac] with s hs' hs
    obtain ⟨X, Y, α, g, β, hf, ha, hb, hg⟩ := hs' hs
    have h := gLamQI_of_factor_bounded (I.ι s hs) α g β hf ha hb hg
    have e : algebraMap ℤ_[2] (Rz s)
        ((((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))) *
          (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2])))) =
        (((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))) *
          (((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))) := by
      simp only [map_mul, map_sub, map_add, map_one, map_intCast, map_natCast, Int.cast_natCast]
    rw [e]
    exact h.mono (Set.subset_univ _)

/-- **The stage inverse input from a factorization up to coboundaries** (for E4's correction
term `κ` at the new places, which the strict factorization reproduces only up to a homotopy).
PROVED. -/
theorem nonempty_stageInverseInput_of_cohomologous_factors (c : ℕ) (r : ∀ s, s ∈ G → ℕ)
    (a : ∀ s, s ∈ G → ℤ) (hr : ∀ s hs, Odd (r s hs))
    (htb : ∀ s hs, ¬ (2 : ℤ) ^ (c + 1) ∣ 1 - a s hs + (r s hs : ℤ))
    (hfac : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
      ∃ (X Y : GCx (Rz s))
        (α : GHom (bcCx (Rz s) (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
          S (curveOver ℓ K) hFull))) X)
        (g : GHom X Y)
        (β : GHom Y (selCx (ZInQ.Contrib.OneProof.MsHeegnerStages.stageFibreData P s))),
        (∀ (j i : ℤ) (hij : i + 1 = j) (z : (bcCx (Rz s) (selCx
          (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
          S (curveOver ℓ K) hFull))).X j),
          (bcCx (Rz s) (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
            S (curveOver ℓ K) hFull))).d j (j + 1) rfl z = 0 →
          ∃ y, (I.ι s hs).f j j rfl z = β.f j j rfl (g.f j j rfl (α.f j j rfl z)) +
            (selCx (ZInQ.Contrib.OneProof.MsHeegnerStages.stageFibreData P s)).d i j hij y) ∧
        QuasiIso (GHom.toCC α) ∧ QuasiIso (GHom.toCC β) ∧
        GLamQI g ((((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))) *
          (((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))))
          Set.univ) :
    Nonempty (StageInverseInput hP I) := by
  refine nonempty_stageInverseInput hP I
    (fun s hs => (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))) *
      (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))))
    (20 * c) (Filter.Eventually.of_forall fun s hs => ?_) ?_
  · exact diskBound_pow_dvd ((Int.odd_coe_nat _).mpr (hr s hs)) (htb s hs)
  · filter_upwards [hfac] with s hs' hs
    obtain ⟨X, Y, α, g, β, hf, ha, hb, hg⟩ := hs' hs
    have h := gLamQI_of_factor_cohomologous (I.ι s hs) α g β hf ha hb hg
    have e : algebraMap ℤ_[2] (Rz s)
        ((((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2]))) *
          (((r s hs : ℤ) : ℤ_[2]) * (((r s hs : ℤ) : ℤ_[2]) + 1 - ((a s hs : ℤ) : ℤ_[2])))) =
        (((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))) *
          (((r s hs : ℕ) : Rz s) * (((r s hs : ℕ) : Rz s) + 1 - ((a s hs : ℤ) : Rz s))) := by
      simp only [map_mul, map_sub, map_add, map_one, map_intCast, map_natCast, Int.cast_natCast]
    rw [e]
    exact h.mono (Set.subset_univ _)

end ZInQ.Contrib.OneProof.Ms3StageInverse
