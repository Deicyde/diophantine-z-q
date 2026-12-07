import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.Infl

/-!
# clrIn-univ, Pk/S₀ transport (2): the address character across a support change

Manuscript `diophantine_zq.tex`, tex 2768–2772 (`α_i = χ_h Ψ_i`), 2789–2794 (sign evaluation of the
universal character), 3455–3463 (inflation).

* `inflMap_comp`: restriction is transitive (PROVED);
* `quadChar_inclKS`: the quadratic character of a square root in `K_{S₀}`, read in `K_S`, is the
  inflation of the original (PROVED);
* `alphaStage_inclKS`: the same for the stage character `χ_h · ψ ∘ π` (PROVED);
* **`alphaAt_eq_inflate`**: the specialisation `alphaAt U x s (famCharR …)` of the universal
  family character at `x` is the inflation of any stage character `alphaStage s sh π ψ` over
  `S₀ ⊆ U.S₀ s` with `sh² = h_x`, `π ∘ infl = U.ξ s` and `ψ = U.ψf s s` (PROVED, from main's
  `signEval_famChar_alphaStage`, which holds for every square root).

Kinds: PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage)
open ZInQ.Contrib.CloudB3RC53.RankCounts (resAbs resAbs_surjective resUnr resUnr_comp)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

variable {K : Type} [Field K] [NumberField K]

/-- **Restriction is transitive.** Kind: PROVED. -/
theorem inflMap_comp {S₁ S₂ S₃ : Set (HeightOneSpectrum (𝓞 K))} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃)
    (τ : GKS K S₃) : inflMap K h₁₂ (inflMap K h₂₃ τ) = inflMap K (h₁₂.trans h₂₃) τ := by
  obtain ⟨σ, rfl⟩ := resAbs_surjective K S₃ τ
  change resUnr K h₁₂ (resUnr K h₂₃ (resAbs K S₃ σ)) = resUnr K (h₁₂.trans h₂₃) (resAbs K S₃ σ)
  rw [resUnr_comp, resUnr_comp, resUnr_comp]

variable {S₀ S : Set (HeightOneSpectrum (𝓞 K))} (hS : S₀ ⊆ S)

omit [NumberField K] in
theorem inclKS_sq {h : K} {s : KS K S₀} (hs : s ^ 2 = algebraMap K (KS K S₀) h) :
    inclKS hS s ^ 2 = algebraMap K (KS K S) h := by
  rw [← map_pow, hs, AlgHom.commutes]

omit [NumberField K] in
theorem inclKS_ne_zero {s : KS K S₀} (hs0 : s ≠ 0) : inclKS hS s ≠ 0 :=
  fun h => hs0 ((inclKS hS).toRingHom.injective (h.trans (map_zero _).symm))

/-- **The quadratic character is natural for the inflation.** Kind: PROVED. -/
theorem quadChar_inclKS {h : K} (s : KS K S₀) (hs : s ^ 2 = algebraMap K (KS K S₀) h)
    (hs0 : s ≠ 0) (τ : GKS K S) :
    quadChar (inclKS hS s) (inclKS_sq hS hs) (inclKS_ne_zero hS hs0) τ =
      quadChar s hs hs0 (inflMap K hS τ) := by
  have key : galS K S τ (inclKS hS s) = inclKS hS s ↔ galS K S₀ (inflMap K hS τ) s = s := by
    have e : galS K S τ (inclKS hS s) = inclKS hS (galS K S₀ (inflMap K hS τ) s) :=
      Subtype.ext ((inflMap_apply_coe hS τ s).symm.trans (coe_inclKS hS _).symm)
    rw [e]
    exact (inclKS hS).toRingHom.injective.eq_iff
  simp only [quadChar, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

/-- **The stage character is natural for the inflation.** Kind: PROVED. -/
theorem alphaStage_inclKS (i : ℕ) {h : K} (s : KS K S₀) (hs : s ^ 2 = algebraMap K (KS K S₀) h)
    (hs0 : s ≠ 0) {Δ : Type} [CommGroup Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef i)ˣ) :
    alphaStage i (inclKS hS s) (inclKS_sq hS hs) (inclKS_ne_zero hS hs0)
        (π.comp (inflMap K hS).toMonoidHom) ψ =
      (alphaStage i s hs hs0 π ψ).comp (inflMap K hS).toMonoidHom := by
  ext τ
  simp only [alphaStage, charMul_apply, MonoidHom.comp_apply]
  rw [quadChar_inclKS]
  rfl

/-! ### The address character of the universal relaxed family -/

section Univ

variable {ℓ : ℕ} {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (U : RelaxedUnivPres C D F Ψ) (x : Addr F.b) (s : ℕ)

/-- **The specialisation of the universal family character at `x` is the inflated stage
character** of any square root of `h_x` over a smaller support (tex 2768–2772, 2789–2794).
Kind: PROVED. -/
theorem alphaAt_eq_inflate (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) {S₀' : Set (HeightOneSpectrum (𝓞 C.K))} (hP : S₀' ⊆ U.S₀ s)
    (sh : KS C.K S₀') (hsh : sh ^ 2 = algebraMap C.K (KS C.K S₀') ((F.h x : ℤ) : C.K))
    (hsh0 : sh ≠ 0) (π : GKS C.K S₀' →* Multiplicative (ZMod (2 ^ (2 * s))))
    (hπ : π.comp (inflMap C.K hP).toMonoidHom = U.ξ s) :
    alphaAt U x s (U.famCharR s sq hsq hsq0) =
      (alphaStage s sh hsh hsh0 π (U.ψf s s)).comp (inflMap C.K hP).toMonoidHom := by
  rw [← alphaStage_inclKS hP s sh hsh hsh0 π (U.ψf s s), hπ]
  ext σ
  exact congrArg Units.val (ZInQ.Contrib.OneProof.MsFamilySelmer.signEval_famChar_alphaStage F sq
    hsq hsq0 s (U.ξ s) (U.ψf s s) x (inclKS hP sh) (inclKS_sq hP hsh) (inclKS_ne_zero hP hsh0) σ)

end Univ

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
