import ZInQKernel.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPAsm

/-!
# Rank 10, b′ at `P₀`: the corrected switch at the chain places (checkpoint 1)

Manuscript `diophantine_zq.tex`, tex 3470–3498 (the unramified condition at the places of the
chain), at a staged presentation `P` (address 0 in the rank-10 application, but nothing here uses
the address): the strict morphism of complexes
`selCx (midΔg) ⟶ selCx (suppDataS … ∅) = stagedCx P s ∅` from the shared `plSwitch`, with the
stage modules `famX P s s` (free of finite rank over the self-injective stage ring, hence
injective), the inclusions `urId` and the splits `famEU P s s` (`famEU_i`).

* `famX_injective` (PROVED): the unramified representations are injective stage modules.
* `plSwitchP` (definition): the corrected switch into `stagedCx P s ∅`.
* `nP` (definition): the no-chain record built from a staged presentation's own fields, for the
  coefficient-level `b′` files, which read a presentation only through
  `S₀ / full / Cc / sh / hs / hs0 / ψf / hψf / hψoff / xiConj / alphaF`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open NumberField IsDedekindDomain ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {D : RCData ℓ} {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) (s : ℕ)

/-- The stage ring is injective over itself (a1-T's `stageRing_baer`). PROVED. -/
theorem stageRing_injective : Module.Injective (StageRing s) (StageRing s) :=
  Module.Baer.injective (ZInQ.Contrib.OneProof.Ms7Mx.SPW.stageRing_baer s)

/-- **The unramified representations at the chain places are injective stage modules**: free of
finite rank over the self-injective stage ring. PROVED. -/
theorem famX_injective (j : P.ι × Bool) :
    Module.Injective (StageRing s) (famX P s s j).V := by
  have : Module.Injective (StageRing s) (StageRing s) := stageRing_injective s
  have : Module.Finite (StageRing s) (famX P s s j).V := Module.Finite.of_finite
  let b := Module.Free.chooseBasis (StageRing s) (famX P s s j).V
  exact Module.Baer.injective (Module.Baer.of_equiv b.equivFun.symm
    (Module.Baer.of_injective (Module.Injective.pi (StageRing s) fun _ => StageRing s)))

/-- **The corrected switch at the chain places into `stagedCx P s ∅`**: the shared `plSwitch` at
the old conditions `famConds P s s`, the unramified representations `famX P s s`, the inclusions
`urId` and the splits `famEU P s s` (`famEU_i`). Definition. -/
def plSwitchP :
    ZInQ.Contrib.CloudB3RC53.PairedFunctional.GHom
      (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
        (selData (StageRing s) (GKS C.K (P.S s)) (presGv C.K (P.S₀ s) (P.S s) (P.place s))
          (presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (famM P s s)
          (midΔg C.K (P.S s) (P.S₀ s) (famConds P s s) (P.place s) (famX P s s)
            (fun j => urId (P.hS s) (StageRing s)
              (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s
                (P.alphaF s s)) (newPlace (P.place s j) (P.hwp s j)))
            (fun j => urId_compat (P.hS s) (StageRing s)
              (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s
                (P.alphaF s s)) (P.place s j) (P.hwp s j)))))
      (stagedCx P s ∅) := by
  have : ∀ j, Module.Injective (StageRing s) (famX P s s j).V := famX_injective P s
  exact plSwitch C.K (P.S s) (P.S₀ s) (famConds P s s) (P.place s) (famX P s s) _ _
    (famEU P s s) (famEU_i P s s)

/-- **The no-chain record of a staged presentation at the address `0`**: the `b′` coefficient
files read a presentation only through these fields, so the staged presentation's own data give
a `NoChainPres` once its supports are the no-chain supports (`hS₀`, which is `rfl` at an address
package of the address `0`). Definition. -/
def nP (P : StagedPresentation C D Fam 0 Ψ)
    (hS₀ : ∀ s, P.S₀ s = ZInQ.Contrib.OneProof.Ms7E9.supp0 C Fam 0 Ψ s) :
    ZInQ.Contrib.OneProof.Ms7E9.NoChainPres C D Fam 0 Ψ :=
  ⟨P.r, P.hr, P.hgen, P.S₀, hS₀, P.full, P.Cc, P.sh, P.hs, P.hs0, P.ψf, P.hψf, P.hψoff, P.xiConj⟩

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- The stage characters of `nP` are the presentation's own (definitional). PROVED. -/
theorem nP_alphaF (P : StagedPresentation C D Fam 0 Ψ)
    (hS₀ : ∀ s, P.S₀ s = ZInQ.Contrib.OneProof.Ms7E9.supp0 C Fam 0 Ψ s) (s s' : ℕ) :
    (nP P hS₀).alphaF s s' = P.alphaF s s' :=
  rfl

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- The supports of `nP` are the presentation's own (definitional). PROVED. -/
theorem nP_S₀ (P : StagedPresentation C D Fam 0 Ψ)
    (hS₀ : ∀ s, P.S₀ s = ZInQ.Contrib.OneProof.Ms7E9.supp0 C Fam 0 Ψ s) (s : ℕ) :
    (nP P hS₀).S₀ s = P.S₀ s :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0