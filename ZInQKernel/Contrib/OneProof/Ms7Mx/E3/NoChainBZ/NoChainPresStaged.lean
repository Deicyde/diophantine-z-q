import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ.P0Wrap

/-!
# Rank 10: the no-chain presentation of a staged presentation (the step-A presentation `N′`)
**`noChainPresOfStaged P hS₀`**: the no-chain presentation with the support `S₀ := P.S₀` and the
data `r, Cc, sh, ψf, xiConj` of `P`, given that `P.S₀` is the no-chain support `supp0`. At the chain
address (`hS₀ := fun _ => rfl`) it is the presentation of the chain's step A, which (Sr-first) runs
at the old support of the staged presentation. Kind: definition.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

/-- **The no-chain presentation of a staged presentation.** Definition. -/
def noChainPresOfStaged {ℓ : ℕ} {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {D : ZInQ.Manuscript.RC.RCData ℓ} {F : ZInQ.Manuscript.RC.Family} {x : ZInQ.Manuscript.RC.Addr F.b}
    {Ψ : ZInQ.Manuscript.RC.Wiring.FamilyMovingCharacter C.K ℓ F.Q}
    (P : ZInQ.Manuscript.RC.Wiring.StagedPresentation C D F x Ψ)
    (hS₀ : ∀ s, P.S₀ s = ZInQ.Contrib.OneProof.Ms7E9.supp0 C F x Ψ s) :
    ZInQ.Contrib.OneProof.Ms7E9.NoChainPres C D F x Ψ :=
  ⟨P.r, P.hr, P.hgen, P.S₀, hS₀, P.full, P.Cc, P.sh, P.hs, P.hs0, P.ψf, P.hψf, P.hψoff, P.xiConj⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
