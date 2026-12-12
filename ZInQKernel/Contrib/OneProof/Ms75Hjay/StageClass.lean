import ZInQKernel.Contrib.OneProof.Ms75Final.Post

/-!
# The field `hjay` of base zero, step H3a: cycles of the fibre cone with the same global class

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3912–3919).

On the fibre `t = 0` of the stage Selmer cone of `C_∅` at a positive stage `s`, a degree-one cycle
`(a, u, ℓ)` whose global component has trivial class (`fibCls a = 0`) is a coboundary: the global
part is a coboundary by `fibCls_exact` (with the fibre cochain comparison of the stage), the
unramified part by the injectivity `hinj_proved`, and the remaining local part by the surjectivity
`honto_proved`.

* **`exists_selD_eq_of_fibCls`** (PROVED): the statement above;
* **`exists_selD_eq_sub_of_fibCls`** (PROVED): two degree-one cycles with the same global class
  differ by a coboundary.

Kinds: PROVED. No new hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Hjay

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (stageFibreData)
open ZInQ.Contrib.OneProof.Ms2Heegner (fibCls fibCls_exact FibreCochainComparison)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The differential of the fibre cone in degree `1`, by components. PROVED. -/
theorem selD_one_fibre (s : ℕ) (X : selT (stageFibreData P s) 1) :
    (selCx (stageFibreData P s)).d 1 2 rfl X =
      ((stageFibreData P s).G.d 1 2 rfl X.1, (stageFibreData P s).U.d 1 2 rfl X.2.1,
        (stageFibreData P s).res.f 1 1 rfl X.1 - (stageFibreData P s).ι.f 1 1 rfl X.2.1 -
          (stageFibreData P s).L.d 0 1 rfl X.2.2) :=
  rfl

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The differential of the fibre cone in degree `0` on a triple with zero local component, by
components. PROVED. -/
theorem selD_zero_fibre (s : ℕ) (g : (stageFibreData P s).G.X 0)
    (w : (stageFibreData P s).U.X 0) :
    (selCx (stageFibreData P s)).d 0 1 rfl ((g, w, 0) : selT (stageFibreData P s) 0) =
      ((stageFibreData P s).G.d 0 1 rfl g, (stageFibreData P s).U.d 0 1 rfl w,
        (stageFibreData P s).res.f 0 0 rfl g - (stageFibreData P s).ι.f 0 0 rfl w) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (stageFibreData P s).res.f 0 (1 - 1) _ g - (stageFibreData P s).ι.f 0 (1 - 1) _ w -
    (stageFibreData P s).L.d (0 - 1) (1 - 1) _ 0 = _
  rw [map_zero, sub_zero]
  rfl

/-- **A degree-one cycle of the fibre cone with trivial global class is a coboundary**
(tex 3912–3919). PROVED. -/
theorem exists_selD_eq_of_fibCls (hh : Fam.h x = 1) (Q : StageChainsS P h28 hI hInj G HC)
    {s : ℕ} [NeZero s] (hs : s ∈ G) (hcmp : FibreCochainComparison P s)
    (X : selT (stageFibreData P s) 1) (hX : (selCx (stageFibreData P s)).d 1 2 rfl X = 0)
    (hcls : fibCls P s X.1 = 0) :
    ∃ w : selT (stageFibreData P s) 0, (selCx (stageFibreData P s)).d 0 1 rfl w = X := by
  obtain ⟨a, u, l'⟩ := X
  set l : (stageFibreData P s).L.X 0 := l' with hl'
  rw [selD_one_fibre] at hX
  have ha : (stageFibreData P s).G.d 1 2 rfl a = 0 := congrArg Prod.fst hX
  have hu : (stageFibreData P s).U.d 1 2 rfl u = 0 := congrArg (fun y => y.2.1) hX
  have hl : (stageFibreData P s).res.f 1 1 rfl a - (stageFibreData P s).ι.f 1 1 rfl u -
      (stageFibreData P s).L.d 0 1 rfl l = 0 := congrArg (fun y => y.2.2) hX
  obtain ⟨g, hg⟩ := fibCls_exact P hh s hcmp a ha hcls
  -- the unramified part
  have hres : (stageFibreData P s).res.f 1 1 rfl ((stageFibreData P s).G.d 0 1 rfl g) =
      (stageFibreData P s).L.d 0 1 rfl ((stageFibreData P s).res.f 0 0 rfl g) :=
    ((stageFibreData P s).res.comm 0 1 0 1 rfl rfl rfl rfl g)
  have hιu : (stageFibreData P s).ι.f 1 1 rfl u =
      (stageFibreData P s).L.d 0 1 rfl ((stageFibreData P s).res.f 0 0 rfl g - l) := by
    rw [map_sub, ← hres, hg]
    have h2 := hl
    rw [sub_sub, sub_eq_zero] at h2
    exact eq_sub_of_add_eq h2.symm
  obtain ⟨w, hw⟩ := ZInQ.Contrib.OneProof.Ms2Heegner.FibreStageInputs.hinj_proved Q hs u hu
    ⟨_, hιu⟩
  -- the remaining local part
  set m := l - (stageFibreData P s).res.f 0 0 rfl g + (stageFibreData P s).ι.f 0 0 rfl w
  have hιw : (stageFibreData P s).ι.f 1 1 rfl ((stageFibreData P s).U.d 0 1 rfl w) =
      (stageFibreData P s).L.d 0 1 rfl ((stageFibreData P s).ι.f 0 0 rfl w) :=
    ((stageFibreData P s).ι.comm 0 1 0 1 rfl rfl rfl rfl w)
  have hm : (stageFibreData P s).L.d 0 1 rfl m = 0 := by
    have e : (stageFibreData P s).L.d 0 1 rfl m =
        (stageFibreData P s).L.d 0 1 rfl l -
          (stageFibreData P s).L.d 0 1 rfl ((stageFibreData P s).res.f 0 0 rfl g) +
          (stageFibreData P s).L.d 0 1 rfl ((stageFibreData P s).ι.f 0 0 rfl w) := by
      simp only [m, map_add, map_sub]
    rw [e, ← hιw, hw, hιu, map_sub]
    abel
  obtain ⟨w', hw'0, hw'⟩ := ZInQ.Contrib.OneProof.Ms2Heegner.FibreStageInputs.honto_proved Q hs m hm
  refine ⟨(g, w - w', 0), ?_⟩
  rw [selD_zero_fibre]
  refine Prod.ext hg (Prod.ext ?_ ?_)
  · change (stageFibreData P s).U.d 0 1 rfl (w - w') = u
    rw [map_sub, hw, hw'0, sub_zero]
  · change (stageFibreData P s).res.f 0 0 rfl g - (stageFibreData P s).ι.f 0 0 rfl (w - w') = l
    rw [map_sub, hw']
    simp only [m]
    abel

/-- **Two degree-one cycles of the fibre cone with the same global class differ by a coboundary**
(tex 3912–3919). PROVED. -/
theorem exists_selD_eq_sub_of_fibCls (hh : Fam.h x = 1) (Q : StageChainsS P h28 hI hInj G HC)
    {s : ℕ} [NeZero s] (hs : s ∈ G) (hcmp : FibreCochainComparison P s)
    (X Y : selT (stageFibreData P s) 1) (hX : (selCx (stageFibreData P s)).d 1 2 rfl X = 0)
    (hY : (selCx (stageFibreData P s)).d 1 2 rfl Y = 0) (hcls : fibCls P s X.1 = fibCls P s Y.1) :
    ∃ w : selT (stageFibreData P s) 0, (selCx (stageFibreData P s)).d 0 1 rfl w = X - Y :=
  exists_selD_eq_of_fibCls hh Q hs hcmp (X - Y)
    (((selCx (stageFibreData P s)).d 1 2 rfl).map_sub X Y |>.trans (by rw [hX, hY, sub_zero]))
    (by
      change fibCls P s (X.1 - Y.1) = 0
      rw [map_sub, hcls, sub_self])

end ZInQ.Contrib.OneProof.Ms75Hjay
