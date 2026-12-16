import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ChainBlocks

/-!
# (R3 · step 3, part A) The switches' off-diagonal maps land in the first complex

Manuscript `diophantine_zq.tex`, tex 3494–3498 ("Replacing the unramified condition by the full
condition then gives the singular quotient by a cone of Selmer cones") and Lemma 9.7
(tex 5394–5424). The switch `C_T ⊂ C_{T ∪ {p}}` of main's support complexes (`suppSwitchS`) changes
only the local conditions at the two places above `p`; its complement is the image of the local
complements under the middle inclusion `w ↦ (0, w, 0)` (`selSplitOfCond`). Consequently the
off-diagonal map of the `i`-th switch has zero local-condition coordinates at the places above
the earlier primes, so it lies in the image of the first complex `C_∅`
(`ChainOffDiagBase`, the hypothesis of `ChainBlocks.cmState_d1_disk_disk`).

* `selSplit_coordP_mid`, `selSplit_coordQ_eq_zero`, `selSplit_offDiag_mid` (PROVED): the
  coordinates of the Selmer split along per-place splits, componentwise;
* `MidZero` (definition), `midZero_peel`, `midZero_offDiag`, `midZero_chainIncl` (PROVED);
* **`suppChain_offDiagBase`** (PROVED): `ChainOffDiagBase` for main's support switches along any
  order of new primes (`ps i ∉ chainT ps i`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex

/-! ### The Selmer split along per-place splits, componentwise -/

section SelSplit

variable {k : Type} [CommRing k]
  {GS : Type} [Group GS] [TopologicalSpace GS] [IsTopologicalGroup GS]
  {ι : Type} {Gv : ι → Type} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] {loc : ∀ v, Gv v →ₜ* GS}
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction GS M] [SMulCommClass GS k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul GS M]
  (Δ Δ' : LocalConditions k GS Gv loc M) (Es : ∀ v, SplitInclusion (Δ.U v) (Δ'.U v))
  (compat : ∀ v (n : ℤ) (x : (Δ.U v).X n),
    (Δ'.i v).f n n rfl ((Es v).i.f n n rfl x) = (Δ.i v).f n n rfl x)

/-- The block decomposition of an element of the target Selmer complex, componentwise.
Kind: PROVED. -/
theorem selSplit_decomp (n : ℤ) (y : (selCx (selData k GS Gv loc M Δ')).X n) :
    (selSplitOfCond Δ Δ' Es compat).i.f n n rfl
        ((y.1, fun v => (Es v).coordP n (y.2.1 v), y.2.2) : selT (selData k GS Gv loc M Δ) n) +
      condMid Δ' n (fun v => ((Es v).coordQ n (y.2.1 v) : (Δ'.U v).X n)) = y :=
  Prod.ext (add_zero y.1)
    (Prod.ext (funext fun v => (Es v).decompose n (y.2.1 v)) (add_zero y.2.2))

theorem selSplit_mem_Qc (n : ℤ) (w : ∀ v, (Es v).Qc n) :
    condMid Δ' n (fun v => (w v : (Δ'.U v).X n)) ∈ (selSplitOfCond Δ Δ' Es compat).Qc n :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun v _ => (w v).2)

/-- The `C_P`-coordinate of the Selmer split is the per-place `C_P`-coordinate on the local
conditions. Kind: PROVED. -/
theorem selSplit_coordP_mid (n : ℤ) (y : (selCx (selData k GS Gv loc M Δ')).X n) (v : ι) :
    ((selSplitOfCond Δ Δ' Es compat).coordP n y).2.1 v = (Es v).coordP n (y.2.1 v) := by
  have h1 := SplitInclusion.coordP_i (selSplitOfCond Δ Δ' Es compat) n
    ((y.1, fun v => (Es v).coordP n (y.2.1 v), y.2.2) : selT (selData k GS Gv loc M Δ) n)
  have e2 : (selSplitOfCond Δ Δ' Es compat).coordP n
      (condMid Δ' n (fun v => ((Es v).coordQ n (y.2.1 v) : (Δ'.U v).X n))) = 0 :=
    SplitInclusion.coordP_Q _ n
      ⟨_, selSplit_mem_Qc Δ Δ' Es compat n (fun v => (Es v).coordQ n (y.2.1 v))⟩
  have hx := ((congrArg ((selSplitOfCond Δ Δ' Es compat).coordP n)
    (selSplit_decomp Δ Δ' Es compat n y)).symm.trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) h1 e2).trans (add_zero _))
  exact congrArg (fun z : selT (selData k GS Gv loc M Δ) n => z.2.1 v) hx

/-- The complement coordinate of the Selmer split vanishes when all local complement coordinates
vanish. Kind: PROVED. -/
theorem selSplit_coordQ_eq_zero (n : ℤ) (y : (selCx (selData k GS Gv loc M Δ')).X n)
    (h : ∀ v, (Es v).coordQ n (y.2.1 v) = 0) :
    (selSplitOfCond Δ Δ' Es compat).coordQ n y = 0 := by
  have hw : (fun v => ((Es v).coordQ n (y.2.1 v) : (Δ'.U v).X n)) = 0 :=
    funext fun v => by simp [h v]
  have h1 := SplitInclusion.coordQ_i (selSplitOfCond Δ Δ' Es compat) n
    ((y.1, fun v => (Es v).coordP n (y.2.1 v), y.2.2) : selT (selData k GS Gv loc M Δ) n)
  have h2 : (selSplitOfCond Δ Δ' Es compat).coordQ n
      (condMid Δ' n (fun v => ((Es v).coordQ n (y.2.1 v) : (Δ'.U v).X n))) = 0 := by
    rw [hw, map_zero, map_zero]
  exact ((congrArg ((selSplitOfCond Δ Δ' Es compat).coordQ n)
    (selSplit_decomp Δ Δ' Es compat n y)).symm.trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) h1 h2).trans (add_zero _))

/-- **The off-diagonal map of the Selmer split has zero local-condition coordinate at every place
whose local complement is trivial.** Kind: PROVED. -/
theorem selSplit_offDiag_mid (a b : ℤ) (hab : a + 1 = b)
    (y : (selSplitOfCond Δ Δ' Es compat).Qc a) (v : ι) (hv : Subsingleton ((Es v).Qc a)) :
    ((selSplitOfCond Δ Δ' Es compat).offDiag a b hab y).2.1 v = 0 := by
  change ((selSplitOfCond Δ Δ' Es compat).coordP b
    ((selCx (selData k GS Gv loc M Δ')).d a b hab
      (y : (selCx (selData k GS Gv loc M Δ')).X a))).2.1 v = 0
  rw [selSplit_coordP_mid]
  obtain ⟨w, hw, hwy⟩ := Submodule.mem_map.1 y.2
  have hw0 : w v = 0 :=
    congrArg Subtype.val (Subsingleton.elim
      (⟨w v, Submodule.mem_pi.1 hw v (Set.mem_univ v)⟩ : (Es v).Qc a) 0)
  have hy2 : (y : (selCx (selData k GS Gv loc M Δ')).X a).2.1 v = 0 := by
    rw [← hwy]
    exact hw0
  change (Es v).coordP b ((Δ'.U v).d a b hab
    ((y : (selCx (selData k GS Gv loc M Δ')).X a).2.1 v)) = 0
  rw [hy2, map_zero, map_zero]

end SelSplit

/-! ### Main's support switches -/

section Supp

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable (K : Type) [Field K] [NumberField K] (S₀ S : Set (HeightOneSpectrum (𝓞 K)))
  (k : Type) [CommRing k] [TopologicalSpace k]
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M]
  (Δ : LocalConditions k (GKS K S) (fun v : Places K S₀ => Gloc K v.1)
    (fun v => locMap K S v.1) M)
  {ι : Type} [DecidableEq ι] (place : ι × Bool → Places K S)
  (X : (j : ι × Bool) → TopRep.{0} k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1))
  (EU : ∀ j, SplitInclusion (genuineUq K S k (place j) (X j)) (genuineLq K S k M (place j)))
  [DecidableEq (Places K S₀)]

/-- An element of a support complex with zero local-condition coordinates at the places above
the primes of `R`. Kind: definition. -/
def MidZero (T R : Finset ι) (n : ℤ) (y : (suppCxS K S₀ S k M Δ place X EU T).X n) : Prop :=
  ∀ j : ι × Bool, j.1 ∈ R → y.2.1 (Sum.inr j) = 0

/-- **Peeling one switch**: an element of `C_{T ∪ {p}}` with zero local-condition coordinates
above `p` and above `R` is the image of an element of `C_T` with zero coordinates above `R`.
Kind: PROVED. -/
theorem midZero_peel (T R : Finset ι) (p : ι) (n : ℤ)
    (y : (suppCxS K S₀ S k M Δ place X EU (insert p T)).X n)
    (hy : MidZero K S₀ S k M Δ place X EU (insert p T) (insert p R) n y) :
    ∃ y' : (suppCxS K S₀ S k M Δ place X EU T).X n,
      (suppSwitchS K S₀ S k M Δ place X EU T p).i.f n n rfl y' = y ∧
        MidZero K S₀ S k M Δ place X EU T R n y' := by
  refine ⟨(suppSwitchS K S₀ S k M Δ place X EU T p).coordP n y, ?_, ?_⟩
  · have hQ : (suppSwitchS K S₀ S k M Δ place X EU T p).coordQ n y = 0 := by
      refine selSplit_coordQ_eq_zero (presCondS K S₀ S k M Δ place X EU T)
        (presCondS K S₀ S k M Δ place X EU (insert p T)) (presSplitS K S₀ S k M Δ place X EU T p)
        (presSplitS_compat K S₀ S k M Δ place X EU T p) n y ?_
      intro v
      by_cases h1 : v = Sum.inr (p, false)
      · subst h1
        rw [hy (p, false) (Finset.mem_insert_self p R), map_zero]
      · by_cases h2 : v = Sum.inr (p, true)
        · subst h2
          rw [hy (p, true) (Finset.mem_insert_self p R), map_zero]
        · have hs : Subsingleton ((presSplitS K S₀ S k M Δ place X EU T p v).Qc n) :=
            suppQuotS_sub K S₀ S k M Δ place X EU T p v n h1 h2
          exact Subsingleton.elim _ _
    have hd := (suppSwitchS K S₀ S k M Δ place X EU T p).decompose n y
    rw [hQ, ZeroMemClass.coe_zero, add_zero] at hd
    exact hd
  · intro j hj
    refine (selSplit_coordP_mid (presCondS K S₀ S k M Δ place X EU T)
      (presCondS K S₀ S k M Δ place X EU (insert p T)) (presSplitS K S₀ S k M Δ place X EU T p)
      (presSplitS_compat K S₀ S k M Δ place X EU T p) n y (Sum.inr j)).trans ?_
    rw [hy j (Finset.mem_insert_of_mem hj), map_zero]

omit [DecidableEq (Places K S₀)] in
/-- **The off-diagonal map of the switch at `p` has zero local-condition coordinates above every
`R ∌ p`.** Kind: PROVED. -/
theorem midZero_offDiag (T R : Finset ι) (p : ι) (hpR : p ∉ R)
    (y : (suppSwitchS K S₀ S k M Δ place X EU T p).Qc 1) :
    MidZero K S₀ S k M Δ place X EU T R 2
      ((suppSwitchS K S₀ S k M Δ place X EU T p).offDiag 1 2 rfl y) := by
  intro j hj
  have hjp : j.1 ≠ p := fun h => hpR (h ▸ hj)
  have h1 : (Sum.inr j : Places K S₀ ⊕ (ι × Bool)) ≠ Sum.inr (p, false) := by
    intro h
    exact hjp (congrArg Prod.fst (Sum.inr_injective h))
  have h2 : (Sum.inr j : Places K S₀ ⊕ (ι × Bool)) ≠ Sum.inr (p, true) := by
    intro h
    exact hjp (congrArg Prod.fst (Sum.inr_injective h))
  exact selSplit_offDiag_mid (presCondS K S₀ S k M Δ place X EU T)
    (presCondS K S₀ S k M Δ place X EU (insert p T)) (presSplitS K S₀ S k M Δ place X EU T p)
    (presSplitS_compat K S₀ S k M Δ place X EU T p) 1 2 rfl y (Sum.inr j)
    (suppQuotS_sub K S₀ S k M Δ place X EU T p (Sum.inr j) 1 h1 h2)

/-- **An element of `C_{T_i}` with zero local-condition coordinates above the primes of `T_i` lies
in the image of `C_∅`.** Kind: PROVED. -/
theorem midZero_chainIncl (ps : ℕ → ι) : ∀ (i : ℕ)
    (y : (suppCxS K S₀ S k M Δ place X EU (chainT ps i)).X 2),
    MidZero K S₀ S k M Δ place X EU (chainT ps i) (chainT ps i) 2 y →
      ∃ x0, y = chainIncl (suppCxS K S₀ S k M Δ place X EU)
        (suppSwitchS K S₀ S k M Δ place X EU) ps i x0
  | 0, y, _ => ⟨y, rfl⟩
  | i + 1, y, hy => by
    obtain ⟨y', hy', hz⟩ := midZero_peel K S₀ S k M Δ place X EU (chainT ps i) (chainT ps i)
      (ps i) 2 y hy
    obtain ⟨x0, hx0⟩ := midZero_chainIncl ps i y' hz
    refine ⟨x0, ?_⟩
    rw [← hy', hx0]
    rfl

/-- **`ChainOffDiagBase` for main's support switches** along any order `ps` of new primes.
Kind: PROVED. -/
theorem suppChain_offDiagBase (ps : ℕ → ι) (n : ℕ) (hnew : ∀ i < n, ps i ∉ chainT ps i) :
    ChainOffDiagBase (suppCxS K S₀ S k M Δ place X EU) (suppSwitchS K S₀ S k M Δ place X EU)
      ps n := by
  intro i hi y
  obtain ⟨x0, hx0⟩ := midZero_chainIncl K S₀ S k M Δ place X EU ps i _
    (midZero_offDiag K S₀ S k M Δ place X EU (chainT ps i) (chainT ps i) (ps i) (hnew i hi) y)
  exact ⟨x0, hx0⟩

end Supp

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
