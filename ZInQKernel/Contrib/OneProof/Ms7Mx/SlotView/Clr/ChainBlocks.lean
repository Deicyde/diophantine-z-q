import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.FamCone

/-!
# (R3 · step 3, part A) The blocks of the transferred chain model

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5424: "the graded model of (5.6) is
`C_old ⊕ ⊕_q Q_q` with an upper triangular differential", `B₀ = A = diag(A_q)`, `T₀ = 0`) and the
iterated cone bases (tex 4185–4193).

For main's chain of switches (`CMChainData`, `cmState`, CommonCoordinate15Chain) over any
coefficient ring, this file reads the final model in the coordinates
`old ⊕ (Fin n × NS)` (the old summands, then the two-place disks of the steps):

* `splitLast`, `chainIdx1`, `chainIdx2` (definitions): the re-indexings `old ⊕ (Fin n × NS) ≃ cD1`,
  `≃ cD2` built from main's `chE1`, `chE2`;
* `ChainMat.blk0_disk`, `ChainMat.blk1_disk_old` (PROVED): the disk rows of degree `0 → 1` and the
  disk-row / old-column block of degree `1 → 2` vanish (`Y = 0`, `T = 0`);
* `ChainMat.blk1_disk_disk` (PROVED): if the off-diagonal blocks `Q_i` vanish on the disk rows of
  the earlier steps, the disk block is block diagonal with the steps' blocks `B_i`;
* `relModelA_Q_apply`, `relRetractA_p_i_two` (PROVED): the off-diagonal block of a cone model is
  `p ∘ offDiag ∘ i`, and the cone retract sends old degree-two elements to old coordinates;
* `chainIncl` (definition), `cmState_p_chainIncl_disk` (PROVED): elements of the first complex
  have zero disk coordinates in every later model;
* **`cmState_d0_disk`, `cmState_d1_disk_old`, `cmState_d1_disk_disk`** (PROVED): the final state's
  `Y = 0`, `T = 0`, and its disk block is `diag(twoPlaceBlock …)` provided the switches'
  off-diagonal maps land in the image of the first complex (`ChainOffDiagBase`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open Matrix
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (twoPlaceBlock)
open ZInQ.Manuscript.RC.Local (twoSingCx)

/-! ### Re-indexing the chain model by steps -/

section Index

/-- `Fin (n+1) × NS ≃ (Fin n × NS) ⊕ NS`: the last step split off. Kind: definition. -/
def splitLast (n : ℕ) : Fin (n + 1) × NS ≃ (Fin n × NS) ⊕ NS :=
  (Equiv.prodCongr (finSumFinEquiv.symm : Fin (n + 1) ≃ Fin n ⊕ Fin 1) (Equiv.refl NS)).trans
    ((Equiv.sumProdDistrib (Fin n) (Fin 1) NS).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd NS (Fin 1))))

theorem splitLast_castSucc (n : ℕ) (j : Fin n) (a : NS) :
    splitLast n (Fin.castSucc j, a) = Sum.inl (j, a) := by
  simp [splitLast]

theorem splitLast_last (n : ℕ) (a : NS) : splitLast n (Fin.last n, a) = Sum.inr a := by
  simp [splitLast]

variable (m0 m1 m2 : ℕ)

/-- The degree-one index of the chain model by steps: `old ⊕ (Fin n × NS) ≃ cD1 m0 m1 n`.
Kind: definition. -/
def chainIdx1 : ∀ n : ℕ, (Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ (Fin n × NS) ≃ cD1 m0 m1 n
  | 0 => Equiv.sumEmpty _ _
  | n + 1 => (Equiv.sumCongr (Equiv.refl _) (splitLast n)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr (chainIdx1 n) (Equiv.refl NS)).trans (chE1 m0 m1 n)))

/-- The degree-two index of the chain model by steps: `old ⊕ (Fin n × NS) ≃ cD2 m1 m2 n`.
Kind: definition. -/
def chainIdx2 : ∀ n : ℕ, (Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ (Fin n × NS) ≃ cD2 m1 m2 n
  | 0 => Equiv.sumEmpty _ _
  | n + 1 => (Equiv.sumCongr (Equiv.refl _) (splitLast n)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr (chainIdx2 n) (Equiv.refl NS)).trans (chE2 m1 m2 n)))

variable {m0 m1 m2}

theorem chE1_symm_old (n : ℕ) (o : Fin m0 ⊕ Unit ⊕ Fin m1) :
    (chE1 m0 m1 n).symm (chainIdx1 m0 m1 (n + 1) (Sum.inl o)) =
      Sum.inl (chainIdx1 m0 m1 n (Sum.inl o)) := by
  simp [chainIdx1]

theorem chE1_symm_castSucc (n : ℕ) (j : Fin n) (a : NS) :
    (chE1 m0 m1 n).symm (chainIdx1 m0 m1 (n + 1) (Sum.inr (Fin.castSucc j, a))) =
      Sum.inl (chainIdx1 m0 m1 n (Sum.inr (j, a))) := by
  simp [chainIdx1, splitLast_castSucc]

theorem chE1_symm_last (n : ℕ) (a : NS) :
    (chE1 m0 m1 n).symm (chainIdx1 m0 m1 (n + 1) (Sum.inr (Fin.last n, a))) = Sum.inr a := by
  simp [chainIdx1, splitLast_last]

theorem chE2_symm_old (n : ℕ) (o : Fin m1 ⊕ Unit ⊕ Fin m2) :
    (chE2 m1 m2 n).symm (chainIdx2 m1 m2 (n + 1) (Sum.inl o)) =
      Sum.inl (chainIdx2 m1 m2 n (Sum.inl o)) := by
  simp [chainIdx2]

theorem chE2_symm_castSucc (n : ℕ) (j : Fin n) (a : NS) :
    (chE2 m1 m2 n).symm (chainIdx2 m1 m2 (n + 1) (Sum.inr (Fin.castSucc j, a))) =
      Sum.inl (chainIdx2 m1 m2 n (Sum.inr (j, a))) := by
  simp [chainIdx2, splitLast_castSucc]

theorem chE2_symm_last (n : ℕ) (a : NS) :
    (chE2 m1 m2 n).symm (chainIdx2 m1 m2 (n + 1) (Sum.inr (Fin.last n, a))) = Sum.inr a := by
  simp [chainIdx2, splitLast_last]

end Index

/-! ### The disk blocks of the matrix data of a chain -/

namespace ChainMat

variable {R : Type} [CommRing R] {m0 m1 m2 : ℕ} (c : ChainMat R m0 m1 m2)

/-- **`Y = 0`**: the disk rows of the degree-`0 → 1` model vanish. Kind: PROVED. -/
theorem blk0_disk : ∀ (n : ℕ) (j : Fin n) (a : NS) (k : Fin m0),
    c.blk0 n (chainIdx1 m0 m1 n (Sum.inr (j, a))) k = 0
  | 0, j, _, _ => j.elim0
  | n + 1, j, a, k => by
    change fromRows (c.blk0 n) (0 : Matrix NS (Fin m0) R)
      ((chE1 m0 m1 n).symm (chainIdx1 m0 m1 (n + 1) (Sum.inr (j, a)))) k = 0
    induction j using Fin.lastCases with
    | last => rw [chE1_symm_last]; rfl
    | cast j => rw [chE1_symm_castSucc]; exact blk0_disk n j a k

/-- **`T = 0`**: the disk-row / old-column block of the degree-`1 → 2` model vanishes.
Kind: PROVED. -/
theorem blk1_disk_old : ∀ (n : ℕ) (j : Fin n) (a : NS) (o : Fin m0 ⊕ Unit ⊕ Fin m1),
    c.blk1 n (chainIdx2 m1 m2 n (Sum.inr (j, a))) (chainIdx1 m0 m1 n (Sum.inl o)) = 0
  | 0, j, _, _ => j.elim0
  | n + 1, j, a, o => by
    change fromBlocks (c.blk1 n) (c.Q n) 0 (c.B n)
      ((chE2 m1 m2 n).symm (chainIdx2 m1 m2 (n + 1) (Sum.inr (j, a))))
      ((chE1 m0 m1 n).symm (chainIdx1 m0 m1 (n + 1) (Sum.inl o))) = 0
    rw [chE1_symm_old]
    induction j using Fin.lastCases with
    | last => rw [chE2_symm_last]; rfl
    | cast j => rw [chE2_symm_castSucc]; exact blk1_disk_old n j a o

/-- **The disk block is block diagonal** when the off-diagonal blocks `Q_i` vanish on the disk
rows of the earlier steps: its `(j, j')` block is `B_j` if `j = j'` and zero otherwise.
Kind: PROVED. -/
theorem blk1_disk_disk (N : ℕ)
    (hQ : ∀ i < N, ∀ (j : Fin i) (a a' : NS), c.Q i (chainIdx2 m1 m2 i (Sum.inr (j, a))) a' = 0) :
    ∀ (n : ℕ), n ≤ N → ∀ (j j' : Fin n) (a a' : NS),
      c.blk1 n (chainIdx2 m1 m2 n (Sum.inr (j, a))) (chainIdx1 m0 m1 n (Sum.inr (j', a'))) =
        if j = j' then c.B j a a' else 0
  | 0, _, j, _, _, _ => j.elim0
  | n + 1, hn, j, j', a, a' => by
    change fromBlocks (c.blk1 n) (c.Q n) 0 (c.B n)
      ((chE2 m1 m2 n).symm (chainIdx2 m1 m2 (n + 1) (Sum.inr (j, a))))
      ((chE1 m0 m1 n).symm (chainIdx1 m0 m1 (n + 1) (Sum.inr (j', a')))) = _
    induction j using Fin.lastCases with
    | last =>
      induction j' using Fin.lastCases with
      | last =>
        rw [chE2_symm_last, chE1_symm_last]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      | cast j' =>
        rw [chE2_symm_last, chE1_symm_castSucc]
        split_ifs with h
        · exact absurd h.symm (Fin.castSucc_ne_last j')
        · rfl
    | cast j =>
      induction j' using Fin.lastCases with
      | last =>
        rw [chE2_symm_castSucc, chE1_symm_last]
        split_ifs with h
        · exact absurd h (Fin.castSucc_ne_last j)
        · exact hQ n (by omega) j a a'
      | cast j' =>
        rw [chE2_symm_castSucc, chE1_symm_castSucc]
        refine (blk1_disk_disk N hQ n (by omega) j j' a a').trans ?_
        split_ifs with h1 h2 h2
        · subst h1
          rfl
        · exact absurd (congrArg Fin.castSucc h1) h2
        · exact absurd (Fin.castSucc_injective n h2) h1
        · rfl

end ChainMat

/-! ### The off-diagonal block of a cone model and the old part of its retract -/

section ConeModel

variable {A : Type} [CommRing A]

/-- The off-diagonal map of a triangular inclusion is the off-diagonal map of the extension.
Kind: PROVED. -/
theorem triIncl_offDiag (X Q : GCx A) (δ : ∀ a b : ℤ, a + 1 = b → Q.X a →ₗ[A] X.X b)
    (hδ : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c) (q : Q.X a),
      X.d b c hbc (δ a b hab q) + δ b c hbc (Q.d a b hab q) = 0)
    (a b : ℤ) (h : a + 1 = b) (y : Q.X a) :
    (triIncl X Q δ hδ).offDiag a b h (triQEquiv X Q δ hδ a y) = δ a b h y := by
  set E := triIncl X Q δ hδ
  have hd : (triCx X Q δ hδ).d a b h ((0, y) : X.X a × Q.X a) =
      E.i.f b b rfl (δ a b h y) + ((triQEquiv X Q δ hδ b (Q.d a b h y) : E.Qc b) :
        (triCx X Q δ hδ).X b) := by
    rw [triCx_d_apply, map_zero, zero_add]
    refine Prod.ext ?_ ?_
    · change δ a b h y = δ a b h y + 0
      rw [add_zero]
    · change Q.d a b h y = 0 + Q.d a b h y
      rw [zero_add]
  change E.coordP b ((triCx X Q δ hδ).d a b h ((0, y) : X.X a × Q.X a)) = _
  rw [hd, map_add, E.coordP_i, E.coordP_Q, add_zero]

variable {CP CR : GCx A} (E : SplitInclusion CP CR) {D : BlockComplex A}
  (R : GRetract CP D.toGCx) {Q' : GCx A} (RQ : GRetract E.quotientCx Q') {N : Type} [Fintype N]
  [DecidableEq N] (b1 : Module.Basis N A (Q'.X 1)) (b2 : Module.Basis N A (Q'.X 2))

/-- **The off-diagonal block of the cone model** is `p ∘ offDiag ∘ i` on the basis of the
quotient model (tex 5398–5424). Kind: PROVED. -/
theorem relModelA_Q_apply (r : Fin D.m1 ⊕ Unit ⊕ Fin D.m2) (a : N) :
    (relModelA E R RQ b1 b2).Q r a =
      R.p.f 2 2 rfl (E.offDiag 1 2 rfl (RQ.i.f 1 1 rfl (b1 a))) r := by
  change LinearMap.toMatrix (relB1A E R RQ b1) (basisD2 D)
    ((triModelInclA E R RQ).offDiag 1 2 rfl) r a = _
  rw [LinearMap.toMatrix_apply]
  change (Pi.basisFun A (Fin D.m1 ⊕ Unit ⊕ Fin D.m2)).repr
    ((triModelInclA E R RQ).offDiag 1 2 rfl
      (triQEquiv D.toGCx Q' (R.triδ₂ RQ E.offDiag) (R.triδ₂_sq RQ E.offDiag E.offDiag_sq) 1
        (b1 a))) r = _
  rw [triIncl_offDiag]
  rfl

variable (hQ' : ∀ n, n ≠ 1 → n ≠ 2 → Subsingleton (Q'.X n))

include hQ' in
/-- **The cone retract sends old degree-two elements to old coordinates**: the projection of
the relaxed retract sends `i x` to `(p x, 0)` in degree two (tex 5398–5424). Kind: PROVED. -/
theorem relRetractA_p_i_two (x : CP.X 2) :
    (relRetractA E R RQ b1 b2 hQ').p.f 2 2 rfl (E.i.f 2 2 rfl x) =
      (Sum.elim (R.p.f 2 2 rfl x) (0 : N → A) : (relModelA E R RQ b1 b2).toGCx.X 2) := by
  rw [relRetractA, retractOfModelEquiv_p, splitRetract₂_p_iA]
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  exact (relCoordEquivA_two_inl E R RQ b1 b2 hQ' _).symm

end ConeModel

/-! ### The chain -/

section Chain

variable {A : Type} [CommRing A] {ι : Type} [DecidableEq ι] (C : Finset ι → GCx A)
  (E : ∀ (T : Finset ι) (p : ι), SplitInclusion (C T) (C (insert p T))) (ps : ℕ → ι)

/-- The inclusion of the first complex into the complex of step `i`, in degree two.
Kind: definition. -/
def chainIncl : ∀ i : ℕ, (C ∅).X 2 →ₗ[A] (C (chainT ps i)).X 2
  | 0 => LinearMap.id
  | i + 1 => (E (chainT ps i) (ps i)).i.f 2 2 rfl ∘ₗ chainIncl i

/-- **The switches' off-diagonal maps land in the first complex**: the hypothesis that makes the
disk block block diagonal. Kind: definition. -/
def ChainOffDiagBase (n : ℕ) : Prop :=
  ∀ i < n, ∀ y : (E (chainT ps i) (ps i)).Qc 1,
    ∃ x0 : (C ∅).X 2, (E (chainT ps i) (ps i)).offDiag 1 2 rfl y = chainIncl C E ps i x0

variable {C E ps} {m0 m1 m2 n : ℕ} (cd : CMChainData C E m0 m1 m2 ps n)

/-- **Elements of the first complex have zero disk coordinates in every later model.**
Kind: PROVED. -/
theorem cmState_p_chainIncl_disk : ∀ (i : ℕ) (hi : i ≤ n) (x0 : (C ∅).X 2) (j : Fin i)
    (a : NS),
    (cmState cd i hi).R.p.f 2 2 rfl (chainIncl C E ps i x0)
      (chainIdx2 m1 m2 i (Sum.inr (j, a))) = 0
  | 0, _, _, j, _ => j.elim0
  | i + 1, hi, x0, j, a => by
    have e1 : (cmState cd (i + 1) hi).R.p.f 2 2 rfl (chainIncl C E ps (i + 1) x0) =
        (cmEquiv (E (chainT ps i) (ps i)) (cd.RQ i (by omega)) (cmState cd i (by omega)) 2).symm
          (Sum.elim ((cmState cd i (by omega)).R.p.f 2 2 rfl (chainIncl C E ps i x0))
            (0 : NS → A)) := by
      change (retractOfModelEquiv (coneRetract (E (chainT ps i) (ps i)) (cd.RQ i (by omega))
          (cmState cd i (by omega)))
          (cmEquiv (E (chainT ps i) (ps i)) (cd.RQ i (by omega)) (cmState cd i (by omega)))
          (cmEquiv_comm (E (chainT ps i) (ps i)) (cd.RQ i (by omega))
            (cmState cd i (by omega)))).p.f 2 2 rfl
        ((E (chainT ps i) (ps i)).i.f 2 2 rfl (chainIncl C E ps i x0)) = _
      rw [retractOfModelEquiv_p]
      exact congrArg _ (relRetractA_p_i_two _ _ _ _ _ _ _)
    rw [e1]
    change (Sum.elim ((cmState cd i (by omega)).R.p.f 2 2 rfl (chainIncl C E ps i x0))
        (0 : NS → A)) ((chE2 m1 m2 i).symm (chainIdx2 m1 m2 (i + 1) (Sum.inr (j, a)))) = 0
    induction j using Fin.lastCases with
    | last => rw [chE2_symm_last]; rfl
    | cast j =>
      rw [chE2_symm_castSucc]
      exact cmState_p_chainIncl_disk i (by omega) x0 j a

/-- The matrix data of the chain with zero boundaries and coboundaries (only its models and
blocks are read here). Kind: definition. -/
abbrev cdMat : ChainMat A m0 m1 m2 :=
  cd.toChainMat (fun _ => 0) (fun _ => 0)

/-- **The final model's `Y` vanishes.** Kind: PROVED. -/
theorem cmState_d0_disk (j : Fin n) (a : NS) (k : Fin m0) :
    (cmState cd n le_rfl).d0 (chainIdx1 m0 m1 n (Sum.inr (j, a))) k = 0 := by
  rw [← blk0_eq cd (fun _ => 0) (fun _ => 0) n le_rfl]
  exact Clr.ChainMat.blk0_disk (cdMat cd) n j a k

/-- **The final model's `T` vanishes.** Kind: PROVED. -/
theorem cmState_d1_disk_old (j : Fin n) (a : NS) (o : Fin m0 ⊕ Unit ⊕ Fin m1) :
    (cmState cd n le_rfl).d1 (chainIdx2 m1 m2 n (Sum.inr (j, a)))
      (chainIdx1 m0 m1 n (Sum.inl o)) = 0 := by
  rw [← blk1_eq cd (fun _ => 0) (fun _ => 0) n le_rfl]
  exact Clr.ChainMat.blk1_disk_old (cdMat cd) n j a o

/-- The new block of a step of the chain is the two-place block of its Frobenius data.
Kind: PROVED. -/
theorem cdMat_B (i : ℕ) (hi : i < n) :
    (cdMat cd).B i = twoPlaceBlock (cd.Fr i) ((cd.q i : ℕ) : A) (cd.z i) (cd.zi i) := by
  rw [(toChainMat_QVB cd (fun _ => 0) (fun _ => 0) i hi).2.2]
  change (relModelA _ _ _ _ _).B = _
  rw [relModelA_B]
  exact toMatrix_twoSingA (cd.Fr i) (cd.q i) (cd.z i) (cd.zi i)

/-- The off-diagonal blocks vanish on the disk rows of the earlier steps, from
`ChainOffDiagBase`. Kind: PROVED. -/
theorem cdMat_Q_disk (hoff : ChainOffDiagBase C E ps n) (i : ℕ) (hi : i < n) (j : Fin i)
    (a a' : NS) : (cdMat cd).Q i (chainIdx2 m1 m2 i (Sum.inr (j, a))) a' = 0 := by
  rw [(toChainMat_QVB cd (fun _ => 0) (fun _ => 0) i hi).1]
  change (relModelA _ _ _ _ _).Q _ a' = 0
  refine (relModelA_Q_apply _ _ _ _ _ _ _).trans ?_
  obtain ⟨x0, hx0⟩ := hoff i hi ((cd.RQ i hi).i.f 1 1 rfl (twoSingB1A (cd.Fr i) (cd.q i)
    (cd.z i) (cd.zi i) a'))
  rw [hx0]
  exact cmState_p_chainIncl_disk cd i hi.le x0 j a

/-- **The final model's disk block is `diag(twoPlaceBlock …)`** (tex 5420–5424:
`B₀ = A = diag(A_q)`), given `ChainOffDiagBase`. Kind: PROVED. -/
theorem cmState_d1_disk_disk (hoff : ChainOffDiagBase C E ps n) (j j' : Fin n) (a a' : NS) :
    (cmState cd n le_rfl).d1 (chainIdx2 m1 m2 n (Sum.inr (j, a)))
      (chainIdx1 m0 m1 n (Sum.inr (j', a'))) =
      if j = j' then
        twoPlaceBlock (cd.Fr j) ((cd.q j : ℕ) : A) (cd.z j) (cd.zi j) a a'
      else 0 := by
  rw [← blk1_eq cd (fun _ => 0) (fun _ => 0) n le_rfl]
  rw [Clr.ChainMat.blk1_disk_disk (cdMat cd) n
    (fun i hi j a a' => cdMat_Q_disk cd hoff i hi j a a') n le_rfl]
  split_ifs with h
  · subst h
    rw [cdMat_B cd j j.2]
  · rfl

end Chain

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
