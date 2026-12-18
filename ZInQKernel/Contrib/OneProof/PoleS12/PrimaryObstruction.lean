import ZInQKernel.Contrib.OneProof.CasselsIV.Glue

/-!
# The only primary obstruction when the two-Selmer group has order eight

A locally soluble class with no rational representative forces the rational
point group to be finite by complete descent. Hence the two-torsion of the
Tate–Shafarevich group has order exactly two. With Cassels's pairing the
entire two-primary group is then one copy of `ℚ₂/ℤ₂`, with no finite factor.
No finiteness assertion about the Tate–Shafarevich group is presumed.
-/

namespace ZInQ.Manuscript.PoleS12.PrimeExtension

open ZInQ.Cofinite SelmerTwoPower PoleRC

private theorem finite_of_all_torsion (A : Type) [AddCommGroup A] [AddGroup.FG A]
    (h : ∀ a : A, IsOfFinAddOrder a) : Finite A := by
  obtain ⟨r, T, _, hT, ⟨e⟩⟩ := Fam.exists_addEquiv_pi_int_prod_finite A
  have hf : ∀ a : A, (e a).1 = 0 := by
    intro a
    obtain ⟨m, hm, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h a)
    exact Fam.fst_eq_zero_of_nsmul_eq_zero hm.ne' (by rw [← map_nsmul, hma, map_zero])
  exact Finite.of_injective (fun a => (e a).2) fun a b hab =>
    e.injective (Prod.ext ((hf a).trans (hf b).symm) hab)

/-- The two-torsion calculation needs only the genuine descent sequence,
not Cassels's alternating pairing. -/
theorem sha_torsion_card (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hpt : Finite E.toAffine.Point) (h2 : Nat.card (tors E.toAffine.Point 2) = 4)
    (hs : Nat.card (selmerAt E 1) = 8) :
    Nat.card (tors (AddCommGroup.primaryComponent (sha E) 2) 2) = 2 := by
  rw [Fam.selmerAt_eq] at hs
  rw [Fam.sha_eq]
  have hf := Nat.finite_of_card_ne_zero (show Nat.card (Fam.selmerAt E 1) ≠ 0 by omega)
  have hc := Fam.card_selmerAt_eq_mul E 1 hf
  rw [hs, ← Nat.card_congr (Fam.torsShaTwoEquiv E 1), card_quotient_nsmul_range_eq_card_tors,
    pow_one, h2] at hc
  change Nat.card (tors (Fam.shaTwo E) 2) = 2
  omega

private theorem trivial_of_no_two_torsion {A : Type} [AddCommGroup A]
    (hp : IsPPrimary 2 A) (h : Nat.card (tors A 2) = 1) : Subsingleton A := by
  have ht := (Nat.card_eq_one_iff_unique.mp h).1
  have kill : ∀ x : A, 2 • x = 0 → x = 0 := by
    intro x hx
    exact congrArg Subtype.val (ht.elim (⟨x, mem_tors.mpr hx⟩ : tors A 2) 0)
  have hzero : ∀ x : A, x = 0 := by
    intro x
    obtain ⟨n, hn⟩ := hp x
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ, mul_nsmul] at hn
      exact ih (kill _ hn)
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

/-- Square finite part and two elements killed by two force a single
Prüfer group, not merely corank one up to a finite group. -/
theorem primary_equiv (E : WeierstrassCurve ℚ) (hc : CasselsTateSquare E)
    (ht : Nat.card (tors (AddCommGroup.primaryComponent (sha E) 2) 2) = 2) :
    Nonempty (AddCommGroup.primaryComponent (sha E) 2 ≃+ Q2Z2) := by
  let A := AddCommGroup.primaryComponent (sha E) 2
  have hp : IsPPrimary 2 A := by
    intro x
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    exact ⟨k, Subtype.ext hk⟩
  have ht' : Nat.card (tors A 2) = 2 := ht
  have hf := Nat.finite_of_card_ne_zero (show Nat.card (tors A 2) ≠ 0 by omega)
  obtain ⟨t, F, _, hF, ⟨e⟩⟩ := exists_addEquiv_of_isPPrimary A hp hf
  obtain ⟨s, hs⟩ := hc t F e
  have hcount := card_tors_of_addEquiv e 1
  rw [pow_one, one_mul, ht', hs] at hcount
  obtain ⟨rfl, h1⟩ := Fam.two_pow_mul_sq_eq_two hcount.symm
  have hpF : IsPPrimary 2 F := by
    intro f
    obtain ⟨k, hk⟩ := hp (e.symm (0, f))
    apply_fun e at hk
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at hk
    exact ⟨k, congrArg Prod.snd hk⟩
  have htF : Subsingleton F := trivial_of_no_two_torsion hpF (by rw [hs, h1, one_mul])
  have hu : Unique F := ⟨⟨0⟩, fun _ => htF.elim _ _⟩
  exact ⟨(e.trans AddEquiv.prodUnique).trans (AddEquiv.funUnique (Fin 1) _)⟩

/-- The elementary obstruction, stated on the genuine groups. -/
def Defect (m : ℕ) : Prop :=
  0 < m ∧ Squarefree m ∧ m % 12 = 11 ∧ Nat.card (selmerAt (curve m) 1) = 8 ∧
    Finite (curve (m : ℚ)).toAffine.Point ∧
    Nat.card (tors (AddCommGroup.primaryComponent (sha (curve m)) 2) 2) = 2

/-- The narrower obstruction after applying Cassels's theorem. -/
def Exceptional (m : ℕ) : Prop :=
  Defect m ∧ SelmerCorankOne (curve m) ∧
    Nonempty (AddCommGroup.primaryComponent (sha (curve m)) 2 ≃+ Q2Z2)

/-- A failure to represent even one local class forces `Defect`, unconditionally. -/
theorem defect_of_failure {m : ℕ} (hm : 0 < m) (hsf : Squarefree m) (h12 : m % 12 = 11)
    (h8 : (SelM m).ncard = 8) {b : ℤ} (hb : (b, 1) ∈ SelM m) (hf : ¬ LocM ℚ m b 1) :
    Defect m := by
  have h0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have := PoleRC.curve_isElliptic h0
  have hg := mordellWeilM m hm hsf h12
  have hpt : Finite (curve (m : ℚ)).toAffine.Point := by
    refine finite_of_all_torsion _ fun P => by_contra fun hP => hf ?_
    exact descentGlueM m hm hsf h12 hg ⟨P, hP⟩ h8 (b, 1) hb
  have hsel := (kummerSelmerM_proof m hm hsf).trans h8
  exact ⟨hm, hsf, h12, hsel, hpt, sha_torsion_card _ hpt (card_ker_two_nsmul_eq_four_M h0) hsel⟩

/-- Cassels's input is only used at the last step: the finite factor cannot
account for the extra class. -/
theorem Defect.exceptional {m : ℕ} (h : Defect m) (hc : CasselsIVThm11Elliptic) :
    Exceptional m := by
  obtain ⟨hm, hsf, h12, hsel, _, ht⟩ := id h
  have hpair := casselsTatePairingCurvesPS_of_casselsIV hc
  have h8 := (kummerSelmerM_proof m hm hsf).symm.trans hsel
  exact ⟨h, lemma54At_of_casselsTatePairingPS hpair m hm hsf h12 h8,
    primary_equiv _ (casselsTateSquare_of_pairingPS _ (hpair m hm hsf h12)) ht⟩

end ZInQ.Manuscript.PoleS12.PrimeExtension

#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.primary_equiv
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.defect_of_failure
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.Defect.exceptional
