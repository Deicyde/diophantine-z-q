import ZInQKernel.Contrib.OneProof.RC.KSplit.Seed

/-!
# A positive two-prime coefficient test for the restricted converse

Work in the coefficient ring itself, modulo `2𝒪`. At a good prime with
`p + 1 - aₚ` divisible by four but not eight, the trace comparison determines
the normalized coefficient at `pq` rather than just contradicting its vanishing.
The trace calculation uses integrality of the corrected series `H`, which
includes integrality of `a(pq)/4` at a fresh `q`. The determinant-block
version also uses ordinary integrality of the singleton `a(p)/2`.
-/

namespace ZInQ.Manuscript.RC.KSplit

variable {L : Type*} [Field L] [CharZero L] {O : Subring L}
variable {a η : ℕ → L} {p q S : ℕ} {ψ : L} {ap : ℤ}

/-- At a different prime, both unary corrections vanish. -/
theorem hp_at_fresh_prime (η a : ℕ → L) (S : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) : Hp a η S p q = a (p * q) / 4 := by
  have hnd : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
  have hz : unaryTheta η S p q = 0 :=
    unaryTheta_eq_zero η S fun m _ hm => hnd ⟨m ^ 2, hm.symm⟩
  rw [Hp, unaryTheta_one_p η S hq, hz, Bp_of_not_dvd hnd]
  ring

omit [CharZero L] in
private theorem odd_mul_sub_mem {m : ℤ} (hm : Odd m) {x : L} (hx : x ∈ O) :
    InTwoO O ((m : L) * x - x) := by
  obtain ⟨n, rfl⟩ := hm
  refine ⟨n * x, O.mul_mem (intCast_mem O n) hx, ?_⟩
  push_cast
  ring

private theorem shell_at_cube_mod_two [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (h4 : (4 : ℤ) ∣ ap - p - 1) (h8 : ¬ (8 : ℤ) ∣ ap - p - 1)
    (hrec : ShellRecurrence a (η p) ψ ap p) (ha1 : a 1 = 1)
    (hψ : ψ = η p * ((legendreSym p (-1) : ℤ) : L)) (hpS : Nat.Coprime p S)
    (hη : η p ∈ O) : InTwoO O (Hp a η S p (p ^ 3) - η p ^ 2) := by
  obtain ⟨d, hd⟩ := h4
  have hdo : Odd d := by
    apply Int.not_even_iff_odd.mp
    rintro ⟨r, hr⟩
    exact h8 ⟨r, by rw [hd, hr]; ring⟩
  have hm := (odd_ap_sub_one (hp.out.odd_of_ne_two hp2) hd).mul hdo
  have hdL : (ap : L) - p - 1 = 4 * d := by exact_mod_cast hd
  rw [Hp_p_cube hrec ha1 hψ hpS, hdL]
  convert odd_mul_sub_mem hm (O.pow_mem hη 2) using 1
  push_cast
  ring

omit [CharZero L] in
/-- Only the one trace value is needed for this comparison. -/
private theorem trace_mod_two {X : ℕ → L} {t d : L} (hX : ∀ n, X n ∈ O)
    (htrace : t = thetaMul X (p ^ 3) + d)
    (hHecke : InTwoO O (t - thetaMul X (p ^ 2 * q))) (hd : InTwoO O d) :
    InTwoO O (X (p ^ 3) - X (p ^ 2 * q)) := by
  have hm := (((thetaMul_sub_self_inTwoO hX (p ^ 3)).neg.add hHecke).add
    (thetaMul_sub_self_inTwoO hX (p ^ 2 * q))).sub hd
  convert hm using 1
  rw [htrace]
  ring

/-- The normalized coefficient of the two-prime product is congruent to the
phase at `p`. This uses neither an absence of unit seeds nor an improved
lower bound at `pq`. -/
theorem pair_coefficient_congruence [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (h4 : (4 : ℤ) ∣ ap - p - 1) (h8 : ¬ (8 : ℤ) ∣ ap - p - 1)
    (hrec : ShellRecurrence a (η p) ψ ap p) (ha1 : a 1 = 1)
    (hψ : ψ = η p * ((legendreSym p (-1) : ℤ) : L)) (hpS : Nat.Coprime p S)
    (hη : η p ∈ O) (hηinv : (η p)⁻¹ ∈ O) (hη0 : η p ≠ 0)
    (hq : q.Prime) (hne : q ≠ p) (hH : ∀ n, Hp a η S p n ∈ O)
    {t d : L} (htrace : t = thetaMul (Hp a η S p) (p ^ 3) + d)
    (hHecke : InTwoO O (t - thetaMul (Hp a η S p) (p ^ 2 * q))) (hd : InTwoO O d) :
    InTwoO O (a (p * q) / 4 - η p) := by
  have h0 := shell_at_cube_mod_two hp2 h4 h8 hrec ha1 hψ hpS hη
  have h1 := trace_mod_two hH htrace hHecke hd
  have h2 := (h0.sub h1).mul_left hηinv
  rw [Hp_p_sq_mul hrec hq hne] at h2
  have hx := hH q
  rw [hp_at_fresh_prime η a S hp.out hq hne] at hx
  obtain ⟨d', hd'⟩ := h4
  have h3 := odd_mul_sub_mem (odd_ap_sub_one (hp.out.odd_of_ne_two hp2) hd') hx
  have h4' : InTwoO O ((((ap - 1 : ℤ) : L) * (a (p * q) / 4)) - η p) := by
    convert h2 using 1
    push_cast
    field_simp
    ring
  convert h4'.sub h3 using 1
  ring

/-- A residue congruent to a unit cannot come from a coefficient in `8𝒪`.
This does not require `𝒪/2𝒪` to be a field. -/
theorem not_eight_of_pair_congruence {c u : L} (hhalf : (2 : L)⁻¹ ∉ O)
    (hu : u ≠ 0) (hui : u⁻¹ ∈ O) (hc : InTwoO O (c / 4 - u)) :
    ¬ ∃ y ∈ O, c = 8 * y := by
  rintro ⟨y, hy, rfl⟩
  obtain ⟨z, hz, he⟩ := hc
  have h : 2 * (y - z) = u := by linear_combination he
  apply hhalf
  have heq : (y - z) * u⁻¹ = (2 : L)⁻¹ := by
    apply mul_left_cancel₀ two_ne_zero
    rw [← mul_assoc, h, mul_inv_cancel₀ hu, mul_inv_cancel₀ two_ne_zero]
  exact heq ▸ O.mul_mem (O.sub_mem hy hz) hui

/-- The determinant identity gives the trace error using ordinary integrality
at the singleton. No hypothesis at all on the pair reading is used. -/
theorem pair_coefficient_of_blocks [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (h4 : (4 : ℤ) ∣ ap - p - 1) (h8 : ¬ (8 : ℤ) ∣ ap - p - 1)
    (hrec : ShellRecurrence a (η p) ψ ap p) (ha1 : a 1 = 1)
    (hψ : ψ = η p * ((legendreSym p (-1) : ℤ) : L)) (hpS : Nat.Coprime p S)
    (hη1 : η 1 = 1) (hηO : ∀ n, η n ∈ O) (hηinv : (η p)⁻¹ ∈ O) (hη0 : η p ≠ 0)
    (hq : q.Prime) (hne : q ≠ p) (hH : ∀ n, Hp a η S p n ∈ O)
    (hb : Bp a (η p) p 1 ∈ O) {df : ℕ → L} {δB δ1 δp t : L}
    (hdf : DphiBlocks df a η S p δB δ1 δp) (heq : δB = δp) (hδ : δp ∈ O)
    (hdiff : InTwoO O (δp - δ1)) (htrace : t = thetaMul (Hp a η S p) (p ^ 3) + df p)
    (hHecke : InTwoO O (t - thetaMul (Hp a η S p) (p ^ 2 * q))) :
    InTwoO O (a (p * q) / 4 - η p) :=
  pair_coefficient_congruence hp2 h4 h8 hrec ha1 hψ hpS (hηO p) hηinv hη0 hq hne
    hH htrace hHecke (dphi_p_inTwoO_of_det hp.out hη1 hηO hdf heq hδ hdiff hb hH)

end ZInQ.Manuscript.RC.KSplit
