import ZInQKernel.Contrib.OneProof.Marker.DeepIndex

/-! A certificate for the first formal multiple at eleven. -/

namespace ZInQ.Marker

open Assembly Mult WeierstrassCurve.Affine

noncomputable section

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def HasXY (P : genCurve.toAffine.Point) (x y : K0) : Prop :=
  ∃ h : genCurve.toAffine.Nonsingular x y, P = Point.some x y h

private theorem start : HasXY genP0 genX0 genY0 := by
  unfold genP0 Point.mk
  exact ⟨_, rfl⟩

private theorem transportXY {x y u v : K0} (h : genCurve.toAffine.Nonsingular x y)
    (hx : x = u) (hy : y = v) : HasXY (Point.some x y h) u v := by
  subst u v
  exact ⟨h, rfl⟩

private theorem sumXY {P Q : genCurve.toAffine.Point} {x y u v s a b : K0}
    (hp : HasXY P x y) (hq : HasXY Q u v)
    (hne : ¬ (x = u ∧ y = genCurve.toAffine.negY u v))
    (hs : genCurve.toAffine.slope x u y v = s)
    (ha : s^2 - x - u = a) (hb : -(s * (a - x) + y) = b) : HasXY (P + Q) a b := by
  obtain ⟨h, rfl⟩ := hp
  obtain ⟨k, rfl⟩ := hq
  rw [Point.add_some hne]
  apply transportXY
  · rw [hs, addX]
    simpa [genCurve] using ha
  · rw [hs, addY, negAddY, negY, addX]
    simp [genCurve, ha, hb]

private theorem doubleXY {P : genCurve.toAffine.Point} {x y s a b : K0}
    (hp : HasXY P x y) (hy : y ≠ -y)
    (hs : 3 * x^2 - genD^2 = s * (y - -y))
    (ha : s^2 - x - x = a) (hb : -(s * (a - x) + y) = b) : HasXY (P + P) a b := by
  have hy' : y ≠ genCurve.toAffine.negY x y := by simpa [negY, genCurve] using hy
  refine sumXY hp hp (fun h => hy' h.2) ?_ ha hb
  rw [slope_of_Y_ne rfl hy', div_eq_iff (sub_ne_zero.mpr hy')]
  simpa [negY, genCurve, sub_eq_add_neg] using hs

private def s1 : K0 := ⟨-231565 / 14637, 1272149 / 117096⟩
private def x2 : K0 := ⟨57968034441 / 761748512, -46064731145 / 856967076⟩
private def y2 : K0 := ⟨-15820046569543645 / 100347416731296, 89502163621472311 / 802779333850368⟩

private theorem twice : HasXY ((2 : ℤ) • genP0) x2 y2 := by
  rw [show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul, one_zsmul]
  refine doubleXY (s := s1) start ?_ ?_ ?_ ?_
  · intro h
    have := congrArg QuadraticAlgebra.re h
    norm_num [genY0] at this
  · apply QuadraticAlgebra.ext <;> norm_num [genX0, genY0, genD, s1, pow_two]
  · apply QuadraticAlgebra.ext <;> norm_num [s1, genX0, x2, pow_two]
  · apply QuadraticAlgebra.ext <;> norm_num [s1, x2, genX0, genY0, y2]

private def s2 : K0 :=
  ⟨-5820143397756784175460145 / 157393016248616242144162,
    33336217868110654240315673 / 1259144129988929937153296⟩
private def x4 : K0 :=
  ⟨2074623489552388565295931646293845219928133921504841 /
    792721970042789645347902841698194988134101831808,
   -1650318576407960002978421871304955365942190080584905 /
    891812216298138351016390696910469361650864560784⟩
private def y4 : K0 :=
  ⟨637569640552039907012764445356203971906752067066766701385066036773910822734845 /
    3368760351612656451984867320947795469632587144650232763473854172953832192,
   -3606638654636332785911877273609034743045020270850579129646947685737927410846359 /
    26950082812901251615878938567582363757060697157201862107790833383630657536⟩

private theorem four : HasXY ((4 : ℤ) • genP0) x4 y4 := by
  rw [show (4 : ℤ) = 2 + 2 by norm_num, add_zsmul]
  refine doubleXY (s := s2) twice ?_ ?_ ?_ ?_
  · intro h
    have := congrArg QuadraticAlgebra.re h
    norm_num [y2] at this
  · apply QuadraticAlgebra.ext <;> norm_num [x2, y2, genD, s2, pow_two]
  · apply QuadraticAlgebra.ext <;> norm_num [s2, x2, x4, pow_two]
  · apply QuadraticAlgebra.ext <;> norm_num [s2, x4, x2, y2, y4]

private def s4 : K0 :=
  ⟨187188690298700541192057146238929170894269758177629648986650957 /
    4703547898782142773106636430212298265633738368414914579261650,
   -1071539257657979145179957898333220344111455271101663906122238101 /
    37628383190257142184853091441698386125069906947319316634093200⟩
private def x5 : K0 :=
  ⟨87977069418570666766005039028380666704916620977095752093139678539699628698359449 /
    229416973404864637118657958078905353088087128225768492771844012253780659645000,
   -7773972946589598175522912645260349758592773450949962557973800912013921448216897 /
    28677121675608079639832244759863169136010891028221061596480501531722582455625⟩

private theorem five : ∃ y : K0, HasXY ((5 : ℤ) • genP0) x5 y := by
  have hx : x4 ≠ genX0 := by
    intro h
    have := congrArg QuadraticAlgebra.re h
    norm_num [x4, genX0] at this
  rw [show (5 : ℤ) = 4 + 1 by norm_num, add_zsmul, one_zsmul]
  refine ⟨_, sumXY (s := s4) four start (fun h => hx h.1) ?_ ?_ rfl⟩
  · rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    apply QuadraticAlgebra.ext <;> norm_num [y4, genY0, s4, x4, genX0]
  · apply QuadraticAlgebra.ext <;> norm_num [s4, x4, genX0, x5, pow_two]

private theorem unitVal (n : ℕ) (h : ¬11 ∣ n) : padicValRat 11 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero]

private theorem valFive : padicValRat 11 (QuadraticAlgebra.norm x5) = -4 := by
  let a : ℕ := 608221531238117483350286031864387600227628693299513004807864845463408754934132929
  let b : ℕ := 505090320386888695749536795725026965706347877623442939302155110378025000000
  have hn : QuadraticAlgebra.norm x5 = ((a : ℚ) / b) / 11^4 := by
    rw [K0.norm_eq]
    norm_num [x5, a, b]
  have ha : ¬11 ∣ a := by norm_num [a]
  have hb : ¬11 ∣ b := by norm_num [b]
  have ha' : (a : ℚ) ≠ 0 := by norm_num [a]
  have hb' : (b : ℚ) ≠ 0 := by norm_num [b]
  rw [hn, padicValRat.div (div_ne_zero ha' hb') (by norm_num), padicValRat.div ha' hb',
    unitVal a ha, unitVal b hb, padicValRat.pow,
    show padicValRat 11 11 = 1 from padicValRat.self (p := 11) (by decide)]
  norm_num

/-- Exact valuation of the norm at the fifth multiple. -/
theorem xNorm_five_val : padicValRat 11 (xNorm (iota 5)) = -4 := by
  obtain ⟨y, h, he⟩ := five
  rw [iota, he, pointCode_some]
  have hv := valFive
  rw [K0.norm_eq] at hv
  exact hv

private theorem period_dvd_five : deepPeriod ∣ 5 := by
  obtain ⟨y, h, he⟩ := five
  have hv := valFive
  rw [norm_val_eleven] at hv
  have hx : x5 ≠ 0 := by intro hz; rw [hz, vp_zero] at hv; omega
  have hm : (5 : ℤ) • genP0 ∈ W1 (vP 11 elevenPrime) (-genD ^ 2) := by
    rw [he]
    change vP 11 elevenPrime x5 < 0
    rw [vP_apply _ hx, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    omega
  rw [deepPeriod, addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨hm, one_le_val_zCoord (vP_genA_nonneg _ _) hm⟩

/-- The first positive multiple in the formal neighbourhood has depth one. -/
theorem deepOffset_eq_one : deepOffset = 1 := by
  have hu := (xNorm_iff 0 5).mpr ⟨by norm_num, by simpa using period_dvd_five⟩
  rw [xNorm_five_val] at hu
  have hl := deepOffset_pos
  omega

private theorem period_ne_one : deepPeriod ≠ 1 := by
  intro he
  have hd := (xNorm_iff 0 1).mpr ⟨by norm_num, by simp [he]⟩
  have hn : xNorm (iota 1) = ((1681 : ℕ) : ℚ) / ((64 : ℕ) : ℚ) := by
    obtain ⟨h, hp⟩ := start
    rw [iota, one_zsmul, hp, pointCode_some]
    norm_num [xNorm, genX0]
  rw [hn, padicValRat.div (by norm_num) (by norm_num), unitVal 1681 (by norm_num),
    unitVal 64 (by norm_num), deepOffset_eq_one] at hd
  norm_num at hd

/-- The first positive multiple in the formal neighbourhood is the fifth. -/
theorem deepPeriod_eq_five : deepPeriod = 5 := by
  have hd := period_dvd_five
  have hp := deepPeriod_pos
  have hn := period_ne_one
  have hu := Int.le_of_dvd (by norm_num : (0 : ℤ) < 5) hd
  have hl : 2 ≤ deepPeriod := by omega
  generalize deepPeriod = m at hd hl hu ⊢
  interval_cases m <;> first | rfl | norm_num at hd

#print axioms xNorm_five_val
#print axioms deepOffset_eq_one
#print axioms deepPeriod_eq_five

end
end ZInQ.Marker
