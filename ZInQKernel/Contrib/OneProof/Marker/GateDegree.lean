import ZInQKernel.Contrib.OneProof.Marker.GatePolynomial

/-! A uniform total-degree bound for the index guard. -/

namespace ZInQ.Marker
open Syntax MvPolynomial

namespace Degree

variable {P Q : Syntax.Poly} {i j : ℕ}

private theorem mul (h : P.totalDegree ≤ i) (k : Q.totalDegree ≤ j) :
    (P * Q).totalDegree ≤ i + j := (totalDegree_mul _ _).trans (Nat.add_le_add h k)

private theorem add (h : P.totalDegree ≤ i) (k : Q.totalDegree ≤ j) :
    (P + Q).totalDegree ≤ max i j := (totalDegree_add _ _).trans (max_le_max h k)

private theorem sub (h : P.totalDegree ≤ i) (k : Q.totalDegree ≤ j) :
    (P - Q).totalDegree ≤ max i j := (totalDegree_sub _ _).trans (max_le_max h k)

private theorem sq (h : P.totalDegree ≤ i) : (P ^ 2).totalDegree ≤ 2 * i :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h)

private theorem x (n : ℕ) : (X n : Syntax.Poly).totalDegree ≤ 1 := (totalDegree_X _).le
private theorem one : (1 : Syntax.Poly).totalDegree ≤ 0 := totalDegree_one.le
private theorem lit (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Syntax.Poly).totalDegree ≤ 0 := by
  rw [← map_ofNat (C : ℤ →+* Syntax.Poly), totalDegree_C]

private theorem pole {B : Syntax.Poly} (h : B.totalDegree ≤ 8) (b : Fin 6 → Syntax.Poly)
    (hb : ∀ i, (b i).totalDegree ≤ 1) :
    (polePolyOf B b (X 14) (X 15) (X 16) (X 17) (X 18)).totalDegree ≤ 160 := by
  let A := poleM b * B
  have hm : (poleM b).totalDegree ≤ 6 :=
    mul (mul (mul (mul (mul (sub one (mul (lit 2) (hb 0))) (add one (hb 1)))
      (add one (mul (lit 2) (hb 2)))) (add one (mul (lit 4) (hb 3))))
      (add one (mul (lit 6) (hb 4)))) (add one (mul (lit 12) (hb 5)))
  have ha : A.totalDegree ≤ 14 := mul hm h
  have hH : (poleH A B).totalDegree ≤ 30 := mul ha (sub ha (sq h))
  have ht : (poleT1 A (X 14)).totalDegree ≤ 42 :=
    mul (mul ha (sub ha (x 14))) (add ha (mul (lit 3) (x 14)))
  have hz := mul ha (sq (x 15))
  have hu : (poleT2 A (X 14) (X 15) (poleH A B)).totalDegree ≤ 76 :=
    mul (mul ha (sub hz (mul (x 14) hH))) (add hz (mul (mul (lit 3) (x 14)) hH))
  have hb' (i : Fin 6) := sq (sub (sq (hb i)) (hb i))
  have hbits := add (add (add (add (add (hb' 0) (hb' 1)) (hb' 2)) (hb' 3)) (hb' 4)) (hb' 5)
  have hn := sq (sub (mul (mul (mul (x 14) hH) (x 15)) (x 18)) one)
  exact mul h (add (add (add hbits hn) (sq (sub (sq (x 16)) ht))) (sq (sub (sq (x 17)) hu)))

/-- Neither the number of variables nor the degree grows with depth. -/
theorem gatePoly_degree (L : ℕ) : (gatePoly L).totalDegree ≤ 320 := by
  have hd := add (lit 11) (sq (mul (totalDegree_C (σ := ℕ) (scale L : ℤ)).le
    (sub (sq (x 1)) (mul (lit 2) (sq (x 2))))))
  have he := sq (sub (mul (x 5) hd) (add one (mul (lit 11) (x 6))))
  have hp := mul (lit 11) (sq (mul (mul (sq (lit 2730)) (add (sq (x 5))
    (mul (lit 11) (sq (x 6))))) (sub one (mul (lit 11) (sq (x 7))))) )
  exact add he (sq (pole hp (fun i => X (i.val + 8)) (fun _ => x _)))

end Degree
end ZInQ.Marker

#print axioms ZInQ.Marker.Degree.gatePoly_degree
