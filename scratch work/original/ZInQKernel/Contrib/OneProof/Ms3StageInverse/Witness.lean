import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Contraction

/-!
# Non-vacuity of the structures of the contraction

Concrete inhabitants of `CohomologyKilled`, `LamQuasiIso` and `LamInverse` over `ℤ`, on one-point
index types: the identity map of the zero complex.

* `cohomologyKilled_zero`, `lamQuasiIso_one`, `lamInverse_one` (PROVED).

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open Matrix

/-- **`CohomologyKilled` is inhabited**: the zero complex over `ℤ` on `Fin 1`, with `μ = 0`.
PROVED. -/
theorem cohomologyKilled_zero :
    CohomologyKilled (0 : Matrix (Fin 1) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (0 : Matrix (Fin 1) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin 1) ℤ) 0 where
  k0 _ _ := zero_smul ℤ _
  k1 _ _ := ⟨0, by simp⟩
  k2 _ _ := ⟨0, by simp⟩
  k3 _ _ := ⟨0, by simp⟩
  k4 _ := ⟨0, by simp⟩

/-- **`LamQuasiIso` is inhabited**: the identity of the zero complex over `ℤ` on `Fin 1`, with
`μ = 1`. PROVED. -/
theorem lamQuasiIso_one :
    LamQuasiIso (0 : Matrix (Fin 1) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (0 : Matrix (Fin 1) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (0 : Matrix (Fin 1) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (1 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Matrix (Fin 1) (Fin 1) ℤ)
      (1 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Matrix (Fin 1) (Fin 1) ℤ) 1 where
  ker0 x _ h := by simpa using h
  ker1 x _ y h := ⟨0, by simpa using h.symm⟩
  ker2 x _ y h := ⟨0, by simpa using h.symm⟩
  ker3 x y h := ⟨0, by simpa using h.symm⟩
  coker0 y _ := ⟨y, by simp, by simp⟩
  coker1 y _ := ⟨y, by simp, 0, by simp⟩
  coker2 y _ := ⟨y, by simp, 0, by simp⟩
  coker3 y := ⟨y, 0, by simp⟩

/-- **`LamInverse` is inhabited**: the identity of the zero complex over `ℤ` on `Fin 1`, with
`g = 1`, `h = k = 0` and `λ = 1`. PROVED. -/
theorem lamInverse_one :
    Nonempty (LamInverse (0 : Matrix (Fin 1) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (0 : Matrix (Fin 1) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (0 : Matrix (Fin 1) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin 1) ℤ)
      (1 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Matrix (Fin 1) (Fin 1) ℤ)
      (1 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) :=
  ⟨{ g0 := 1, g1 := 1, g2 := 1, g3 := 1, h1 := 0, h2 := 0, h3 := 0, k1 := 0, k2 := 0, k3 := 0,
     d0 := by simp, d1 := by simp, d2 := by simp, e0 := by simp, e1 := by simp, e2 := by simp,
     e3 := by simp, e0' := by simp, e1' := by simp, e2' := by simp, e3' := by simp }⟩

end ZInQ.Contrib.OneProof.Ms3StageInverse
