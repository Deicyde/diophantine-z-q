import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.ConeAssembly
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.FiniteSetting

/-!
# Rank 10, Phase 2: stage packages over `ℤ₂/2^s` as packages over `ZMod (2^s)`

`coneOfStages` takes stage packages over `ZMod (2^s)` whose `X` side is `blockMap (toZModPow s) B`;
the stage cone lemma produces them over `Rz s = ℤ₂/2^s` with `X` side `bcBlock (algebraMap ℤ₂ (Rz s)) B`.
* `rzEquivZMod_algebraMap`: `ℤ₂ → ℤ₂/2^s ≅ ZMod (2^s)` is `toZModPow s`;
* **`toZModStage`**: the transport along `rzEquivZMod s` (`toZModStage_qd`: the disk is mapped).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverse (rzEquivZMod)

theorem rzEquivZMod_algebraMap (s : ℕ) :
    (rzEquivZMod s).toRingHom.comp (algebraMap ℤ_[2] (Rz s)) = PadicInt.toZModPow s := by
  ext x
  rfl

theorem bcBlock_map_rz {m n : Type} (s : ℕ) (A : Matrix m n ℤ_[2]) :
    (A.map (algebraMap ℤ_[2] (Rz s))).map (rzEquivZMod s).toRingHom = A.map (PadicInt.toZModPow s) := by
  rw [Matrix.map_map]
  exact congrArg (fun g : ℤ_[2] →+* ZMod (2 ^ s) => A.map g) (rzEquivZMod_algebraMap s)

variable {Q Y0 Y1 Y2 Y3 : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype Q]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]

/-- **A stage package over `ℤ₂/2^s` as a package over `ZMod (2^s)`.** -/
def toZModStage (s : ℕ) (B : BlockComplex ℤ_[2])
    {yd0 : Matrix Y1 Y0 (Rz s)} {yd1 : Matrix Y2 Y1 (Rz s)} {yd2 : Matrix Y3 Y2 (Rz s)}
    (P : ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      yd0 yd1 yd2) :
    ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0.map (rzEquivZMod s).toRingHom) (yd1.map (rzEquivZMod s).toRingHom)
      (yd2.map (rzEquivZMod s).toRingHom) :=
  ConeHEquiv.congrX (bcBlock_map_rz s B.d0) (bcBlock_map_rz s B.d1) (bcBlock_map_rz s B.d2)
    (P.map (rzEquivZMod s).toRingHom)

theorem toZModStage_qd (s : ℕ) (B : BlockComplex ℤ_[2])
    {yd0 : Matrix Y1 Y0 (Rz s)} {yd1 : Matrix Y2 Y1 (Rz s)} {yd2 : Matrix Y3 Y2 (Rz s)}
    (P : ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      yd0 yd1 yd2) :
    (toZModStage s B P).qd = P.qd.map (rzEquivZMod s).toRingHom := by
  exact ConeHEquiv.congrX_qd _ _ _ _

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
