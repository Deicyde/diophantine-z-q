import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.HD.Bridge

/-!
# Non-vacuity witnesses for the `hD` bridge (rule 7)

The only new type is the structure `SplitData`. It is inhabited
* at a concrete instance (`nv_splitData`, zero ranks over `ℤ_[2]`; `nv_splitData_nonempty`); and
* at the address's data: for every genuine Kummer datum `G` with finite integral cohomology (at the
  headline, `hfinite_of_genuine B G`), the elementary normal form of the retained model is split
  data (`nv_elemData`), and the self-duality reflection is stated there (`card_reflect_of_selfDual`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD

open ZInQ.Contrib.RC53Assist.CalibrationModel
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex)

/-- Concrete split data: all ranks zero, over `ℤ_[2]`. -/
def nv_splitData : SplitData ℤ_[2] where
  a _ := 0
  b _ := 0
  e _ := 0
  δ _ _ _ := 0

/-- `SplitData` is inhabited. -/
theorem nv_splitData_nonempty : Nonempty (SplitData ℤ_[2]) := ⟨nv_splitData⟩

/-- At the address's data: the elementary normal form of the retained integral central model. -/
def nv_elemData {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}
    (G : GenuineKummerData K E₀ hZ)
    (hfinite : ∀ n : ℤ, Module.Finite ℤ_[2] ((compactCentralComplex G).homology n)) :
    SplitData ℤ_[2] :=
  elemData (compactCentralComplex G) (chosenPresentations (compactCentralComplex G) hfinite)

/-- At the headline the finiteness input is `hfinite_of_genuine B G`. -/
def nv_elemData_book {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}
    (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps) (G : GenuineKummerData K E₀ hZ) :
    SplitData ℤ_[2] :=
  nv_elemData G (ZInQ.Manuscript.RC.CalibrationLeaf.hfinite_of_genuine B G)

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD
