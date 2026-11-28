import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.PacketRed
import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.RigidityRed
import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.Prop207
import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.Rem84
import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.Thm125
import ZInQKernel.Contrib.OneProof.SmoothNormal.Raynaud

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj
open Y3Buzzard.MilneDischarge

/-!
# The level-three moduli target from the rows that remain

`Y3Buzzard.y3FullThreeRepZ30_of_printed_raynaud_red_ml` proves `Y3RouteA.Y3FullThreeRepZ30` from
`buzzardXDV15Lit`, `buzzardLemma22Full5`, `milneThm125Pts`, `egaIV1757SmoothNormal` and
`raynaudLNM119Normal`: the chain of `Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`
unfolded, with `milneRem84_proof`, `milneProp207At3_proof` and `milneProp207At5_proof` in place
of the rows `MilneRem84`, `MilneProp207 3` and `MilneProp207 5`, and the row
`ZeroPreservingIsHomLN` bypassed through its reduced form (`y3Packet_of_parts_z30_fsa_red` and
`serreRigidityFibreZ30_of_leaves_red`, both from `zeroPreservingIsHomLNRed_proof`).
`Y3Buzzard.y3FullThreeRepZ30_of_printed_raynaud_red` adds `milneThm125Pts_proof`.
-/

namespace Y3Buzzard

/-- `Y3RouteA.Y3FullThreeRepZ30` from five printed inputs. -/
theorem y3FullThreeRepZ30_of_printed_raynaud_red_ml (hL : XDV15.BuzzardXDV15Lit)
    (hBz : BuzzardLemma22Full5) (hMl : MilneThm125Pts) (hE : SmoothNormal.EGAIV17_5_7)
    (hRay : SmoothNormal.RaynaudLNM119Normal) : Y3RouteA.Y3FullThreeRepZ30 :=
  y3FullThreeRepZ30_of_packet
    (y3Packet_of_parts_z30_fsa_red
      (b1Prime_of_literal hL milneProp207At5_proof (geomCard5_of_rem84 milneRem84_proof))
      (SmoothNormal.fsa_A1_of_locProjNormal hE (SmoothNormal.locProjNormal_of_raynaud hRay)
        (b1Prime_of_literal hL milneProp207At5_proof (geomCard5_of_rem84 milneRem84_proof)))
      (frameRepNS3_of milneProp207At3_proof (geomCard3_of_rem84 milneRem84_proof)
        Y3OrderMod.card_OMod3)
      (buzzardFrameRepTorsor5_of_milne milneProp207At5_proof
        (geomCard5_of_rem84 milneRem84_proof))
      (serreRigidityFibreZ30_of_leaves_red threeAdicStmt_holds hBz hMl milneRem84_proof
        zeroPreservingIsHomLNRed_proof)
      SourceDescent.h1StdEt_descentSmoothRelDimFiniteEtale
      descentClosedImmersion
      (torsionRep5_of_milne milneProp207At5_proof)
      properMonoIsClosedImmersion properLocalOnBase geomConnLocalOnBase isGenDescentFin3)

/-- `Y3RouteA.Y3FullThreeRepZ30` from four printed inputs: the five-input assembly with
`milneThm125Pts_proof`. -/
theorem y3FullThreeRepZ30_of_printed_raynaud_red (hL : XDV15.BuzzardXDV15Lit)
    (hBz : BuzzardLemma22Full5) (hE : SmoothNormal.EGAIV17_5_7)
    (hRay : SmoothNormal.RaynaudLNM119Normal) : Y3RouteA.Y3FullThreeRepZ30 :=
  y3FullThreeRepZ30_of_printed_raynaud_red_ml hL hBz milneThm125Pts_proof hE hRay

end Y3Buzzard
