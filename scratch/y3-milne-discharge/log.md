# y3-milne-discharge results log

Base fbe27312ab9a4788800e9ddc36a3277b05570e61. Setup checks: all passed (branch, ancestry, files, grep).

## Modules (ZInQKernel/Contrib/OneProof/Y3MilneDischarge/)
- AbVarBridge.lean: Y3Buzzard.MilneDischarge.fecAbVar (FEC over Spec k -> PkgI3.AbVar k).
- Rem84.lean: Y3Buzzard.milneRem84_proof : MilneRem84 (card_torsion on fecAbVar (A.pullback s), fibreMap transfer).
- IotaInjective.lean: Y3Buzzard.iota_injective_of_nonempty.
- Prop207.lean: etale_iota_natCast_ring, fiberHom_iota_eq, etale_iota_natCast, isFinite_iota_of_etale,
  milneProp207_of_isUnit; Y3Buzzard.milneProp207At3_proof, milneProp207At5_proof.
- ZeroHomRed.lean: ZeroPreservingIsHomLNRed, zeroPreservingIsHomLNRed_of, geometricallyReduced_of_smooth',
  isReduced_tensor_left, zeroPreservingIsHomLNRed_proof, thetaOf_isMonHom_red, ActionMulCompatLNR,
  actionMulCompatLNR_of, actionMulCompatLNR, isReduced_X35.
- PacketRed.lean: y3Packet_of_parts_z30_fsa_red.
- RigidityRed.lean: serreRigidityFibreZ30_of_leaves_red, serreRigidityFibreZ30_of_leaves_of_red.
- Thm125.lean: eq_of_eq_on_primary_torsion, algPtSelfIso; Y3Buzzard.milneThm125Pts_proof.
- Assembly.lean: Y3Buzzard.y3FullThreeRepZ30_of_printed_raynaud_red_ml, y3FullThreeRepZ30_of_printed_raynaud_red.

## Build outcomes
- first build of Rem84 triggered an upstream rebuild (stale traces in the worktree); 10-min background limit hit once, restarted.
- Rem84: fixed `PkgI2.ObjBridge.toGrp` -> `ObjBridge.toGrp`; transfer done on B's own hom-type (hcard' := hcard by defeq),
  `show` before rewriting with fibreMap_pow (rw cannot see through the let-bound Equiv). Built.
- Prop207: bare `Etale` is ambiguous under `open LeafQM LeafQM.AV` -> write AlgebraicGeometry.Etale; composite with
  eqToIso.hom needed explicit `@AlgebraicGeometry.Etale.etale_comp _ _ _ _ _ hiso this` (instance search does not
  identify fiber object with (A.pullback _).F.left). Route (d) closed; fallback unused. Built.
- ZeroHomRed: built first try. RigidityRed: built first try.
- Thm125: IsMonHom transfer to fecAbVar needs explicit `@eq_of_eq_on_primary_torsion k _ _ B l hl hlk f g hf hg`
  (instance search fails, explicit passing works). Built.
- PacketRed, Assembly: built first try.
- Axioms: all new theorems [propext, Classical.choice, Quot.sound] (scratch/y3-milne-discharge/axioms.md).
- scan_contrib: 0 hits in all nine Lean files.
- #discharges: 30 open, 22314 checked, 327 discharge one; four new lines (scratch/y3-milne-discharge/discharges.md).
- 11-28 integrator fixup before the fold (reviewer's verdict, WARNs 5 and 6): Axioms.lean prints all 29 public declarations of the nine files (9 added: etale_iota_natCast_ring, etale_iota_natCast, isFinite_iota_of_etale, ZeroPreservingIsHomLNRed, geometricallyReduced_of_smooth', isReduced_tensor_left, ActionMulCompatLNR, algPtSelfIso, fecAbVar_X); all [propext, Classical.choice, Quot.sound] (axioms.md). Fleet note: only the frozenTarget route stops using ZeroPreservingIsHomLN.
