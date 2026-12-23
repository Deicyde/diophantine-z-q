import solution

/-!
# Declaration closure of the bounded headline

Run from the repository root with `lake env lean scripts/lean/Extract.lean`.
`solution` is the only import. Follow types,
proof terms, definition and opaque bodies, and the inductive links of the bridge's
original ProofCheck. IDs are assigned in breadth-first order, starting at zero.
These are direct declaration references, not all declarations in the imported modules.

It first checks the type of each of the three comparator theorems, of the reduction
of Hilbert's tenth problem from `ℤ` to `ℚ` and of its negative answer over `ℤ`,
and that each depends only on Lean's three standard axioms.
-/

open Lean

example : ZInQ.Bounds.target := ZInQ.DegreeBound.headline_bounded

-- The theorem over `ℚ` is the conclusion of the reduction from `ℤ`.
example : ZInQ.Hilbert10.Hilbert10Q := ZInQ.Hilbert10.rationals_undecidable

example : ¬ ComputablePred ZInQ.Hilbert10.IntCodeSolvable := ZInQ.Hilbert10.integers_undecidable

open ZInQ.Bounds in
example : ∃ n : ℕ, n + 1 ≤ maxVariables ∧ ∃ P : MvPolynomial (Fin (n + 1)) ℤ,
    P.totalDegree ≤ maxDegree ∧
    (∀ a : Fin (n + 1) →₀ ℕ, (P.coeff a).natAbs ≤ maxAbsCoefficient) ∧
    ∀ q : ℚ,
      (∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔
        ∃ z : ℤ, (z : ℚ) = q := ZInQ.DegreeBound.headline_bounded

#print axioms ZInQ.DegreeBound.headline_bounded

private def kindAndBody (ci : ConstantInfo) : String × Array Name :=
  match ci with
  | .defnInfo v   => ("def", v.value.getUsedConstants)
  | .thmInfo v    => ("theorem", v.value.getUsedConstants)
  | .opaqueInfo v => ("opaque", v.value.getUsedConstants)
  | .inductInfo v => ("inductive", v.ctors.toArray)
  | .ctorInfo v   => ("constructor", #[v.induct])
  | .recInfo v    => ("recursor", v.all.toArray)
  | .axiomInfo _  => ("axiom", #[])
  | .quotInfo _   => ("quotient", #[])

private def cell (n : Name) : String :=
  (((n.toString.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

private def writeClosure (env : Environment) (root : Name) (dir : System.FilePath) : IO Nat := do
  IO.FS.createDirAll dir
  let out ← IO.FS.Handle.mk (dir / "declarations.tsv") .write
  let graph ← IO.FS.Handle.mk (dir / "dependencies.tsv") .write
  let mods ← IO.FS.Handle.mk (dir / "imports.txt") .write
  for mod in env.header.moduleNames do mods.putStrLn (cell mod)
  out.putStrLn "id\tdeclaration\tmodule\tkind"
  graph.putStrLn "id\tdirect_dependency_ids"
  let mut todo := #[root]
  let mut ids : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert root 0
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    let some ci := env.find? n | throw (IO.userError s!"Unknown declaration {n}")
    let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"Missing source module for {n}")
    let mod := env.header.moduleNames[idx.toNat]!
    let (kind, body) := kindAndBody ci
    out.putStrLn s!"{i}\t{cell n}\t{cell mod}\t{kind}"
    let mut deps := #[]
    let mut marked : Std.HashSet Nat := {}
    for dep in ci.type.getUsedConstants ++ body do
      let id := ids.getD dep todo.size
      if id == todo.size then
        ids := ids.insert dep id
        todo := todo.push dep
      unless marked.contains id do
        marked := marked.insert id
        deps := deps.push (toString id)
    graph.putStrLn s!"{i}\t{String.intercalate " " deps.toList}"
    i := i + 1
  out.flush
  graph.flush
  mods.flush
  return i

open Lean Elab Command Term in
run_cmd liftTermElabM do
  let root := ``ZInQ.DegreeBound.headline_bounded
  let env ← getEnv
  let some (.thmInfo decl) := env.find? root | throwError "Missing theorem"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  -- The statements as `comparator/Mazur.lean` and `comparator/Hilbert10Q.lean` write them.
  let mazur ← instantiateMVars (← elabType (← `(¬ ZInQ.Mazur.MazurConjecture)))
  let undecidable ← instantiateMVars
    (← elabType (← `(¬ ComputablePred ZInQ.Hilbert10.RatCodeSolvable)))
  let reduction ← instantiateMVars
    (← elabType (← `(ZInQ.Hilbert10.Hilbert10Z → ZInQ.Hilbert10.Hilbert10Q)))
  for (name, type) in [(root, Lean.mkConst ``ZInQ.Bounds.target),
      (``ZInQ.Mazur.conjecture_false, mazur),
      (``ZInQ.Hilbert10.rationals_of_integers, reduction),
      (``ZInQ.Hilbert10.integers_undecidable, Lean.mkConst ``ZInQ.Hilbert10.Hilbert10Z),
      (``ZInQ.Hilbert10.rationals_undecidable, undecidable)] do
    let some (.thmInfo d) := env.find? name | throwError "Missing theorem {name}"
    unless d.type == type do throwError "Unexpected type {d.type} of {name}"
    let axioms ← collectAxioms name
    unless axioms.size == allowed.length && allowed.all (fun n => axioms.contains n) do
      throwError "Unexpected axioms {axioms} of {name}"
    let shown := (← Lean.Meta.ppExpr d.type).pretty 240
    logInfo m!"{name} : {shown} depends on {axioms.qsort Name.lt}"
  let dir := (← IO.getEnv "CLOSURE_DIR").getD ".lake/recheck/closure"
  let size ← writeClosure env root dir
  logInfo m!"{root} : {decl.type} has {size} reachable constants"
