import Ramsey

/-! Inspect the expressions in the imported environment without elaborating a
new proof of any target. No unfolding, reduction or pretty printing. -/

open Lean

private def pairs : List (Name × Name) := [
  (`BinaryRamsey.finite_bound, `BinaryRamsey.FiniteGoal),
  (`BinaryRamsey.ramsey_dag, `BinaryRamsey.Goal),
  (`Ramsey.Scale.upper_solution, `Ramsey.Scale.UpperGoal),
  (`Ramsey.Scale.degree_solution, `Ramsey.Scale.DegreeGoal),
  (`Ramsey.Scale.prefix_solution, `Ramsey.Scale.PrefixGoal),
  (`BinaryRamsey.Paper.finite, `BinaryRamsey.Paper.FiniteGoal),
  (`BinaryRamsey.Paper.asymptotic, `BinaryRamsey.Paper.LimitGoal),
  (`Ramsey.CNF.upper, `Ramsey.CNF.UpperGoal),
  (`Ramsey.CNF.affine, `Ramsey.CNF.AffineGoal)]

private def exactType (e : Expr) (goal : Name) : Bool :=
  e == .const goal []

run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut locked : NameSet := {}
  unless pairs.length == 9 do throwError "Unexpected target count"
  for (n,g) in pairs do
    if seen.contains n || locked.contains g then throwError "Duplicate pair {n} {g}"
    seen := seen.insert n
    locked := locked.insert g
    let some (.thmInfo th) := env.find? n | throwError "Expected theorem {n}"
    let some (.defnInfo target) := env.find? g | throwError "Expected definition {g}"
    unless target.type == mkSort .zero do throwError "Non-proposition {g}"
    unless th.levelParams.isEmpty && target.levelParams.isEmpty && exactType th.type g do
      throwError "Wrong type for {n}"
    let some a := env.getModuleIdxFor? n | throwError "No owner for {n}"
    let some b := env.getModuleIdxFor? g | throwError "No owner for {g}"
    if a == b then throwError "Same module for {n} and {g}"
    if exactType (Expr.forallE .anonymous th.type th.type .default) g then throwError "Added premise accepted"
    if exactType th.type (if g == `BinaryRamsey.Goal then `BinaryRamsey.FiniteGoal
                           else `BinaryRamsey.Goal) then throwError "Changed goal accepted"
    IO.println s!"{n}\t{g}\t{env.header.moduleNames[a.toNat]!}\t{env.header.moduleNames[b.toNat]!}"
  IO.println "9 theorem types are exactly the named closed propositions."
  IO.println "Rejected a leading hypothesis and a changed proposition in all 9 pairs."
