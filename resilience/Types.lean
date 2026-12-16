import Resilience

#print axioms BinaryRamsey.Paper.resilience

open Lean
run_meta do
  let env ← getEnv
  let goal := `BinaryRamsey.Paper.ResilienceGoal
  let name := `BinaryRamsey.Paper.resilience
  let some (.defnInfo target) := env.find? goal | throwError "Missing target"
  let some (.thmInfo proof) := env.find? name | throwError "Missing theorem"
  unless target.type == mkSort .zero && target.levelParams.isEmpty &&
      proof.levelParams.isEmpty && proof.type == .const goal [] do
    throwError "Wrong target or added premise"
  let some a := env.getModuleIdxFor? goal | throwError "No owner"
  let some b := env.getModuleIdxFor? name | throwError "No owner"
  if a == b then throwError "Statement and proof share a module"
  IO.println s!"{name}\t{goal}\t{env.header.moduleNames[b.toNat]!}\t{env.header.moduleNames[a.toNat]!}"
