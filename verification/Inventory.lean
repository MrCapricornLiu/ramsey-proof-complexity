import Ramsey

/-!
Read-only inspection program for the compiled L054 input. Run from formal/
after lake build Ramsey. No declarations here are imported by the development.
The import uses all available module data including private declarations.
-/

open Lean

private def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

private def names (xs : Array Name) : String :=
  if xs.isEmpty then "-" else String.intercalate "," ((xs.qsort Name.lt).toList.map toString)

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut audit : NameSet := {}
  let prefixStr := "#print axioms "
  for line in (← IO.FS.readFile "Ramsey/Paper/Audit.lean").splitOn "\n" do
    if line.startsWith prefixStr then
      let n := (line.drop prefixStr.length).toString.toName
      if audit.contains n then throwError "Duplicate goal {n}"
      audit := audit.insert n
  let mut here : NameSet := {}
  for idx in [0:mods.size] do
    if Name.isPrefixOf `Ramsey mods[idx]! then
      let md := env.header.moduleData[idx]!
      IO.println s!"M\t{mods[idx]!}\t{md.constNames.size}\t{names md.constNames}"
      for n in md.constNames do here := here.insert n
  for n in audit do
    unless here.contains n do throwError "Target not found {n}"
  for n in here.toArray.qsort Name.lt do
    let some ci := env.find? n | throwError "No constant {n}"
    let some mid := env.getModuleIdxFor? n | throwError "No module {n}"
    if ci.isUnsafe then throwError "Unsafe local constant {n}"
    if let .defnInfo d := ci then
      match d.safety with
      | .safe => pure ()
      | .partial => throwError "Partial local definition {n}"
      | .unsafe => throwError "Unsafe local definition {n}"
    let used := ci.getUsedConstantsAsSet.toArray.filter (fun c => here.contains c)
    let pos ← findDeclarationRanges? n
    let lo := (pos.map fun a => a.range.pos.line).getD 0
    let hi := (pos.map fun a => a.range.endPos.line).getD 0
    let axs ← collectAxioms n
    IO.println s!"D\t{n}\t{mods[mid.toNat]!}\t{lo}\t{hi}\t{kind ci}\t{ci.isUnsafe}\t{names axs}\t{names used}"
    if audit.contains n then
      let ty := (← Meta.ppExpr ci.type).pretty 100000
      IO.println s!"T\t{n}\t{(ty.replace "\n" " ").replace "\t" " "}"
