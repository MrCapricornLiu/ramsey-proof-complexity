import Ramsey

/- Inspect the exact type terms of the #print axioms targets, including implicit
arguments and proof arguments hidden by the pretty printer. Drop only mdata.
Use de Bruijn indices for bound variables. Nothing here enters the proof. -/
open Lean

private def nameParts : Name → Json
  | .anonymous => Json.arr #[]
  | .num pre n => Json.arr #[nameParts pre, toJson n]
  | .str pre s => Json.arr #[nameParts pre, toJson s]

private def levels : Level → Json
  | .zero => toJson "0"
  | .succ x => Json.arr #[toJson "s", levels x]
  | .max x y => Json.arr #[toJson "m", levels x, levels y]
  | .imax x y => Json.arr #[toJson "i", levels x, levels y]
  | .param n => Json.arr #[toJson "p", nameParts n]
  | .mvar _ => toJson "unexpected-mvar"

private def term : Expr → Json
  | .bvar i => toJson i
  | .const n us => Json.arr #[toJson "c", nameParts n, toJson (us.map levels)]
  | .sort u => Json.arr #[toJson "S", levels u]
  | .app f a => Json.arr #[toJson "a", term f, term a]
  | .lam n t b i => Json.arr #[toJson "l", nameParts n, term t, term b, toJson (reprStr i)]
  | .forallE n t b i => Json.arr #[toJson "f", nameParts n, term t, term b, toJson (reprStr i)]
  | .letE n t v b nd => Json.arr #[toJson "e", nameParts n, term t, term v, term b, toJson nd]
  | .lit (.natVal n) => Json.arr #[toJson "N", toJson n]
  | .lit (.strVal s) => Json.arr #[toJson "T", toJson s]
  | .proj n i a => Json.arr #[toJson "P", nameParts n, toJson i, term a]
  | .mdata _ a => term a
  | .mvar _ | .fvar _ => toJson "unexpected-variable"

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let pref := "#print axioms "
  for line in (← IO.FS.readFile "Ramsey/Paper/Audit.lean").splitOn "\n" do
    if line.startsWith pref then
      let n := (line.drop pref.length).toString.toName
      let some ci := env.find? n | throwError "Missing constant {n}"
      let ty := ci.type
      if ty.hasMVar || ty.hasFVar || ty.hasLooseBVars then throwError "Open type {n}"
      let row := Json.arr #[toJson n.toString, toJson (ci.levelParams.map nameParts), term ty]
      IO.println row.compress
