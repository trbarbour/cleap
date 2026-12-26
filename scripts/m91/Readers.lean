import Requests

/-!
# What reads an input's number in a reply (step M91, private to this directory)

`m91_readers "NAME" c …` follows every definition that the kernel can unfold from the constants, without proofs and types, and prints those that name `Val.num?`, `isTotal` or `Total`'s test
themselves (`direct`), and how many reach one of them and take an environment (`through`).
-/

open Lean Meta Elab Command

namespace M91

/-- Constants of a value, without those of proofs: a definition of a proposition and a theorem aren't followed. -/
partial def reach (env : Environment) (roots : List Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut todo := roots
  let mut seen : Std.HashMap Name (Array Name) := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    let some (.defnInfo d) := env.find? c | continue
    if d.type.getForallBody.isProp then continue
    let used := d.value.getUsedConstants
    seen := seen.insert c used
    todo := used.toList ++ todo
  return seen

def takesEnv (t : Expr) : Bool := match t with
  | .forallE _ d b _ => d.getAppFn.isConstOf ``Cleap.Source.Env || d.getAppFn.isConstOf ``Cleap.Bridge.NegTable.Inp || takesEnv b
  | _ => false

def readers : List Name := [``Cleap.Source.Val.num?, ``Cleap.Bridge.NegTable.isTotal]

elab "m91_readers " key:str cs:ident+ : command => liftTermElabM do
  let env ← getEnv
  let seen := reach env (← cs.toList.mapM fun c => realizeGlobalConstNoOverload c.raw)
  let auxiliary (n : Name) : Bool := n.isInternal || (n.toString.splitOn ".match_").length > 1
  let direct := seen.toList.filter fun (c, us) => !readers.contains c && us.any readers.contains
  -- all that reach a reader
  let mut hit : Std.HashSet Name := Std.HashSet.ofList readers
  let mut more := true
  while more do
    more := false
    for (c, us) in seen do
      if !hit.contains c && us.any hit.contains then hit := hit.insert c; more := true
  let mut through := 0
  for (c, _) in seen do
    if hit.contains c && !auxiliary c && !readers.contains c then
      if takesEnv (← getConstInfo c).type then through := through + 1
  let names := (direct.map (·.1.toString)).toArray.qsort (· < ·)
  IO.println s!"READERS\t{key.getString}\t{seen.size} definitions\t{through} take an environment and reach a reader\t{", ".intercalate names.toList}"

end M91
