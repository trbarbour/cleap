import Cleap.Meta.Capability

/-!
# Cleap.Bridge.ClientView: what a client sees of a query, by name (step E9.3)

`#client_view q` and `#client_expect q [lines]`, used by the tests of several steps. The view is
described in `Cleap.Bridge.E9Tests`, where these commands were until step I14.3; the names are unchanged.
-/

namespace Cleap.Bridge.E9Tests

open Lean Elab Command Meta

/-- The constants of `e` that are instances, without repeats, sorted. -/
def instancesIn (env : Environment) (e : Expr) : Array Name :=
  (e.getUsedConstants.filter (Lean.Meta.isInstanceCore env)).toList.eraseDups.toArray.qsort Name.lt

/-- The module that declares `n` (this one when local). -/
def moduleText (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]?.getD .anonymous).toString
  | none => env.mainModule.toString

/-- Every key of `ext` under `q`, from the imported modules and this one. -/
def keysOf (ext : Cleap.Meta.MapExt Name) (env : Environment) (q : Name) : Array (Name × Name) := Id.run do
  let mut out : Array (Name × Name) := #[]
  for i in [:env.header.moduleNames.size] do
    for (k, v) in ext.getModuleEntries env i do
      if q.isPrefixOf k && k != q && !out.any (·.1 == k) then out := out.push (k, v)
  for (k, v) in ext.getEntries env do
    if q.isPrefixOf k && k != q && !out.any (·.1 == k) then out := out.push (k, v)
  return out

/-- **The view of `q`** that this client has (W3 of doc/TASK-E9.md). -/
def clientView (q : Name) : CoreM (List String) := do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut insts : Array Name := #[]
  for k in Cleap.Meta.keysUnder env q do
    let some thm := Cleap.Meta.slotFind env k | continue
    let some ci := env.find? thm
      | out := out.push s!"claim {Cleap.Meta.slotLabel q k} = {thm} (missing)"
    out := out.push s!"claim {Cleap.Meta.slotLabel q k} = {thm} {Cleap.Meta.regOriginText env k thm}, statement #{hash ci.type}"
    for i in instancesIn env ci.type do
      unless insts.contains i do insts := insts.push i
  for i in insts do
    out := out.push s!"instance {i} from {moduleText env i}"
  for (d, cmd) in keysOf Cleap.Meta.declOriginExt env q do
    out := out.push s!"decl {d} by `{cmd}`"
  return (out.qsort (· < ·)).toList

/-- `#client_view q`: prints the view of `q`. -/
elab "#client_view " id:ident : command => do
  let q := id.getId
  let v ← liftCoreM <| clientView q
  logInfo m!"{v.length} lines:\n{"\n".intercalate v}"

/-- `#client_expect q [lines]`: the view of `q` is exactly `lines`, compared as strings. -/
elab "#client_expect " id:ident " [" ls:str,* "]" : command => do
  let q := id.getId
  let v ← liftCoreM <| clientView q
  let want := ls.getElems.toList.map (·.getString)
  let missing := want.filter (!v.contains ·)
  let extra := v.filter (!want.contains ·)
  unless missing.isEmpty && extra.isEmpty do
    throwError "client view of `{q}`: {v.length} lines seen, {want.length} expected; they differ by name\n{"\n".intercalate (missing.map (s!"  missing:    {·}") ++ extra.map (s!"  unexpected: {·}"))}"
  logInfo m!"client view of `{q}`: exactly the {v.length} expected lines"

end Cleap.Bridge.E9Tests
