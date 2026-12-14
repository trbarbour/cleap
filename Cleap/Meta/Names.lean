import Cleap.Meta.Lift

/-!
# Cleap.Meta.Names: name resolution through temporary stubs (D6, Q13; TASK-3y Y3)

Metaprogram module (exempt from the text check by name).

While a logic body is elaborated, every visible logic definition has a temporary plain-typed
*stub* at its public name: an axiom with the skeleton's type. Lean's own name resolution then
applies unchanged, with its priority among namespaces, `open` declarations, root declarations,
aliases and local variables, and messages show the user's names. Afterwards the environment is
restored, and references to stubs are renamed to their skeletons (`Surface`).

This replaces the experiments' explicit open declarations, which could not outrank root
declarations or aliases (REPORT-3x finding 3).
-/

open Lean Elab Command Meta

namespace Cleap.Meta

/-- Option: stub only the logic definitions whose short name occurs in the command (the remedy
measured in REPORT-3y). Off by default: every visible logic definition is stubbed. -/
register_option cleap.stubOnlyMentioned : Bool := {
  defValue := false
  descr := "stub only the logic definitions whose last name component occurs in the command" }

/-- The last components of the identifiers in `stx`. -/
partial def identTails (stx : Syntax) (acc : NameSet := {}) : NameSet :=
  match stx with
  | .ident _ _ n _ =>
    let acc := n.components.foldl (fun acc c => acc.insert c) acc
    acc
  | .node _ _ args => args.foldl (fun acc a => identTails a acc) acc
  | _ => acc

/-- Adds a stub for every visible logic definition, except the public names in `exclude` (the
group being defined). With `only? = some tails`, only definitions whose last name component is
in `tails`. Returns the stubbed public names. -/
def addStubs (exclude : NameSet) (only? : Option NameSet := none) : CoreM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (pub, skel) in (skeletonExt.getState env).toList do
    if exclude.contains pub || env.contains pub then continue
    if let some tails := only? then
      unless tails.contains (Name.mkSimple pub.getString!) do continue
    let some ci := env.find? skel | continue
    addDecl (.axiomDecl { name := pub, levelParams := ci.levelParams, type := ci.type, isUnsafe := false })
    out := out.push pub
  return out

/-- Runs `x` with stubs for the visible logic definitions (except `exclude`), then restores the
environment. `stx` is the command, used when only mentioned names are stubbed. -/
def withStubs {α : Type} (exclude : NameSet) (stx : Syntax) (x : CommandElabM α) :
    CommandElabM α := do
  let env0 ← getEnv
  let only? := if cleap.stubOnlyMentioned.get (← getOptions) then some (identTails stx) else none
  try
    let _ ← liftCoreM (addStubs exclude only?)
    x
  finally
    setEnv env0

/-- Resolves an identifier as logic code sees it: a logic definition's public name resolves to
its skeleton (through a stub), any other name to its constant. -/
def resolveLogicName (id : Ident) : CommandElabM Name := do
  let n ← withStubs {} id <| liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  -- Only a name that resolved to a stub stands for a logic definition. A declaration that
  -- exists outside the stubs (a plain one that took a logic definition's public name) is itself.
  if (← getEnv).contains n then return n
  return (findIn skeletonExt (← getEnv) n).getD n

end Cleap.Meta
