import NatRecursion.Inventory

/-!
# A tree of compiled files, checked again with one body of core replaced

`replay` takes every constant of the roots and all they depend on, core included, and sends them to the kernel in
dependency order, starting from an environment with nothing in it. The constants are the tree's own, by the same
names, with one exception: the bodies that `Substitution` names are replaced by the reviewed ones. So there is no
second copy of a proof that would have to be compared with the first, and no statement can differ.

What the kernel refuses is reported with its reason, and what rests on something refused isn't tried and is
reported with what it lacks. Nothing is assumed.
-/

open Lean

namespace NatRecursion

/-- What the kernel gets as one declaration is named by its first constant: a mutual group of inductive types with
constructors and recursors, the quotient, or a single constant. -/
def unitOf (src : Source) (n : Name) : Name :=
  let ofGroup : ConstantInfo → Name
    | .inductInfo i => i.all.headD i.name
    | .recInfo r => r.all.headD r.name
    | .quotInfo _ => ``Quot
    | ci => ci.name
  match src n with
  | some (.ctorInfo c) => ((src c.induct).map ofGroup).getD n
  | some ci => ofGroup ci
  | none => n

/-- The constants of a unit that are given to the kernel. -/
def members (src : Source) (u : Name) : List ConstantInfo :=
  match src u with
  | some (.inductInfo i) => (i.all.filterMap src).flatMap fun
    | .inductInfo t => .inductInfo t :: t.ctors.filterMap src
    | c => [c]
  | some c => [c]
  | none => []

/-- The units that `u` needs, types and bodies alike. -/
def needs (src : Source) (u : Name) : NameSet := Id.run do
  if u == ``Quot then return ({} : NameSet).insert ``Eq
  let mut out : NameSet := {}
  for ci in members src u do
    for n in ci.type.getUsedConstants ++ ((bodyOf? ci).map (·.getUsedConstants)).getD #[] do
      let v := unitOf src n
      if v != u then out := out.insert v
  return out

structure State where
  kenv : Kernel.Environment
  done : NameSet := {}
  refused : Array (Name × String) := #[]
  /-- Not tried, with a unit that it lacks. -/
  blocked : Array (Name × Name) := #[]
  failed : NameSet := {}

/-- One type of a group, as the kernel wants it. From 4.38 on it comes with five flags, which the kernel checks or
uses, and which the compiled file has. -/
def typeOf (t : InductiveVal) (ctors : List Constructor) : InductiveType := by
  first
  | exact { name := t.name, type := t.type, ctors, isImpredicative := t.isImpredicative, isK := t.isK
            hasProjections := t.hasProjections, hasEta := t.hasEta, hasLargeElim := t.hasLargeElim }
  | exact { name := t.name, type := t.type, ctors }

/-- Sends a unit to the kernel. -/
def add (src : Source) (u : Name) (kenv : Kernel.Environment) : IO (Except String Kernel.Environment) := do
  let some ci := src u | return .error "not declared"
  if ci.isUnsafe || ci.isPartial then return .error "unsafe or partial"
  let decl : Declaration ← match ci with
    | .defnInfo d => pure (.defnDecl d)
    | .thmInfo t => pure (.thmDecl t)
    | .opaqueInfo o => pure (.opaqueDecl o)
    | .axiomInfo a => pure (.axiomDecl a)
    | .quotInfo _ => pure .quotDecl
    | .inductInfo i =>
      let mut types := []
      for t in i.all do
        let some (.inductInfo t) := src t | return .error s!"{t} is missing from its group"
        let mut ctors := []
        for c in t.ctors do
          let some c := src c | return .error s!"the constructor {c} is missing"
          ctors := ctors ++ [{ name := c.name, type := c.type : Constructor }]
        types := types ++ [typeOf t ctors]
      pure (.inductDecl i.levelParams i.numParams types false)
    | .ctorInfo _ | .recInfo _ => return .error "not a unit"
  match kenv.addDeclCore 0 0 decl (cancelTk? := none) with
  | .ok kenv => return .ok kenv
  | .error e => return .error (← (e.toMessageData {}).toString)

/-- Adds `u` after everything it needs. The stack is explicit, since the chains are long. -/
partial def visit (src : Source) (u : Name) (s : State) : IO State := do
  let mut s := s
  let mut stack : Array (Name × List Name) := #[(u, (needs src u).toList)]
  let mut seen : NameSet := ({} : NameSet).insert u
  while !stack.isEmpty do
    let (v, todo) := stack.back!
    stack := stack.pop
    if s.done.contains v || s.failed.contains v then continue
    match todo with
    | w :: rest =>
      stack := stack.push (v, rest)
      unless s.done.contains w || s.failed.contains w || seen.contains w do
        seen := seen.insert w
        stack := stack.push (w, (needs src w).toList)
    | [] =>
      if let some w := (needs src v).toList.find? (!s.done.contains ·) then
        s := { s with blocked := s.blocked.push (v, w), failed := s.failed.insert v }
      else match ← add src v s.kenv with
        | .ok kenv => s := { s with kenv, done := s.done.insert v }
        | .error e => s := { s with refused := s.refused.push (v, e), failed := s.failed.insert v }
  return s

/-- The kernel's literals stand for these, though no expression names them. -/
def alwaysNeeded : List Name := [``String.ofList, ``Char.ofNat]

/-- Checks the roots and all they need, from nothing. -/
def replay (src : Source) (roots : Array Name) : IO State := do
  let mut s : State := { kenv := (← mkEmptyEnvironment).toKernelEnv }
  for n in alwaysNeeded.toArray ++ roots do s ← visit src (unitOf src n) s
  return s

end NatRecursion
