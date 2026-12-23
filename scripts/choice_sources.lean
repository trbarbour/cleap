import Lean

/-!
Which declarations need `Classical.choice` only because of well-founded recursion, and through which
declaration of core (step I17C, part 2). Run in a built tree on Lean 4.37.1 or 4.38:

    lake env lean --run scripts/choice_sources.lean OUT SCOPE MODULE ...

`SCOPE` is a table of `scripts/conservativity` (the names in its first column are counted), or `-` for every
constant of the modules that don't come with Lean. Three graphs of the same environment are compared: the
stock one; the one without the bodies of the three declarations that see the general operator; and the one
without the body of `Nat.strongRecOn` alone. A constant counts as cleared if it reaches the axiom in the first
graph and not in the other. That is a count and no certificate: no body is replaced here and no kernel runs.

`OUT` gets the constants that the second clears and the third doesn't, and each constant that mentions the
general operator directly, with its module.
-/

open Lean

/-- The declarations of `Init/WF.lean` that see how `fixF` is made. -/
def interface : List Name := [`WellFounded.fixF, `WellFounded.fixGraph_fixF, `WellFounded.fixF_eq]

/-- What a constant mentions, bodies included but for those of `cut`. -/
def mentions (cut : List Name) (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ if cut.contains c.name then #[] else match c with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo t => t.value.getUsedConstants
    | .opaqueInfo o => o.value.getUsedConstants
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo c => #[c.induct]
    | .recInfo r => r.all.toArray
    | _ => #[]

/-- The constants that reach the axiom. -/
def needChoice (consts : Array ConstantInfo) (index : Std.HashMap Name Nat) (cut : List Name) : Array Bool :=
  Id.run do
    let mut users : Array (Array Nat) := Array.replicate consts.size #[]
    for h : i in [0:consts.size] do
      for n in mentions cut consts[i] do
        if let some j := index[n]? then users := users.modify j (·.push i)
    let some choice := index[``Classical.choice]? | return Array.replicate consts.size false
    let mut marks := (Array.replicate consts.size false).set! choice true
    let mut stack := #[choice]
    while h : stack.size > 0 do
      let i := stack[stack.size - 1]
      stack := stack.pop
      for j in users[i]! do
        unless marks[j]! do
          marks := marks.set! j true
          stack := stack.push j
    return marks

unsafe def main (args : List String) : IO UInt32 := do
  let out :: scope :: modules := args
    | IO.eprintln "usage: choice_sources.lean OUT SCOPE MODULE ..."; return 2
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun m => { module := m.toName }) {}
  let consts := (env.constants.toList.map (·.2)).toArray
  let index : Std.HashMap Name Nat := consts.zipIdx.foldl (fun m (c, i) => m.insert c.name i) {}
  let moduleOf (n : Name) : Name :=
    ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
  let ours : Array Nat ← if scope == "-" then
      pure <| (Array.range consts.size).filter fun i =>
        !([`Init, `Std, `Lean, `Lake] : List Name).contains (moduleOf consts[i]!.name).getRoot
    else do
      let byName : Std.HashMap String Nat := consts.zipIdx.foldl (fun m (c, i) => m.insert (toString c.name) i) {}
      (← IO.FS.lines scope).mapM fun l => match byName[(l.splitOn "\t").headD ""]? with
        | some i => pure i
        | none => throw <| .userError s!"in the scope but not in the modules: {l}"
  let stock := needChoice consts index []
  let general := needChoice consts index interface
  let one := needChoice consts index [`Nat.strongRecOn]
  let need := ours.filter (stock[·]!)
  let cleared := need.filter (!general[·]!)
  let left := cleared.filter (one[·]!)
  IO.println s!"{ours.size} constants, {need.size} need the axiom; {cleared.size} of them only through the general \
    operator; {cleared.size - left.size} of these only through Nat.strongRecOn"
  let h ← IO.FS.Handle.mk out .write
  for i in left do h.putStrLn s!"left\t{consts[i]!.name}\t{moduleOf consts[i]!.name}"
  for c in consts do
    if (mentions [] c).any fun n => n == `WellFounded.fix || n == `WellFounded.fix_eq || interface.contains n then
      h.putStrLn s!"direct\t{c.name}\t{moduleOf c.name}"
  return 0
