import Lean
import Cleap.Meta.Capability

/-!
# Cleap.Bridge.TargetCompare: generated statements against hand targets (step G7.1, H1)

doc/TASK-G7.md G7.1, H1; Fable's ruling on the G7 plan (E). A test command, emitting nothing:

  `#compare_target gen hand` (the library frontiers must be equal)
  `#compare_target gen hand frontier_may_differ` (their difference is reported, to be pinned)
  `… through M₁ M₂` (the hand target's helpers are also in the modules `Mᵢ`)

compares a generated declaration `gen` with its hand-written target `hand`, both in the current
module (the hand target's query is the same `@[logic]` definition the generator read):

1. **Statement**: the two types are definitionally equal at default transparency (the generated
   abbreviations, `q.sel`, `q.body`, `q.iface`, … unfold); if only `.all` makes them equal, that is
   reported, and it is an error when neither does.
2. **Library frontier**: from each proof's value, the constants it uses, closed transitively through
   the values of the current module's declarations (the hand target's helpers, the generated
   declarations), stopped at the first imported constant or declaration of the query made by
   `@[logic]` (`q.good`, `q.L`, …: shared by both, part of the frontier). Only theorems are
   compared: the frontier is the proof's dependencies, not the definitions its terms mention (two
   terms of one statement may name different, definitionally equal, definitions). The two sets are
   compared: equal, or their symmetric difference printed (and an error without
   `frontier_may_differ`).
3. **No hand constant in the generated proof**: the generated closure reaches no declaration of the
   current module outside the generated query's namespace.
4. **Axioms**: the two proofs depend on the same axioms, within `propext` and `Quot.sound`.

A failed check is an error naming it; a passing comparison prints one line per check.
-/

namespace Cleap.Bridge.TargetCompare

open Lean Meta Elab Command

/-- The constants that the value or the proof of `c` uses; none for a constant that has neither by its kind.
It may stand here for "no body": `frontier` looks only through declarations of this module, or of those named,
whose bodies are loaded, and stops at every other one. -/
def usedOf (env : Environment) (c : Name) : Array Name :=
  match Cleap.Meta.bodyOf env c with
  | .value v | .sealed v => v.getUsedConstants
  | _ => #[]

/-- Whether a constant is declared in the current module, or in one of the modules `mods` (the hand
target's modules, `through …`). -/
def isLocal (env : Environment) (c : Name) (mods : List Name := []) : Bool :=
  env.contains c && match env.getModuleIdxFor? c with
    | none => true
    | some i => mods.contains (env.header.moduleNames[i.toNat]!)

/-- Whether a constant, or a declaration it is an auxiliary of, was emitted by a command that
records its origin (the pair source and graph requests). -/
def hasOrigin (env : Environment) : Name → Bool
  | .anonymous => false
  | c@(.str p _) | c@(.num p _) =>
    (Cleap.Meta.findIn Cleap.Meta.declOriginExt env c).isSome || hasOrigin env p

/-- Whether to look through a constant: a declaration of this module, except the query's own
declarations made by `@[logic]` (`q.L`, `q.ctx`, `q.good`, …), which both proofs share and which
count as part of the frontier. -/
def expand (env : Environment) (q : Name) (mods : List Name) (c : Name) : Bool :=
  isLocal env c mods && (!q.isPrefixOf c || hasOrigin env c)

/-- Whether a constant is a theorem (a proof dependency; definitions and constructors the terms
mention are not compared: two terms of one statement may differ in them, `rfl`-equal). -/
def isTheorem (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.thmInfo _) => true
  | _ => false

/-- **The library frontier** of a proof: the constants reached through the declarations it looks
through (`expand`), stopped at the first one it doesn't. Also returns the declarations looked
through. -/
def frontier (env : Environment) (q : Name) (mods : List Name) (roots : Array Name) :
    NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut lib : NameSet := {}
  let mut looked : NameSet := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if expand env q mods c then
        looked := looked.insert c
        todo := (usedOf env c).toList ++ todo
      else if isTheorem env c then
        lib := lib.insert c
  return (lib, looked)

/-- The constants of a target's proof (the roots of its frontier). A target without one is refused: its frontier
would be empty, and two empty ones are equal. -/
def proofRoots (c : Name) : CoreM (Array Name) := do
  let some v := Cleap.Meta.valueOrProof? (← getConstInfo c)
    | throwError "#compare_target: `{c}` has no proof, so there is nothing to compare"
  return v.getUsedConstants

/-- The axioms a constant depends on, sorted. -/
def axiomsOf (c : Name) : CoreM (List Name) := do
  let axs ← Lean.collectAxioms c
  return axs.toList.mergeSort (fun a b => a.toString ≤ b.toString)

/-- `#compare_target gen hand [frontier_may_differ]`. -/
syntax (name := compareTarget)
  "#compare_target " ident ident (" frontier_may_differ")? (" through " ident+)? : command

/-- The generated query's namespace: the declaration's prefix (`q.graphCovers` → `q`). -/
def queryOf (gen : Name) : Name := gen.getPrefix

@[command_elab compareTarget]
def elabCompareTarget : CommandElab := fun stx => do
  let gen ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  let hand ← liftCoreM (realizeGlobalConstNoOverload stx[2])
  let mayDiffer := !stx[3].isNone
  let mods : List Name := if stx[4].isNone then [] else (stx[4][1].getArgs.map (·.getId)).toList
  let env ← getEnv
  let some gci := env.find? gen | throwError "#compare_target: `{gen}` not found"
  let some hci := env.find? hand | throwError "#compare_target: `{hand}` not found"
  -- 1. The statements.
  let stmtLine ← liftTermElabM do
    if ← isDefEq gci.type hci.type then
      return m!"statement: definitionally equal (default transparency)"
    else if ← withTransparency .all (isDefEq gci.type hci.type) then
      return m!"statement: definitionally equal only at transparency `all`"
    else
      throwError m!"#compare_target: the statement of `{gen}` is not the hand target's \
        `{hand}`:{indentExpr gci.type}\nagainst{indentExpr hci.type}"
  -- 2. The library frontiers.
  let q := queryOf gen
  let (gLib, gLoc) := frontier env q mods (← liftCoreM (proofRoots gen))
  let (hLib, _) := frontier env q mods (← liftCoreM (proofRoots hand))
  let onlyG := gLib.toList.filter (!hLib.contains ·) |>.mergeSort (fun a b => a.toString ≤ b.toString)
  let onlyH := hLib.toList.filter (!gLib.contains ·) |>.mergeSort (fun a b => a.toString ≤ b.toString)
  let frontLine ← if onlyG.isEmpty && onlyH.isEmpty then
      pure m!"library frontier: equal ({gLib.size} constants)"
    else if mayDiffer then
      pure m!"library frontier: differs; only generated: {onlyG}; only hand: {onlyH}"
    else
      throwError m!"#compare_target: the library frontier of `{gen}` differs from the hand \
        target's; only generated: {onlyG}; only hand: {onlyH}"
  -- 3. No hand constant in the generated closure.
  let handReached := gLoc.toList.filter (fun c => !q.isPrefixOf c) |>.mergeSort
    (fun a b => a.toString ≤ b.toString)
  unless handReached.isEmpty do
    throwError m!"#compare_target: the generated proof of `{gen}` reaches declarations of this \
      module outside `{q}`: {handReached}"
  -- 4. Axioms.
  let ga ← liftCoreM (axiomsOf gen)
  let ha ← liftCoreM (axiomsOf hand)
  unless ga == ha do
    throwError m!"#compare_target: axioms differ: `{gen}` {ga}, `{hand}` {ha}"
  unless ga.all (· ∈ [``propext, ``Quot.sound]) do
    throwError m!"#compare_target: `{gen}` depends on axioms outside propext, Quot.sound: {ga}"
  logInfo m!"#compare_target {gen} against {hand}:\n  {stmtLine}\n  {frontLine}\n  generated \
    closure: no hand declaration\n  axioms: {ga}"

end Cleap.Bridge.TargetCompare
