import Lean

/-!
# Upgrade probe: `backward.match.sparseCases` (step I21.3, doc/TASK-I21.md R4; doc/CHECKS.md UP1)

    lean scripts/upgrade/SparseCases.lean        -- with the `lean` of the version in question; no library is needed

Run this **before** a port, with the new version, and it is run by the self-tests of the checks on the pinned one.

**The debt.** By Lean 4.36.0 (not yet in 4.25.0) a `match` that doesn't name every constructor is compiled
to a case split on the constructors it does name, and a proof that the value isn't one of them: a test of the
constructor's position in a bit mask. The bit operations of core are defined with `propext`, so a plain program depends
on an axiom, against L13 and rule R8. `lakefile.toml` therefore sets `backward.match.sparseCases = false`. Its name says that it can go.

**What is compared** is the path from each definition to each axiom, constant by constant, and no message of Lean's:

| Definition | Option `false` | Option `true` |
| --- | --- | --- |
| `leaves`, a match with a last alternative for the rest | no axiom | `propext`, by the path in `sparsePath` |
| `leavesAll`, the same function with every constructor named | no axiom | no axiom |
| `leavesRec`, the same function by the type's own case split | no axiom | no axiom |

**If the option is gone, or no longer helps, repair before the port**, in this order:

1. Look whether the operation at the end of the path still uses the axiom. If it doesn't, nothing is to be repaired.
2. Write the matches of every definition that must have no axiom (R8's modules, and what a generator emits) as
   `leavesAll`: with every constructor named, and no alternative for the rest.
3. Where that is too long, use `leavesRec`'s form behind a law that states the equations, and use the law.
4. The generators read matchers with every constructor (`Cleap/Meta/CaseTree.lean`, `matcherTree`). A user's match with
   an alternative for the rest would reach them in the new form: read that form, or refuse it by name.

Don't raise the profile of a computation to `propext` instead: that changes L13 and is Tim's decision.
-/

open Lean Elab Command

namespace SparseCases

inductive T where
  | leaf
  | num (n : Nat)
  | node (a b : T)
  | mark (t : T)

def option : Name := `backward.match.sparseCases

/-- The paths from `n` to each axiom it depends on: a shortest one each, from `n` to the axiom. All constants of types,
bodies and proofs are followed, in a file without a `module` header, where every body is loaded. -/
def axiomPaths (env : Environment) (n : Name) : Array (List Name) := Id.run do
  let mut before : NameMap Name := {}
  let mut seen : NameSet := ({} : NameSet).insert n
  let mut queue := #[n]
  let mut at_ := 0
  let mut out := #[]
  while h : at_ < queue.size do
    let c := queue[at_]
    at_ := at_ + 1
    let some info := env.find? c | continue
    if info matches .axiomInfo _ then
      let mut path := [c]
      let mut m := c
      for _ in [0:queue.size] do
        let some p := before.find? m | break
        path := p :: path
        m := p
      out := out.push path
    for d in info.getUsedConstantsAsSet.toArray.qsort Name.lt do
      unless seen.contains d do
        seen := seen.insert d
        before := before.insert d c
        queue := queue.push d
  return out

/-- The definitions, elaborated with the option at `value`, and the paths of each. The environment is left as it was. -/
def pathsWith (value : Bool) : CommandElabM (List (Name × Array (List Name))) := do
  let env ← getEnv
  let ds ← [← `(def $(mkIdent `leaves) : T → Nat | .leaf => 1 | .mark _ => 2 | _ => 0),
    ← `(def $(mkIdent `leavesAll) : T → Nat | .leaf => 1 | .mark _ => 2 | .num _ => 0 | .node _ _ => 0),
    ← `(def $(mkIdent `leavesRec) (t : T) : Nat := T.casesOn t 1 (fun _ => 0) (fun _ _ => 0) (fun _ => 2)),
    -- The three are the same function: what is offered as a repair computes the same.
    ← `(example (t : T) : $(mkIdent `leaves) t = $(mkIdent `leavesAll) t ∧ $(mkIdent `leaves) t = $(mkIdent `leavesRec) t := by
          cases t <;> exact ⟨rfl, rfl⟩)].mapM pure
  withScope (fun s => { s with opts := s.opts.insert option (.ofBool value) }) do ds.forM (elabCommand ·)
  if (← get).messages.hasErrors then throwError "the probe's definitions don't compile with the option at {value}"
  let made ← getEnv
  setEnv env
  return [`leaves, `leavesAll, `leavesRec].map fun n => (n, axiomPaths made (`SparseCases ++ n))

/-- The path that the option avoids, on Lean 4.36.0. The first four steps say what the match needs, the others how core
proves that its bit operation ends. Another path to the same axiom is no fault of the port: look, and write it here. -/
def sparsePath : List Name :=
  [`SparseCases.leaves, `SparseCases.leaves.match_1, ``Nat.hasNotBit, ``Nat.land, ``Nat.bitwise, `Nat.bitwise._unary,
   mkPrivateNameCore `Init.Data.Nat.Bitwise.Basic `Nat.bitwise._unary._proof_1, ``Nat.bitwise_rec_lemma,
   ``Nat.div_lt_self, ``and_self, ``propext]

def expected (value : Bool) : List (Name × Array (List Name)) :=
  [(`leaves, if value then #[sparsePath] else #[]), (`leavesAll, #[]), (`leavesRec, #[])]

run_cmd do
  let after := "The header of scripts/upgrade/SparseCases.lean says what to repair before a port."
  unless (← getOptionDecls).contains option do
    throwError "Lean {Lean.versionString} has no option `{option}`, which lakefile.toml sets. {after}"
  for value in [false, true] do
    for ((n, found), (_, want)) in (← pathsWith value).zip (expected value) do
      unless found == want do
        throwError "Lean {Lean.versionString}, `{option}` at {value}: `{n}` reaches axioms by {found}, expected {want}. {after}"
  logInfo m!"Lean {Lean.versionString}: `{option}` does what it is set for"

end SparseCases
