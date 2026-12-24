import Cleap.Bridge.I26Emit
import Cleap.Std.Add
import Cleap.Std.Bool
import Cleap.Std.Prod

/-!
# Cleap.Tests.I26FlatTests: the test on the list of sites, against production's proof (step I26)

doc/TASK-LEAN-AFTER-476.md, I26, items 2 and 3; results in doc/reports/REPORT-I26.md. Three parts: the test on lists, the
three routes to `q.ctx_flat` on generated and on hand-written tables, and lists that aren't the table of the function.
Everything that a route declares here is undone, so no declaration of this module was made by the trial.
-/

open Lean Meta Elab Command
open KicsLean (Site TypeCode)
open Cleap.Std (N)
open Cleap.Meta (generatedProofExt)
open Cleap.Meta.Atomic (atomically restoringEnv dryRun)
open Cleap.Bridge.I26Flat Cleap.Bridge.I26Emit

namespace Cleap.Tests.I26FlatTests

/-! ## The test, on lists -/

abbrev number : Site := .data .nat
abbrev truth : Site := .data .bool
abbrev pair : Site := .data (.prod .nat .bool)

/-- Order doesn't matter to the test, nor to what is read when the numbers are distinct. -/
theorem order : Sites.flat [(0, number), (1, .branch), (2, truth)] = true ∧
    Sites.flat [(2, truth), (0, number), (1, .branch)] = true ∧
    ([0, 1, 2, 3].all fun m => same (Sites.lookup [(0, number), (1, .branch), (2, truth)] m)
      (Sites.lookup [(2, truth), (0, number), (1, .branch)] m)) = true := ⟨rfl, rfl, rfl⟩

/-- A product is found at either end. -/
theorem ends : Sites.flat [(0, pair), (1, .branch), (2, truth)] = false ∧ Sites.flat [(0, truth), (1, .branch), (2, pair)] = false :=
  ⟨rfl, rfl⟩

/-- A number that is missing has no site, and that is flat. -/
theorem missing : Sites.lookup [(0, number), (2, truth)] 1 = none ∧ Sites.read [(0, number)] [] = none ∧
    Sites.read [(0, number)] [0, 0] = none := ⟨rfl, rfl, rfl⟩

/-- **Where the test alone is conservative.** The second entry for site 0 is never read, so the function is flat. The test
refuses it all the same. The separate test for distinct numbers says why. -/
theorem shadowed : Sites.flat [(0, number), (0, pair)] = false ∧
    (∀ p, flatRead (Sites.read [(0, number), (0, pair)] p) = true) ∧ Sites.distinct [(0, number), (0, pair)] = false := by
  refine ⟨rfl, ?_, rfl⟩
  intro p
  match p with
  | [] => rfl
  | [0] => rfl
  | [_ + 1] => rfl
  | _ :: _ :: _ => rfl

/-- The other way round the product is read, and the function isn't flat. -/
theorem conflicting : Sites.distinct [(0, pair), (0, number)] = false ∧ flatRead (Sites.read [(0, pair), (0, number)] [0]) = false :=
  ⟨rfl, rfl⟩

/-- info: 'Cleap.Bridge.I26Flat.flatCtx_of_sites' does not depend on any axioms -/
#guard_msgs in #print axioms flatCtx_of_sites
/-- info: 'Cleap.Bridge.I26Flat.flatCtx_of_values' does not depend on any axioms -/
#guard_msgs in #print axioms flatCtx_of_values
/-- info: 'Cleap.Bridge.I26Flat.Reads.flatCtx_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Reads.flatCtx_iff
/-- info: 'Cleap.Bridge.I26Flat.Reads.iff' does not depend on any axioms -/
#guard_msgs in #print axioms Reads.iff

/-! ## Generated queries: production's whole typing phase against the trial's

The queries are lifted without typing, so that each route starts from the same state. -/

/-- For `calls1`: typed for every argument. -/
@[logic] def callee (x : N) : Bool := atom!(x ≤ 2)

section
set_option cleap.typing false

/-- No site. -/
@[logic] def none0 : Bool := true
/-- One site, a choice; one site, an unknown. -/
@[logic] def choice1 : Bool := false <|> true
@[logic] def free1 : Bool := let x : Bool := free; x
/-- A number, a Boolean and choices. -/
@[logic] def mixed : N := let x : N := free; let _b : Bool := free; x <|> (N.zero <|> N.succ x)
/-- Eight sites. -/
@[logic] def nested : Bool := ((false <|> true) <|> (true <|> false)) <|> ((true <|> true) <|> (false <|> (false <|> true)))
/-- The same number of sites, for the test of the limit: Lean keeps a splitter that it has derived. -/
@[logic] def limited : Bool := false <|> (true <|> (true <|> (false <|> (true <|> (true <|> (false <|> (true <|> false)))))))
/-- A product. -/
@[logic] def product1 : N := let _p : N × N := free; let y : N := free; y
/-- A call, whose sites are in the callee's table. -/
@[logic] def calls1 : N := let x : N := free; callee x &> x
end

/-- What a route leaves of a query's typing. -/
structure Left where
  /-- Statement and axioms of `typed`, `ctx_flat` and `wellTyped_iff_raw`, of those that are there. -/
  theorems : List (Expr × List Name)
  /-- How often each is recorded as a generated proof. -/
  recorded : List Nat
  /-- Every new constant that isn't one of the three. -/
  others : List Name
  deriving BEq

def left (q : Name) (before : Environment) : CommandElabM Left := do
  let env ← getEnv
  let names := [`typed, `ctx_flat, `wellTyped_iff_raw].map (q ++ ·)
  let records := generatedProofExt.getState env
  return {
    theorems := ← (names.filter env.contains).mapM fun n => do
      let some (.thmInfo t) := env.find? n | throwError "{n} is no theorem"
      return (t.type, ((← liftCoreM (collectAxioms n)).qsort Name.lt).toList)
    recorded := names.map fun n => records.foldl (fun k m => if m == n then k + 1 else k) 0
    others := (env.constants.map₂.foldl (init := []) fun acc n _ =>
      if names.contains n || before.contains n then acc else n :: acc).mergeSort (Name.lt · · ) }

/-- The typing phase by production's own function, or by a route of the trial, undone. -/
def leaves (q : Name) (route? : Option Route) : CommandElabM Left := dryRun do
  let before ← getEnv
  match route? with
  | none => Cleap.Meta.emitTyping (q ++ `L)
  | some r => discard <| emitTypingBy r (q ++ `L)
  left q before

/-- **The same three statements, axioms and records by every route.** Returns what production leaves beside them, and the trial's. In
the test after it, production leaves the equations of the match, and its splitter if no other query had the same match. -/
def compare (q : Name) : CommandElabM (List Name × List Name) := do
  let production ← leaves q none
  unless production == (← leaves q (some .cases)) do throwError "{q}: the copy of production leaves something else"
  let sites ← leaves q (some .sites)
  let values ← leaves q (some .values)
  for (o, r) in [(sites, "sites"), (values, "values")] do
    unless o.theorems.map (·.1) == production.theorems.map (·.1) do throwError "{q}, {r}: another statement"
    unless o.theorems.map (·.2) == production.theorems.map (·.2) do
      throwError "{q}, {r}: other axioms: {o.theorems.map (·.2)} and {production.theorems.map (·.2)}"
    unless o.recorded == production.recorded && o.recorded == [1, o.theorems.length - 2, 1] do throwError "{q}, {r}: records {o.recorded}"
  unless sites.others == values.others do throwError "{q}: the two trials differ"
  return (production.others, sites.others)

#guard_msgs in
run_cmd do
  for q in [`none0, `choice1, `free1, `mixed, `nested].map (`Cleap.Tests.I26FlatTests ++ ·) do
    let (production, trial) ← compare q
    unless !production.isEmpty && trial.isEmpty do throwError "{q}: {production} and {trial}"

/-- **Where production has no `q.ctx_flat`, neither has the trial**, and the last theorem comes by production's second way. -/
def notFlat (q : Name) : CommandElabM Bool := do
  discard <| compare q
  return (← leaves q (some .sites)).recorded == [1, 0, 1]

#guard_msgs in
run_cmd for q in [`product1, `calls1].map (`Cleap.Tests.I26FlatTests ++ ·) do
  unless ← notFlat q do throwError "{q} is flat"

/-- `q.ctx_flat` by the three routes, each undone. One line: the query, and the first line of each answer. -/
def threeRoutes (n : Name) : CommandElabM String := do
  let q := `Cleap.Tests.I26FlatTests ++ n
  let answers ← [Route.cases, .sites, .values].mapM fun r => dryRun do
    let why ← emitFlat r q
    unless why.isNone == (← getEnv).contains (q ++ `ctx_flat) do throwError "{q}: refused, and left a declaration"
    return ((why.getD "proved").splitOn "\n").headD ""
  return s!"{n}: {" | ".intercalate answers}"

def showLines (lines : List String) : CommandElabM Unit := logInfo ("\n".intercalate lines)

/--
info: product1: unsolved goals | site 0 has a product type: KicsLean.Site.data (KicsLean.TypeCode.nat.prod KicsLean.TypeCode.nat) | site 0 has a product type: KicsLean.Site.data (KicsLean.TypeCode.nat.prod KicsLean.TypeCode.nat)
calls1: unsolved goals | site 1 calls `callee.ctxR`, whose sites are not in this table | site 1 calls `callee.ctxR`, whose sites are not in this table
-/
#guard_msgs in
run_cmd showLines (← [`product1, `calls1].mapM threeRoutes)

/-! ## Hand-written tables

The shape is the generator's, with products and calls where a test needs them. -/

/-- A function and its context, as the generator declares them. -/
scoped macro "table " n:ident " := " t:term : command => do
  let ctxR := mkIdent (n.getId ++ `ctxR)
  `(def $ctxR : List Nat → Option Site := $t
    def $(mkIdent (n.getId ++ `ctx)) : KicsLean.TypingCtx := fun p => $ctxR (List.reverse p))

table flat3 := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, [] => some .branch | 2, [] => some truth | _, _ => none
-- Another order, and numbers that are missing.
table mixedUp := fun | [] => none | m :: rest => match m, rest with
  | 5, [] => some .branch | 0, [] => some truth | 3, [] => some number | _, _ => none
table first := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some pair | 1, [] => some .branch | 2, [] => some truth | _, _ => none
table last := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, [] => some .branch | 2, [] => some pair | _, _ => none
table calls := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, r => flat3.ctxR r | _, _ => none
table itself := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, r => itself.ctxR r | _, _ => none

/--
info: flat3: proved | proved | proved
mixedUp: proved | proved | proved
first: unsolved goals | site 0 has a product type: pair | site 0 has a product type: pair
last: unsolved goals | site 2 has a product type: pair | site 2 has a product type: pair
calls: unsolved goals | site 1 calls `flat3.ctxR`, whose sites are not in this table | site 1 calls `flat3.ctxR`, whose sites are not in this table
itself: unsolved goals | `Cleap.Tests.I26FlatTests.itself.ctxR` calls itself, so its sites are not a table | `Cleap.Tests.I26FlatTests.itself.ctxR` calls itself, so its sites are not a table
-/
#guard_msgs in
run_cmd showLines (← [`flat3, `mixedUp, `first, `last, `calls, `itself].mapM threeRoutes)

-- A generated function can't have two alternatives for one number: Lean refuses the second.
/--
error: Redundant alternative: Any expression matching
  0, []
will match one of the preceding alternatives
-/
#guard_msgs in
example : List Nat → Option Site := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 0, [] => some pair | _, _ => none

/-! ## Lists that aren't the function's table

The function is `flat3`. Each list goes to the kernel as it is: the reader, which would not make it, is left out. -/

/-- What becomes of `flat3.ctx_flat` with this list and bound: the separate tests, then the kernel. -/
def withList (sites : List (Nat × TermElabM Term)) (bound? : Option Nat := none) : CommandElabM String := restoringEnv do
  let q := `Cleap.Tests.I26FlatTests.flat3
  let name := q ++ `ctx_flat
  let answer ← liftTermElabM do
    let sites ← sites.toArray.mapM fun (n, s) => return (n, ← Term.elabTermEnsuringType (← s) (mkConst ``Site))
    let t := Table.ofSites sites
    let t := { t with bound := bound?.getD t.bound }
    let tests ← try t.require; pure "" catch e => pure s!"{← e.toMessageData.toString}; "
    let proof ← proofBySites (q ++ `ctxR) t
    let ty ← mkAppM ``KicsLean.FlatCtx #[mkConst (q ++ `ctx)]
    let kernel ← match ← (Cleap.Meta.Atomic.attempt .anonymous
        (addDecl (.thmDecl { name, levelParams := [], type := ty, value := proof })) : CoreM _) with
      | .ok () => pure "proved"
      | .error _ => pure s!"refused: {← (← t.explain (q ++ `ctxR)).toString}"
    return tests ++ kernel
  unless (answer.splitOn "proved").length == 2 || !(← getEnv).contains name do throwError "refused, and left a declaration"
  return answer

def nr : TermElabM Term := `(number)
def br : TermElabM Term := `(Site.branch)
def tr : TermElabM Term := `(truth)
def pr : TermElabM Term := `(pair)

/--
info: the table: proved
rearranged: proved
a wrong key: refused: the list and `Cleap.Tests.I26FlatTests.flat3.ctxR` differ at site 2
a site too few (stale): refused: `Cleap.Tests.I26FlatTests.flat3.ctxR` has a site from 2 on, and the list has none
a site too many (stale): refused: the list and `Cleap.Tests.I26FlatTests.flat3.ctxR` differ at site 3
another type (stale): refused: the list and `Cleap.Tests.I26FlatTests.flat3.ctxR` differ at site 2
no list: refused: `Cleap.Tests.I26FlatTests.flat3.ctxR` has a site from 0 on, and the list has none
the same entry twice: site 0 is listed twice; proved
a hidden conflict: site 0 is listed twice; proved
a hidden product: site 0 is listed twice; refused: the list agrees with `Cleap.Tests.I26FlatTests.flat3.ctxR`, and is not flat
a conflict that is read: site 0 is listed twice; refused: the list and `Cleap.Tests.I26FlatTests.flat3.ctxR` differ at site 0
a product in the list only: site 2 has a product type: Cleap.Tests.I26FlatTests.pair; refused: the list and `Cleap.Tests.I26FlatTests.flat3.ctxR` differ at site 2
a bound that is too small: refused: site 2 is not below the bound 2
a larger bound: proved
-/
#guard_msgs in
run_cmd do
  let requests : List (String × CommandElabM String) := [
    ("the table", withList [(0, nr), (1, br), (2, tr)]),
    ("rearranged", withList [(2, tr), (0, nr), (1, br)]),
    ("a wrong key", withList [(0, nr), (1, br), (3, tr)]),
    ("a site too few (stale)", withList [(0, nr), (1, br)]),
    ("a site too many (stale)", withList [(0, nr), (1, br), (2, tr), (3, br)]),
    ("another type (stale)", withList [(0, nr), (1, br), (2, nr)]),
    ("no list", withList []),
    ("the same entry twice", withList [(0, nr), (1, br), (2, tr), (0, nr)]),
    ("a hidden conflict", withList [(0, nr), (1, br), (2, tr), (0, tr)]),
    ("a hidden product", withList [(0, nr), (1, br), (2, tr), (0, pr)]),
    ("a conflict that is read", withList [(0, tr), (0, nr), (1, br), (2, tr)]),
    ("a product in the list only", withList [(0, nr), (1, br), (2, pr)]),
    ("a bound that is too small", withList [(0, nr), (1, br), (2, tr)] (some 2)),
    ("a larger bound", withList [(0, nr), (1, br), (2, tr)] (some 9))]
  showLines (← requests.mapM fun (what, x) => return s!"{what}: {← x}")

/-! ## The limit on work

Production's case split meets Lean's limit when a query has many sites (from 45 on in the family `right`, REPORT-I26). Then
the query has no `ctx_flat`. Here is the same with eight sites and a small limit. The trial stays below it. -/

/--
info: limited: (deterministic) timeout | proved | proved
-/
#guard_msgs in
run_cmd withScope (fun sc => { sc with opts := maxHeartbeats.set sc.opts 200 }) do
  showLines [" | ".intercalate (((← threeRoutes `limited).splitOn " | ").map fun s => (s.splitOn " at `").headD s)]

/-! ## Failure, rollback and retry -/

/-- The names and records below `q`. -/
def traces (q : Name) : CommandElabM (Nat × Nat × Bool) := do
  let env ← getEnv
  return (env.constants.map₂.foldl (fun k n _ => if q.isPrefixOf n then k + 1 else k) 0,
    (generatedProofExt.getState env).foldl (fun k n => if q.isPrefixOf n then k + 1 else k) 0,
    (Cleap.Meta.typedExt.getState env).contains (q ++ `L) || env.contains Cleap.Meta.Atomic.injectedName)

/-- The typing phase with a kernel failure after its own work, then again without one. -/
def injectedThenRetry (route : Route) : CommandElabM String := restoringEnv do
  let q := `Cleap.Tests.I26FlatTests.nested
  let before ← traces q
  let failed ← try
      withScope (fun sc => { sc with opts := Cleap.Meta.Atomic.cleap.test.injectFailure.set sc.opts true }) <|
        atomically (discard <| emitTypingBy route (q ++ `L))
      pure false
    catch _ => pure true
  unless failed && (← traces q) == before do throwError "not undone"
  atomically (discard <| emitTypingBy route (q ++ `L))
  let env ← getEnv
  unless env.contains (q ++ `wellTyped_iff_raw) && (← traces q).2.1 == before.2.1 + 3 do throwError "the retry failed"
  return "failed and left nothing, then proved and recorded"

/--
info: ["failed and left nothing, then proved and recorded", "failed and left nothing, then proved and recorded",
  "failed and left nothing, then proved and recorded"]
-/
#guard_msgs in
#eval show CommandElabM _ from [Route.cases, .sites, .values].mapM injectedThenRetry

/-- A wrong proof that the kernel refuses under the name of the theorem, and the right one after it. -/
def refusedThenRetry : CommandElabM (Bool × Option String) := restoringEnv do
  let q := `Cleap.Tests.I26FlatTests.flat3
  let wrong := proofByValues (`Cleap.Tests.I26FlatTests.first.ctxR) 3
  let ty ← liftTermElabM <| mkAppM ``KicsLean.FlatCtx #[mkConst (q ++ `ctx)]
  let r ← liftCoreM <| (Cleap.Meta.Atomic.attempt .anonymous
    (addDecl (.thmDecl { name := q ++ `ctx_flat, levelParams := [], type := ty, value := wrong })) : CoreM _)
  return (r matches .error _, ← emitFlat .sites q)

/--
info: (true, none)
-/
#guard_msgs in
#eval refusedThenRetry

end Cleap.Tests.I26FlatTests
