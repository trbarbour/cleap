import Cleap.Bridge.M127Boundary
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M98Client

/-!
# Cleap.Bridge.M127Tests: an interruption at each point of a small generator (step M127)

doc/reports/REPORT-M127.md. The generator adds a definition and a theorem and records both, under `Atomic.atomically`. Everything here runs on a copy of the state that is dropped, so this module keeps none of it.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M127Boundary
open Cleap.Bridge.E8Rollback (exported gained)
open Cleap.Meta.Atomic (atomically)

namespace Cleap.Bridge.M127Tests

/-! ## The generator -/

/-- Where the token is set. -/
inductive Point where
  /-- Before anything. -/
  | start
  /-- The definition is added, not recorded. -/
  | added
  /-- The kernel is about to check the theorem, and sees the token. -/
  | checking
  /-- The kernel has rejected a wrong theorem, and the reader of the reason is stopped. -/
  | rejected
  /-- All is added and recorded, and the generator hasn't returned. -/
  | finished
  deriving BEq, Repr

def data : Name := `Cleap.Bridge.M127Tests.made
def claim : Name := `Cleap.Bridge.M127Tests.made_eq

/-- `made = 3`, or `made = 4`, which is false. -/
def says (right : Bool) : Declaration :=
  let nat := mkConst ``Nat
  .thmDecl { name := claim, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) nat (mkConst data) (mkRawNatLit (if right then 3 else 4)), value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 3) }

/-- The generator's steps. With `stop? = some p` the token `t` is set at `p`. -/
def steps (t : IO.CancelToken) (stop? : Option Point) (right : Bool) : List (CoreM Unit) :=
  let stopAt (p : Point) : CoreM Unit := if stop? == some p then do t.set; Core.checkInterrupted else pure ()
  [ stopAt .start,
    addDecl (.defnDecl { name := data, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit 3, hints := .abbrev, safety := .safe }),
    do stopAt .added; Cleap.Meta.recordGenerated #[data]; Cleap.Meta.recordDeclOrigin data `m127,
    do
      if stop? == some .checking then t.set
      try addDecl (says right) catch e =>
        stopAt .rejected
        throw e
      Cleap.Meta.recordGeneratedProofs #[claim]
      Cleap.Meta.recordDeclOrigin claim `m127,
    stopAt .finished ]

/-- How the generator is written: one computation, or a command that lifts step after step. An interrupted `liftCoreM` drops what its step did, and an interrupted `liftTermElabM` keeps it. Both keep the steps before. -/
inductive Shape where | whole | stepwise | terms
  deriving BEq

/-- The generator under `atomically`, with a token of its own, called by a program that catches everything and goes on. -/
def attempt (shape : Shape) (guarded : Bool) (stop? : Option Point) (right : Bool) : CommandElabM (Except Exception Unit) := do
  let t ← IO.CancelToken.new
  let xs := steps t stop? right
  match shape with
  | .whole =>
    let x : CoreM Unit := withReader ({ · with cancelTk? := some t }) (atomically (xs.forM id))
    liftCoreM (caught (if guarded then isolated x else x))
  | .stepwise => commanded t (xs.map (liftCoreM ·))
  | .terms => commanded t (xs.map fun x => liftTermElabM (liftM x))
where
  commanded (t : IO.CancelToken) (xs : List (CommandElabM Unit)) : CommandElabM (Except Exception Unit) :=
    let x : CommandElabM Unit := withReader ({ · with cancelTk? := some t }) (atomically (xs.forM id))
    caught (if guarded then isolated x else x)

/-- Runs `x` and drops all it did, also its messages. -/
def scratch {α : Type} (x : CommandElabM α) : CommandElabM α := fun c s => do x c (← ST.mkRef (← s.get))

def ending : Except Exception Unit → CommandElabM String
  | .ok () => return "succeeds"
  | .error e => if e.isInterrupt then return "interrupted" else return s!"error: {(← e.toMessageData.toString).takeWhile (· != '\n') |>.trimAscii}"

/-- What is there now: both names, and the project's extensions that have more entries than `before`. -/
def left (before : Cleap.Bridge.E8Rollback.Exported) : CommandElabM String := do
  let env ← getEnv
  let (_, exts) := gained before (← exported)
  let mine := (exts.filter fun (n, _, _) => (`Cleap).isPrefixOf n).map fun (n, a, b) => s!"{n.getString!} +{b - a}"
  return s!"  the definition: {(Standing.of env data).text}\n  the theorem: {(Standing.of env claim).text}\n  records: {if mine.isEmpty then "none" else ", ".intercalate (mine.mergeSort (· ≤ ·))}"

/-- All that a caller can find out: how the names stand, every extension's number of entries, and the counters for fresh names. -/
def everything : CommandElabM String := do
  let e ← exported
  let env ← getEnv
  let s ← get
  return s!"{repr (Standing.of env data)} {repr (Standing.of env claim)} {e.decls.qsort Name.lt} {e.entries.toList.map (·.2)} {s.ngen.idx} {s.nextMacroScope} {s.messages.toList.length} {s.snapshotTasks.size}"

/-- One case: interrupt, look, and ask again. -/
def case_ (shape : Shape) (guarded : Bool) (p : Point) : CommandElabM Unit := do
  let right := p != .rejected
  let said ← scratch do
    let before ← exported
    let how ← ending (← attempt shape guarded (some p) right)
    let there ← left before
    let again ← ending (← attempt shape guarded none true)
    return s!"{how}\n{there}\n  again: {again}"
  -- Through the boundary the first request leaves nothing at all, and the second gives exactly what it gives without the first.
  if guarded then
    let (a, b) ← scratch do let a ← everything; discard <| attempt shape true (some p) right; return (a, ← everything)
    unless a == b do throwError "the boundary left something:\n{a}\n{b}"
    let clean ← scratch do discard <| attempt shape true none true; everything
    let second ← scratch do discard <| attempt shape true (some p) right; discard <| attempt shape true none true; everything
    unless clean == second do throwError "the second request differs:\n{clean}\n{second}"
  logInfo said

/-! ## Without the boundary

The generator as one `CoreM` computation. After `checking` the theorem is listed though no kernel has checked it. After `rejected` it is listed as a theorem though the kernel has rejected it, and the kernel has Lean's recovery axiom. -/

/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .whole false .start
/--
info: interrupted
  the definition: a definition
  the theorem: nothing
  records: none
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .whole false .added
/--
info: interrupted
  the definition: a definition
  the theorem: a theorem for the elaborator, nothing for the kernel
  records: declOriginExt +1, generatedExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .whole false .checking
/--
info: interrupted
  the definition: a definition
  the theorem: a theorem for the elaborator, an axiom for the kernel
  records: declOriginExt +1, generatedExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .whole false .rejected
/--
info: interrupted
  the definition: a definition
  the theorem: a theorem
  records: declOriginExt +2, generatedExt +1, generatedProofExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .whole false .finished
/-! ## Through the boundary -/

/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .whole true .start
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .whole true .added
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .whole true .checking
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .whole true .rejected
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .whole true .finished
/-! ## As a command of several steps

The interrupted step leaves nothing, but the steps before it stay. After `added` the definition is there and no record names it, which the registration audit forbids. -/

/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .stepwise false .start
/--
info: interrupted
  the definition: a definition
  the theorem: nothing
  records: none
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .stepwise false .added
/--
info: interrupted
  the definition: a definition
  the theorem: nothing
  records: declOriginExt +1, generatedExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .stepwise false .checking
/--
info: interrupted
  the definition: a definition
  the theorem: nothing
  records: declOriginExt +1, generatedExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .stepwise false .rejected
/--
info: interrupted
  the definition: a definition
  the theorem: a theorem
  records: declOriginExt +2, generatedExt +1, generatedProofExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .stepwise false .finished
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .stepwise true .start
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .stepwise true .added
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .stepwise true .checking
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .stepwise true .rejected
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .stepwise true .finished

/-! With `liftTermElabM`, as the public commands do it, the interrupted step stays as well. -/

/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .terms false .start
/--
info: interrupted
  the definition: a definition
  the theorem: nothing
  records: none
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .terms false .added
/--
info: interrupted
  the definition: a definition
  the theorem: a theorem for the elaborator, nothing for the kernel
  records: declOriginExt +1, generatedExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .terms false .checking
/--
info: interrupted
  the definition: a definition
  the theorem: a theorem for the elaborator, an axiom for the kernel
  records: declOriginExt +1, generatedExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .terms false .rejected
/--
info: interrupted
  the definition: a definition
  the theorem: a theorem
  records: declOriginExt +2, generatedExt +1, generatedProofExt +1
  again: error: (kernel) constant has already been declared 'Cleap.Bridge.M127Tests.made'
-/
#guard_msgs in
#eval case_ .terms false .finished
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .terms true .start
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .terms true .added
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .terms true .checking
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .terms true .rejected
/--
info: interrupted
  the definition: nothing
  the theorem: nothing
  records: none
  again: succeeds
-/
#guard_msgs in
#eval case_ .terms true .finished

/-! ## The theorem that no kernel has checked

`made = 4` is false. The check is interrupted before it can say so. -/

/-- A theorem that uses what is left. -/
def user : Declaration := .thmDecl { name := `Cleap.Bridge.M127Tests.relies, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst data) (mkRawNatLit 4), value := mkConst claim }

/-- What a caller that goes on is told about the false theorem, and what becomes of a proof that uses it. -/
def believed : CommandElabM Unit := do
  let said ← scratch do
    let o ← liftCoreM do
      let t ← IO.CancelToken.new
      let x : CoreM Unit := withReader ({ · with cancelTk? := some t }) (atomically ((steps t (some .checking) false).forM id))
      caught x
    let env ← getEnv
    let some c := env.find? claim | throwError "nothing is left"
    let type ← liftTermElabM do return toString (← ppExpr c.type)
    let axioms ← liftCoreM (collectAxioms claim)
    let written := (← mkModuleData env).constNames.contains claim
    let used ← ending (← liftCoreM (caught (withOptions (Elab.async.set · false) (addDecl user))))
    return s!"{← ending o}\n  listed: {type}\n  its axioms: {axioms}\n  written to the module's file: {written}\n  a proof that uses it: {used}"
  logInfo said

/--
info: interrupted
  listed: made = 4
  its axioms: #[]
  written to the module's file: false
  a proof that uses it: error: (kernel) unknown constant 'Cleap.Bridge.M127Tests.made_eq'
-/
#guard_msgs in
#eval believed

/-! ## The check of `#logic_neg_confirm` -/

open Cleap.Bridge.M98Client Cleap.Bridge.NegTable Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)

/-- The two lines that show `boxes` to have no result at 5 and 1. With `c = 2` the first is wrong. -/
def lines (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩

/-- What `M19Confirm.checked` asks the kernel, on wrong evidence, with the token set once the statement is built. The name of the auxiliary theorem is the one that right evidence gets in the same state. -/
def landed (guarded : Bool) : CommandElabM Unit := do
  let ask (c : Int) (stop : Bool) : CommandElabM Name := do
    let t ← IO.CancelToken.new
    withReader ({ · with cancelTk? := some t }) <| atomically <| liftTermElabM do
      let r ← M19Confirm.readAsked (← `((boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes)))
      let w ← mkAppM ``Evidence.guards #[← mkAppM ``lines #[toExpr c]]
      let stmt ← mkEq (← r.at_ ``M206Lazy.confirmMixed ``M206Lazy.confirmMixedAny w) (mkConst ``Bool.true)
      let proof ← mkEqRefl (mkConst ``Bool.true)
      if stop then t.set
      mkAuxLemma [] stmt proof
  let name ← scratch (ask 1 false)
  let said ← scratch do
    let o ← caught (if guarded then isolated (ask 2 true) else ask 2 true)
    let env ← getEnv
    let type ← match env.find? name with
      | some c => liftTermElabM do return s!"\n  it says: {← ppExpr c.type}"
      | none => pure ""
    return s!"{← ending (o.map fun _ => ())}\n  its auxiliary theorem: {(Standing.of env name).text}{type}"
  logInfo said

/--
info: interrupted
  its auxiliary theorem: a theorem for the elaborator, nothing for the kernel
  it says: M206Lazy.confirmMixedAny boxes.negTable (boxes.input 5 1).env boxes.negQuery.body (Evidence.guards (lines 2)) = true
-/
#guard_msgs in
#eval landed false
/--
info: interrupted
  its auxiliary theorem: nothing
-/
#guard_msgs in
#eval landed true

/-- And the evidence is wrong. -/
theorem wrong_evidence : confirmAny boxes.negTable (Inp.env (boxes.input 5 1)) boxes.negQuery.body (.guards (lines 2)) = false := by decide +kernel

/-! ## Otherwise the boundary changes nothing -/

/-- Success, an error and a logged error: the same with the boundary and without it, in all that a caller can find out. After an error the boundary also keeps the counters for fresh names, so these are left out there. -/
def same : CommandElabM Unit := do
  for shape in [Shape.whole, .stepwise, .terms] do
    let run (guarded : Bool) := scratch do let o ← ending (← attempt shape guarded none true); return s!"{o} {← everything}"
    unless (← run true) == (← run false) do throwError "a success differs"
    let wrong (guarded : Bool) := scratch do
      let before ← exported
      let o ← ending (← attempt shape guarded none false)
      return s!"{o}\n{← left before}"
    unless (← wrong true) == (← wrong false) do throwError "an error differs"
    logInfo m!"{← wrong true}"
  let logged (guarded : Bool) := scratch do
    let x : CommandElabM Unit := atomically do liftCoreM (addDecl (says true)) <|> logError "logged"
    let before ← exported
    let old := (← get).messages.toList.length
    let o ← ending (← caught (if guarded then isolated x else x))
    return s!"logs an error and {o}, messages: {(← get).messages.toList.length - old}\n{← left before}"
  unless (← logged true) == (← logged false) do throwError "a logged error differs"
  logInfo (← logged true)

/--
info: error: (kernel) declaration type mismatch, 'Cleap.Bridge.M127Tests.made_eq' has type
  the definition: nothing
  the theorem: nothing
  records: none
---
info: error: (kernel) declaration type mismatch, 'Cleap.Bridge.M127Tests.made_eq' has type
  the definition: nothing
  the theorem: nothing
  records: none
---
info: error: (kernel) declaration type mismatch, 'Cleap.Bridge.M127Tests.made_eq' has type
  the definition: nothing
  the theorem: nothing
  records: none
---
info: logs an error and succeeds, messages: 1
  the definition: nothing
  the theorem: nothing
  records: none
-/
#guard_msgs in
#eval same

/-! ## What the boundary doesn't do -/

/-- The token stays set. So a caller that goes on needs another one, or its next request is interrupted too. A reference that isn't in the state keeps what was written to it. -/
def limits : CommandElabM Unit := do
  let t ← IO.CancelToken.new
  let outside ← IO.mkRef (0 : Nat)
  let x (stop : Bool) : CommandElabM Unit := withReader ({ · with cancelTk? := some t }) do
    outside.modify (· + 1)
    if stop then t.set
    liftCoreM Core.checkInterrupted
  let first ← ending (← caught (isolated (x true)))
  let again ← ending (← caught (isolated (x false)))
  logInfo m!"{first}, then with the same token: {again}\nwritten outside the state: {← outside.get} times"

/--
info: interrupted, then with the same token: interrupted
written outside the state: 2 times
-/
#guard_msgs in
#eval limits

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M127Boundary.Model.isolated_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Model.isolated_ok
/--
info: 'Cleap.Bridge.M127Boundary.Model.isolated_error' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Model.isolated_error
/--
info: 'Cleap.Bridge.M127Boundary.Model.goes_on' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Model.goes_on
/--
info: 'Cleap.Bridge.M127Boundary.Model.bare_goes_on' does not depend on any axioms
-/
#guard_msgs in
#print axioms Model.bare_goes_on

end Cleap.Bridge.M127Tests
