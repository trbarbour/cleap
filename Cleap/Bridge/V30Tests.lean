import Cleap.Bridge.V28Tests
import Cleap.Bridge.V30Equations

/-!
# Cleap.Bridge.V30Tests: the stages behind refusal G3's exception, each run apart (steps V30.1 and V30.2)

doc/TASK-LEAN-AFTER-451.md, V30. Test module. Production runs the class's decision, the statement, the writer, the
comparison and the check of the evidence one after another, and the first that fails answers for all. Here each of
five stages is run on a unit whatever the others said:

* **types**: the class's own check of the two functions' types (`V24Decide.misfit?`, and the type of `u.L`);
* **statement**: whether the obligation elaborates for the unit, on the unchanged unit's term and table, and whether
  it is about the unit's functions as they are (`direct?`);
* **writer**: whether the class can write the unit at all;
* **comparison**: whether the unit is what was written (`PairGen.writtenFault?`);
* **proof**: whether Lean proves the statement, anew, on the unchanged unit's term and table.

A failure to elaborate is an outcome of its own (`Outcome.noText`): it isn't a refusal by a check. The last two lines
of a report are the validator's answer without anything of the class's own checks, and production's.
-/

namespace Cleap.Bridge.V30Tests

open Lean Meta Elab
open Cleap.Bridge.V24Decide (Subject Found decideUnit misfit? stated FuelTy)
open Cleap.Bridge.V33Before (oblType)
open Cleap.Bridge.V26Tests (same bound0 sameUnit declare carry exceptionText)
open Cleap.Bridge.V30Equations
open Cleap.Meta.PairGen (G3Checker G3Function G3Reading G3Site G3Written checkedUnit g3Exception writtenFault? sitesOf)

/-! ## V30.1: the eight equations of every admitted unit in scope

`scripts/v30/units.lean` does the same for every unit of the tree. The hand-written units spell the type of a
predicate in three ways. In the first it is the class's; in the second it is written out; in the third it is another
name for it. -/

/--
info: List.filter
  List.filter.G, on variable 6, List.L.nil: the same expression
  List.filter.G, on variable 6, List.L.choice, runs List.filter.G: the same expression
  List.filter.G, on variable 6, List.L.fail: the same expression
  List.filter.G, on variable 6, List.L.hole, runs its variable k: the same expression
  List.filter.G, on variable 6, List.L.guard, runs List.filter.G: the same expression
  List.filter.G, on variable 6, List.L.cut: the same expression
  List.filter.L, on variable 2, Nat.zero, runs List.filter.G: the same but for types of binders; 1 pair to convert
  List.filter.L, on variable 2, Nat.succ, runs List.filter.G: the same but for types of binders that aren't compared
---
info: Cleap.Bridge.V23Lams.reject
  Cleap.Bridge.V23Lams.reject.G, on variable 6, List.L.nil: the same expression
  Cleap.Bridge.V23Lams.reject.G, on variable 6, List.L.choice, runs Cleap.Bridge.V23Lams.reject.G: the same expression
  Cleap.Bridge.V23Lams.reject.G, on variable 6, List.L.fail: the same expression
  Cleap.Bridge.V23Lams.reject.G, on variable 6, List.L.hole, runs its variable k: the same expression
  Cleap.Bridge.V23Lams.reject.G, on variable 6, List.L.guard, runs Cleap.Bridge.V23Lams.reject.G: the same expression
  Cleap.Bridge.V23Lams.reject.G, on variable 6, List.L.cut: the same expression
  Cleap.Bridge.V23Lams.reject.L, on variable 2, Nat.zero, runs Cleap.Bridge.V23Lams.reject.G: the same but for types of binders; 1 pair to convert
  Cleap.Bridge.V23Lams.reject.L, on variable 2, Nat.succ, runs Cleap.Bridge.V23Lams.reject.G: the same but for types of binders that aren't compared
---
info: Cleap.Bridge.V23Lams.inside
  Cleap.Bridge.V23Lams.inside.G, on variable 6, List.L.nil: the same expression
  Cleap.Bridge.V23Lams.inside.G, on variable 6, List.L.choice, runs Cleap.Bridge.V23Lams.inside.G: the same expression
  Cleap.Bridge.V23Lams.inside.G, on variable 6, List.L.fail: the same expression
  Cleap.Bridge.V23Lams.inside.G, on variable 6, List.L.hole, runs its variable k: the same expression
  Cleap.Bridge.V23Lams.inside.G, on variable 6, List.L.guard, runs Cleap.Bridge.V23Lams.inside.G: the same expression
  Cleap.Bridge.V23Lams.inside.G, on variable 6, List.L.cut: the same expression
  Cleap.Bridge.V23Lams.inside.L, on variable 2, Nat.zero, runs Cleap.Bridge.V23Lams.inside.G: the same but for types of binders; 1 pair to convert
  Cleap.Bridge.V23Lams.inside.L, on variable 2, Nat.succ, runs Cleap.Bridge.V23Lams.inside.G: the same but for types of binders that aren't compared
---
info: Cleap.Bridge.V23Lams.redex
  Cleap.Bridge.V23Lams.redex.G, on variable 6, List.L.nil: the same expression
  Cleap.Bridge.V23Lams.redex.G, on variable 6, List.L.choice, runs Cleap.Bridge.V23Lams.redex.G: the same expression
  Cleap.Bridge.V23Lams.redex.G, on variable 6, List.L.fail: the same expression
  Cleap.Bridge.V23Lams.redex.G, on variable 6, List.L.hole, runs its variable k: the same expression
  Cleap.Bridge.V23Lams.redex.G, on variable 6, List.L.guard, runs Cleap.Bridge.V23Lams.redex.G: the same expression
  Cleap.Bridge.V23Lams.redex.G, on variable 6, List.L.cut: the same expression
  Cleap.Bridge.V23Lams.redex.L, on variable 2, Nat.zero, runs Cleap.Bridge.V23Lams.redex.G: the same but for types of binders; 1 pair to convert
  Cleap.Bridge.V23Lams.redex.L, on variable 2, Nat.succ, runs Cleap.Bridge.V23Lams.redex.G: the same but for types of binders that aren't compared
-/
#guard_msgs in
#eval show MetaM Unit from do
  for u in [`List.filter] ++ [`reject, `inside, `redex].map (`Cleap.Bridge.V23Lams ++ ·) do
    let some s ← V24Decide.subject? u | throwError "not lifted"
    unless (← checkedUnit s.G) matches .proved _ do throwError "`{u}` isn't admitted"
    logInfo (← table s)

/-! ## A unit with several places changed -/

/-- One command of the unit's text, what is in it, and what is put there. Every place is changed, and there has to
be one. -/
structure Edit where
  command : Nat
  old : String
  new : String

/-- The unit `V26Tests.same` with these edits, and with the commands `more` put before command `place`. -/
def edited (more : List String) (edits : List Edit) (place : Nat := 0) : MetaM (List String) := do
  let mut cmds := same bound0 1 2
  for e in edits do
    let some text := cmds[e.command]? | throwError "no such command"
    unless (text.splitOn e.old).length > 1 do throwError "`{e.old}` is not there"
    cmds := cmds.set e.command (text.replace e.old e.new)
  return cmds.take place ++ more ++ cmds.drop place

/-- The type of a predicate as `V26Tests.same` has it. -/
def pred : String := "Cleap.Bridge.V20Filter.Pred α"

/-- The unit with a predicate of another type, in the level and in the fuel function. -/
def predicate (ty : String) : List Edit := [⟨2, pred, ty⟩, ⟨3, pred, ty⟩]

/--
info: same
  same.G, on variable 6, List.L.nil: the same expression
  same.G, on variable 6, List.L.choice, runs same.G: the same expression
  same.G, on variable 6, List.L.fail: the same expression
  same.G, on variable 6, List.L.hole, runs its variable k: the same expression
  same.G, on variable 6, List.L.guard, runs same.G: the same expression
  same.G, on variable 6, List.L.cut: the same expression
  same.L, on variable 2, Nat.zero, runs same.G: the same expression
  same.L, on variable 2, Nat.succ, runs same.G: the same expression
---
info: same
  same.G, on variable 6, List.L.nil: the same expression
  same.G, on variable 6, List.L.choice, runs same.G: the same expression
  same.G, on variable 6, List.L.fail: the same expression
  same.G, on variable 6, List.L.hole, runs its variable k: the same expression
  same.G, on variable 6, List.L.guard, runs same.G: the same expression
  same.G, on variable 6, List.L.cut: the same expression
  same.L, on variable 2, Nat.zero, runs same.G: the same but for types of binders; 1 pair to convert
  same.L, on variable 2, Nat.succ, runs same.G: the same but for types of binders that aren't compared
---
info: same
  same.G, on variable 6, List.L.nil: the same expression
  same.G, on variable 6, List.L.choice, runs same.G: the same expression
  same.G, on variable 6, List.L.fail: the same expression
  same.G, on variable 6, List.L.hole, runs its variable k: the same expression
  same.G, on variable 6, List.L.guard, runs same.G: the same expression
  same.G, on variable 6, List.L.cut: the same expression
  same.L, on variable 2, Nat.zero, runs same.G: the same but for types of binders; 1 pair to convert
  same.L, on variable 2, Nat.succ, runs same.G: the same but for types of binders that aren't compared
-/
#guard_msgs in
#eval show MetaM Unit from do
  for (before, ty) in [([], pred), ([], "(KicsLean.Supply → α → _root_.Bool.L)"),
      (["def Named (α : Type) : Type := KicsLean.Supply → α → _root_.Bool.L"], "Named α")] do
    withoutModifyingEnv do
      declare (← edited before (predicate ty))
      logInfo (← table sameUnit)

-- The class writes one text for all units, with their names in it. So by `V30Runs.Alike.rename` what holds for the
-- arms of one level holds for those of any. The fuel function's arms take the types of their binders from its own.
/-- info: [(true, true), (true, true), (true, true)] -/
#guard_msgs in
#eval show MetaM _ from do
  let arms (f : G3Function) : List (Name × V30Runs.Txt) := f.arms.map fun (c, e) => (c, txt e)
  let filter : MetaM _ := return (arms (← (V29Write.levelArms ``List.filter.G).run'),
    arms (← (V29Write.fuelArms ``List.filter.L ``List.filter.G).run'))
  let (level, fuel) ← filter
  [`reject, `inside, `redex].mapM fun u => do
    let u := `Cleap.Bridge.V23Lams ++ u
    let name (n : Name) : Name := if n == ``List.filter.G then u ++ `G else if n == ``List.filter.L then u ++ `L else n
    let renamed (l : List (Name × V30Runs.Txt)) := l.map fun (c, e) => (c, e.rename name)
    return (arms (← (V29Write.levelArms (u ++ `G)).run') == renamed level,
      arms (← (V29Write.fuelArms (u ++ `L) (u ++ `G)).run') == renamed fuel)

/-! ## V30.2: the stages -/

/-- What a stage came to. -/
inductive Outcome where
  | passes
  /-- A check looked at the unit, and refused it. -/
  | refuses (why : String)
  /-- There was nothing to check: a term for this unit doesn't elaborate. -/
  | noText (why : String)

def Outcome.text : Outcome → String
  | .passes => "passes"
  | .refuses why => s!"refused: {why}"
  | .noText why => s!"doesn't elaborate: {why}"

/-- The first line of an error. -/
def firstLine (e : Exception) : MetaM String :=
  return ((← (← addMessageContextFull e.toMessageData).toString).takeWhile (· != '\n')).toString

/-- Runs a stage apart: it leaves nothing behind. -/
def apart {α : Type} (x : MetaM α) : MetaM (Except String α) := withoutModifyingState do
  try return .ok (← x) catch e => return .error (← firstLine e)

/-- **types**: the class's own check. -/
def types (u : Subject) : MetaM Outcome := do
  if let some why ← misfit? u then return .refuses why
  if ← isDefEq (← getConstInfo (u.unit ++ `L)).type (mkConst ``FuelTy) then return .passes
  return .refuses s!"`{u.unit ++ `L}` has another type"

/-- **Whether a statement is about the unit's functions as they are**: the first three arguments of the obligation
are the fuel function, the level and the matcher at the statement's own type and instance. The first that isn't,
where there is one. An elaborator may put a coercion there. -/
def direct? (u : Subject) (statement : Expr) : MetaM (Option String) :=
  forallTelescope statement fun xs p => do
    let args := p.getAppArgs
    unless p.isAppOf ``V23Rec.Obl && args.size ≥ 5 do return some "it is another statement"
    for f in [u.unit ++ `L, u.G, u.matcher], a in args.extract (args.size - 5) (args.size - 2) do
      unless a == mkAppN (mkConst f) xs do return some s!"it is about `{← ppExpr a}`"
    return none

/-- **statement**: the obligation, with the unit's data in scope. -/
def statement (u : Subject) : MetaM Outcome := do
  match ← apart do
    let s ← (oblType u).run'
    check s
    direct? u s with
  | .error why => return .noText why
  | .ok (some why) => return .refuses why
  | .ok none => return .passes

/-- What the unchanged unit was read as. -/
def reading : MetaM Found := withoutModifyingEnv do
  declare (same bound0 1 2)
  match ← decideUnit sameUnit with
  | .ok f => return f
  | .error w => throwError w.message

/-- The class's writer on the unchanged unit's data. -/
def write (u : Subject) (f : Found) : MetaM G3Written := V29Write.write u (V23Arm.quoteTm f.term) f.ops

/-- **writer**, and **comparison** where there is something to compare. -/
def writing (u : Subject) (w : MetaM G3Written) : MetaM (Outcome × Option Outcome) := do
  match ← apart w with
  | .error why => return (.noText why, none)
  | .ok w =>
    match ← apart (writtenFault? u.G w) with
    | .error why | .ok (some why) => return (.passes, some (.refuses (why.takeWhile (· != '\n')).toString))
    | .ok none => return (.passes, some .passes)

/-- **proof**: whether the kernel takes the unchanged unit's evidence here; where it doesn't, whether Lean proves the
unit's equations and the obligation anew. What is proved stays. Without a proof, the data is declared alone. -/
def prove (u : Subject) (f : Found) (ds : List Declaration) : MetaM (Outcome × String) := do
  let before ← saveState
  if (← carry u.unit ds) == "takes" then return (.passes, ", by the unchanged unit's theorem")
  before.restore
  try
    withOptions (Elab.async.set · false) (V23Class.prove u f (oblType u)).run'
    if (← getThe Core.State).messages.hasErrors then throwError "an error"
    return (.passes, ", by a new proof")
  catch e =>
    let why ← firstLine e
    before.restore
    withOptions (Elab.async.set · false) <| (ds.take 2).forM fun d => (addDecl d : CoreM Unit)
    return (.refuses why, "")

/-- **The validator with nothing of the class's own checks**: the statement for the unit as it is, on the data that is
given, the writer, and the evidence under the unit's name. -/
def alone (u : Subject) (f : Found) (w : MetaM G3Written) : G3Checker where
  obligation _ := do G3Reading.ofStated (← stated f (← (oblType u).run'))
  write _ _ _ := w
  propose _ := return u.unit ++ `occObl

def answer (c : G3Checker) (G : Name) : MetaM String :=
  return ((exceptionText (← g3Exception (return some c) G)).takeWhile (· != '\n')).toString

/-- **Every stage on the unit `same`**, declared by `cmds`. `change` is done to what the class writes, and `sites` to
the sites that go with the statement; with `handed` it is about these, and production isn't asked. -/
def stages (what : String) (cmds : List String) (change : G3Written → G3Written := id)
    (sites : List G3Site → List G3Site := id) (handed : Bool := false) : MetaM Unit := do
  let u := sameUnit
  let f ← reading
  let ds ← V28Tests.unchanged
  withoutModifyingEnv do
    declare cmds
    let t ← types u
    let w := return change (← write u f)
    let (wr, cmp) ← writing u w
    let (p, how) ← prove u f ds.2
    let s ← statement u
    let p := match s with
      | .noText _ => "nothing to prove"
      | _ => p.text ++ how
    let c := alone u f w
    let a ← answer { c with obligation := fun G => do
      let r ← c.obligation G
      return { r with sites := sites r.sites } } u.G
    let production ← if handed then pure "" else pure s!"\n  production: {← answer (production u) u.G}"
    logInfo m!"{what}\n  types: {t.text}\n  statement: {s.text}\n  writer: {wr.text}\n  comparison: {
      (cmp.map (·.text)).getD "nothing to compare"}\n  proof: {p}\n  without the class's checks: {a}{production}"
where
  /-- Production's checker for this unit. -/
  production (u : Subject) : G3Checker := {
    obligation := fun _ => do
      G3Reading.ofStated (← (V24Checker.dispatch V24Checker.classes u (·.obligation u)).run')
    write := fun _ => V29Write.write u
    propose := fun _ => return u.unit ++ `occObl }

/-- `stages` on the unit with some edits. -/
def changed (what : String) (edits : List Edit) (more : List String := []) (place : Nat := 0) : MetaM Unit := do
  stages what (← edited more edits place)

/-! ### Nothing, or nothing that matters, is changed -/

/--
info: as it is
  types: passes
  statement: passes
  writer: passes
  comparison: passes
  proof: passes, by the unchanged unit's theorem
  without the class's checks: proved, sites 0 1r 2r
  production: proved, sites 0 1r 2r
---
info: other names for what is bound
  types: passes
  statement: passes
  writer: passes
  comparison: passes
  proof: passes, by the unchanged unit's theorem
  without the class's checks: proved, sites 0 1r 2r
  production: proved, sites 0 1r 2r
---
info: a predicate's type written out
  types: passes
  statement: passes
  writer: passes
  comparison: passes
  proof: passes, by the unchanged unit's theorem
  without the class's checks: proved, sites 0 1r 2r
  production: proved, sites 0 1r 2r
---
info: another name for a predicate's type
  types: passes
  statement: passes
  writer: passes
  comparison: passes
  proof: passes, by the unchanged unit's theorem
  without the class's checks: proved, sites 0 1r 2r
  production: proved, sites 0 1r 2r
---
info: _ in place of .cut
  types: passes
  statement: passes
  writer: passes
  comparison: refused: `same.G` has an alternative for no constructor: x✝
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: `same.G` has an alternative for no constructor: x✝
  production: withheld: `same.G` has an alternative for no constructor: x✝
-/
#guard_msgs in
#eval show MetaM Unit from do
  changed "as it is" []
  changed "other names for what is bound" [
    ⟨2, ".guard g c x => KicsLean.NonDet.guard g c (same.G k lvl s p x)",
      ".guard v w y => KicsLean.NonDet.guard v w (same.G k lvl s p y)"⟩,
    ⟨3, "fun s p x => same.G (fun s p t => same.L n s p t) (n + 1) s p x",
      "fun u q y => same.G (fun a b c => same.L n a b c) (n + 1) u q y"⟩]
  changed "a predicate's type written out" (predicate "(KicsLean.Supply → α → _root_.Bool.L)")
  changed "another name for a predicate's type" (predicate "Named α")
    ["def Named (α : Type) : Type := KicsLean.Supply → α → _root_.Bool.L"]
  changed "_ in place of .cut" [⟨2, ".cut => KicsLean", "_ => KicsLean"⟩]

/-! ### Types -/

/-- The level's calls of itself with its supply and its predicate exchanged. -/
def exchanged : List Edit := [
  ⟨2, "(s : KicsLean.Supply) (p : Cleap.Bridge.V20Filter.Pred α) :",
    "(p : Cleap.Bridge.V20Filter.Pred α) (s : KicsLean.Supply) :"⟩,
  ⟨2, "lvl (Cleap.Supply.site 1 s) p t", "lvl p (Cleap.Supply.site 1 s) t"⟩,
  ⟨2, "lvl (Cleap.Supply.site 2 s) p t", "lvl p (Cleap.Supply.site 2 s) t"⟩,
  ⟨2, "lvl s p", "lvl p s"⟩, ⟨3, ") 0 s p x", ") 0 p s x"⟩, ⟨3, "(n + 1) s p x", "(n + 1) p s x"⟩]

/-- A fuel function whose result is in a box, with coercions into it and out of it. The text of its arms stays: Lean
puts the coercions in, for the class's writer as well. `out` is how a box is opened. -/
def boxed (out : String) : List String := [
  "structure Box (α : Type) where
    list : _root_.List.L α",
  "instance {α : Type} : Coe (_root_.List.L α) (Box α) := ⟨Box.mk⟩",
  s!"instance \{α : Type} : Coe (Box α) (_root_.List.L α) := ⟨fun b => {out}⟩",
  "instance {α : Type} : Coe (Nat → KicsLean.Supply → Cleap.Bridge.V20Filter.Pred α → _root_.List.L α → Box α)
      (Nat → KicsLean.Supply → Cleap.Bridge.V20Filter.Pred α → _root_.List.L α → _root_.List.L α) :=
    ⟨fun f n s p x => (f n s p x).list⟩"]

def inBox : List Edit := [⟨3, "_root_.List.L α → _root_.List.L α\n", "_root_.List.L α → Box α\n"⟩]

/--
info: a predicate that takes the element first
  types: refused: `same.G` doesn't take a supply, a predicate and a list of one element type to such a list
  statement: doesn't elaborate: Application type mismatch: The argument
  writer: doesn't elaborate: Application type mismatch: The argument
  comparison: nothing to compare
  proof: nothing to prove
  without the class's checks: withheld: Application type mismatch: The argument
  production: withheld: `same` is in no supported class:
---
info: the supply after the predicate, in the level
  types: refused: `same.G` doesn't take a supply, a predicate and a list of one element type to such a list
  statement: doesn't elaborate: Application type mismatch: The argument
  writer: doesn't elaborate: Application type mismatch: The argument
  comparison: nothing to compare
  proof: nothing to prove
  without the class's checks: withheld: Application type mismatch: The argument
  production: withheld: `same` is in no supported class:
---
info: another class for the element type, in the fuel function
  types: refused: `same.L` has another type
  statement: doesn't elaborate: Application type mismatch: The argument
  writer: doesn't elaborate: failed to synthesize instance of type class
  comparison: nothing to compare
  proof: nothing to prove
  without the class's checks: withheld: Application type mismatch: The argument
  production: withheld: outside the class: `same.L` doesn't take a supply, a predicate and a list, in this order
---
info: a fuel function with its result in a box
  types: refused: `same.L` has another type
  statement: refused: it is about `fun n s p x => (same.L n s p x).list`
  writer: passes
  comparison: passes
  proof: passes, by a new proof
  without the class's checks: proved, sites 0 1r 2r
  production: withheld: outside the class: `same.L` doesn't take a supply, a predicate and a list, in this order
---
info: the same, and the box is opened twice
  types: refused: `same.L` has another type
  statement: refused: it is about `fun n s p x => (same.L n s p x).list`
  writer: passes
  comparison: passes
  proof: passes, by a new proof
  without the class's checks: proved, sites 0 1r 2r
  production: withheld: outside the class: `same.L` doesn't take a supply, a predicate and a list, in this order
-/
#guard_msgs in
#eval show MetaM Unit from do
  changed "a predicate that takes the element first" <| predicate "(α → KicsLean.Supply → _root_.Bool.L)" ++
    [⟨2, "p (Cleap.Supply.site 0 s) h", "p h (Cleap.Supply.site 0 s)"⟩]
  changed "the supply after the predicate, in the level" exchanged
  changed "another class for the element type, in the fuel function" [⟨3, "[KicsLean.NonDet α]", "[Other α]"⟩]
    ["class Other (α : Type) extends KicsLean.NonDet α"]
  changed "a fuel function with its result in a box" inBox (boxed "b.list")
  changed "the same, and the box is opened twice" inBox (boxed "let _r := b.list; b.list")

/-! ### Instances, targets and runs -/

/-- An instance taken apart and put together. Lean converts it to the one it came from. -/
def again : String := "@[instance_reducible] def again {α : Type} (i : KicsLean.NonDet α) : KicsLean.NonDet α :=
  ⟨i.choice, i.fail, i.hole, i.guard, i.cut⟩"

/--
info: another instance in a call
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written for `List.L.guard` is not the one in `same.G`.
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: the arm written for `List.L.guard` is not the one in `same.G`.
  production: withheld: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
---
info: another unit's level in the fuel function
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written for `Nat.succ` is not the one in `same.L`.
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
  production: withheld: outside the class: its fuel level may make another call than its one: `same.L (n + 1) s p
---
info: another unit's fuel function below
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written for `Nat.succ` is not the one in `same.L`.
  proof: refused: Type mismatch
  without the class's checks: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
  production: withheld: outside the class: its fuel level may make another call than its one: `same.L (n + 1) s p
---
info: another unit's matcher
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written from its term is not the one in `same.G`.
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: the arm written from its term is not the one in `same.G`.
  production: withheld: its arm can't be read: an operation that mentions something other than the head and its results: `lvl`.
---
info: the matcher by another name
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written from its term is not the one in `same.G`.
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: the arm written from its term is not the one in `same.G`.
  production: withheld: its arm can't be read: an operation that mentions something other than the head and its results: `lvl`.
---
info: a run beside nil
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written for `List.L.nil` is not the one in `same.G`.
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: the arm written for `List.L.nil` is not the one in `same.G`.
  production: withheld: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p List.L.nil` is `have _r := k s p List.L.nil;
---
info: the level twice
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written for `Nat.succ` is not the one in `same.L`.
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
  production: withheld: outside the class: its fuel level may make another call than its one: `same.L (n + 1) s p
---
info: a call at a site of its own, discarded
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written from its term is not the one in `same.G`.
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: its obligation is about the sites 0 1r 2r, and `same.G` is written with 3r 0 1r 2r
  production: withheld: the two readings differ.
---
info: another site
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written from its term is not the one in `same.G`.
  proof: refused: Type mismatch
  without the class's checks: withheld: its obligation is about the sites 0 1r 2r, and `same.G` is written with 0 3r 2r
  production: withheld: the two readings differ.
-/
#guard_msgs in
#eval show MetaM Unit from do
  changed "another instance in a call" [⟨2, "guard g c (same.G k lvl s p x)",
    "guard g c (@same.G α (again inferInstance) k lvl s p x)"⟩] [again]
  changed "another unit's level in the fuel function" [⟨3, "same.G (fun s p t", "List.filter.G (fun s p t"⟩]
  changed "another unit's fuel function below" [⟨3, "fun s p t => same.L n", "fun s p t => List.filter.L n"⟩]
  changed "another unit's matcher" [⟨2, "same.M1.L", "List.filter.M1.L"⟩]
  changed "the matcher by another name" [⟨2, "same.M1.L", "other"⟩]
    ["abbrev other {γ : Type} [KicsLean.NonDet γ] := @same.M1.L γ _"] 2
  -- runs that no value shows
  changed "a run beside nil" [⟨2, ".nil => .nil", ".nil => let _r := k s p .nil; .nil"⟩]
  changed "the level twice" [⟨3, "| n + 1 => fun s p x => same.G",
    "| n + 1 => fun s p x =>
      let _r := same.G (fun s p t => same.L n s p t) (n + 1) s p x
      same.G"⟩]
  changed "a call at a site of its own, discarded" [⟨2, "let d := p", "let _r := same.G k lvl (Cleap.Supply.site 3 s) p t
      let d := p"⟩]
  -- a value
  changed "another site" [⟨2, "site 1 s", "site 3 s"⟩]

/-! ### What the class hands over -/

/-- Changes the function `n` of what is written. -/
def onFunction (n : Name) (f : G3Function → G3Function) (w : G3Written) : G3Written :=
  { w with functions := w.functions.map fun g => if g.name == n then f g else g }

/--
info: the fuel function isn't written
  types: passes
  statement: passes
  writer: passes
  comparison: refused: `same.L` is part of the unit, and is not written
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: `same.L` is part of the unit, and is not written
---
info: an arm is written twice
  types: passes
  statement: passes
  writer: passes
  comparison: refused: `same.L` has an arm for `Nat.zero`, and 2 are written
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: `same.L` has an arm for `Nat.zero`, and 2 are written
---
info: a site is left out
  types: passes
  statement: passes
  writer: passes
  comparison: passes
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: its obligation is about the sites 0 1r, and `same.G` is written with 0 1r 2r
-/
#guard_msgs in
#eval show MetaM Unit from do
  let cmds := same bound0 1 2
  stages "the fuel function isn't written" cmds (handed := true) fun w =>
    { w with functions := w.functions.filter (·.name != `same.L) }
  stages "an arm is written twice" cmds (handed := true) <|
    onFunction `same.L fun g => { g with arms := g.arms ++ g.arms.take 1 }
  stages "a site is left out" cmds (handed := true) (sites := (·.take 2))

/-! ## V30.3: what is missing without the class's own checks

Two units of the kinds above have everything but the class's own checks, and shouldn't be accepted. -/

/-! ### The types

Without the check of the types, Lean's coercions stand between a unit and what is proved of it, and between a unit
and what is written for it. This is the text of the unit whose box is opened twice: the level below runs twice. -/

/--
info: Nat.succ: fun {α} [KicsLean.NonDet α] x m s p x_1 =>
  {
    list :=
      same.G
        (fun s p t =>
          let _r := (same.L m s p t).list;
          (same.L m s p t).list)
        (m + 1) s p x_1 }
-/
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  declare (← edited (boxed "let _r := b.list; b.list") inBox)
  let (_, arms) ← Cleap.Meta.PairGen.functionArms `same.L fun xs c ys arm =>
    return m!"{c}: {← mkLambdaFVars (xs ++ ys) arm}"
  logInfo arms.back!

/-- The matcher's fuel function likewise. -/
def boxedMatcher : List String := (boxed "b.list").take 3 ++ [
  "instance {α : Type} : Coe (Nat → (Unit → _root_.List.L α) → (Unit → _root_.List.L α) → _root_.Bool.L → Box α)
      (Nat → (Unit → _root_.List.L α) → (Unit → _root_.List.L α) → _root_.Bool.L → _root_.List.L α) :=
    ⟨fun f n c c₁ x => (f n c c₁ x).list⟩"]

-- the matcher isn't one of the functions whose type the class checks, and the step's arm shows the coercion
/--
info: the matcher's result in a box
  types: passes
  statement: refused: it is about `fun n c c₁ x => (same.M1.L n c c₁ x).list`
  writer: passes
  comparison: refused: the arm written from its term is not the one in `same.G`.
  proof: passes, by a new proof
  without the class's checks: withheld: the arm written from its term is not the one in `same.G`.
  production: withheld: the two readings differ.
-/
#guard_msgs in
#eval changed "the matcher's result in a box" [⟨1, "_root_.Bool.L → _root_.List.L γ", "_root_.Bool.L → Box γ"⟩]
  boxedMatcher

/-! ### The instances

What the class writes is elaborated where the validator runs. An instance that is found there before KicsLean's
goes into the written text, as it went into the unit's. The equations of the class were elaborated in their own
module, and the old check wants the same instance (`V30Runs.Alike.app`). -/

/-- An instance of `NonDet` for lists that Lean finds before KicsLean's. A choice runs its alternative twice. -/
def newer : String := "instance {α : Type} : KicsLean.NonDet (_root_.List.L α) where
  choice i ars alts := .choice i ars fun j => let _r := alts j; alts j
  fail := .fail
  hole := .hole
  guard := .guard
  cut := .cut"

/--
info: a newer instance for lists
  types: passes
  statement: passes
  writer: passes
  comparison: passes
  proof: passes, by the unchanged unit's theorem
  without the class's checks: proved, sites 0 1r 2r
  production: withheld: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
---
info: same
  same.G, on variable 6, List.L.nil: the same expression
  same.G, on variable 6, List.L.choice, runs same.G: another text, which the old check refuses; the old check refuses it
  same.G, on variable 6, List.L.fail: another text, which the old check accepts
  same.G, on variable 6, List.L.hole, runs its variable k: another text, which the old check refuses; the old check refuses it
  same.G, on variable 6, List.L.guard, runs same.G: another text, which the old check refuses; the old check refuses it
  same.G, on variable 6, List.L.cut: another text, which the old check accepts
  same.L, on variable 2, Nat.zero, runs same.G: another text, which the old check accepts
  same.L, on variable 2, Nat.succ, runs same.G: the same expression
-/
#guard_msgs in
#eval show MetaM Unit from do
  changed "a newer instance for lists" [] [newer]
  withoutModifyingEnv do
    declare (← edited [newer] [])
    logInfo (← table sameUnit)

-- The lifter's own unit after such an instance is like that too, and the class's check refuses it.
/--
info: in the class
---
info: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
-/
#guard_msgs in
#eval show MetaM Unit from do
  for more in [[], [newer]] do
    withoutModifyingEnv do
      declare <| more ++ V26Tests.lifted "match p a with
      | true => a :: same p as
      | false => same p as"
      let some u ← V24Decide.subject? `same | throwError "not lifted"
      match ← decideUnit u with
      | .ok _ => logInfo "in the class"
      | .error w => logInfo ((← (← addMessageContextFull w.message).toString).takeWhile (· != '\n')).toString

/-- What the class writes for the level and for the matcher of `List.filter`, with the names of `same`. The text is
made where this is called: before the newer instance is there, it has the class's own. -/
def early : MetaM (List G3Function) := do
  let name (n : Name) : Name :=
    if n == ``List.filter.G then `same.G else if n == ``List.filter.M1.G then `same.M1.G
    else if n == ``List.filter.M1.L then `same.M1.L else n
  let fs := (← (V28Write.matcherArms ``List.filter.M1.L ``List.filter.M1.G).run') ++
    [← (V29Write.levelArms ``List.filter.G).run']
  return fs.map fun f => { f with
    name := name f.name
    arms := f.arms.map fun (c, e) => (c, e.replace fun
      | .const n us => if name n == n then none else some (.const (name n) us)
      | _ => none) }

-- **A repair that suffices**: with these in place of what is written on the spot, the comparison finds the instance.
-- The unchanged unit passes.
/--
info: as it is, by the early text
  types: passes
  statement: passes
  writer: passes
  comparison: passes
  proof: passes, by the unchanged unit's theorem
  without the class's checks: proved, sites 0 1r 2r
---
info: a newer instance for lists, by the early text
  types: passes
  statement: passes
  writer: passes
  comparison: refused: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
  proof: passes, by the unchanged unit's theorem
  without the class's checks: withheld: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
-/
#guard_msgs in
#eval show MetaM Unit from do
  let fs ← early
  let fixed (w : G3Written) : G3Written :=
    { w with functions := w.functions.map fun f => (fs.find? (·.name == f.name)).getD f }
  stages "as it is, by the early text" (← edited [] []) fixed (handed := true)
  stages "a newer instance for lists, by the early text" (← edited [newer] []) fixed (handed := true)

/-! ### The model and the old check

`Row.oldCheck` asks both, and throws where they part. Here it is asked about the unit's own arms, where a unit isn't
what the class writes: how many of its eight arms the old check refuses. -/

/-- info: [1, 1, 1, 1, 0, 0, 0, 1, 0] -/
#guard_msgs in
#eval show MetaM _ from do
  [[⟨2, ".nil => .nil", ".nil => let _r := k s p .nil; .nil"⟩], [⟨2, "guard g c (same", "guard (.arg 0 g) c (same"⟩],
      [⟨2, "narrow i (k s p)", "narrow i (fun t => k s p t)"⟩], [⟨2, "choice i ars fun", "choice i [] fun"⟩],
      [⟨3, ") 0 s p x", ") (1 - 1) s p x"⟩],
      [⟨3, "fun _ _ _ => KicsLean.NonDet.cut", "fun _ _ _ => _root_.List.L.cut"⟩],
      [⟨3, "same.L n s p t", "same.L (n + 0) s p t"⟩], [⟨3, "same.G (fun s p t", "List.filter.G (fun s p t"⟩],
      ([] : List Edit)].mapM fun es => withoutModifyingEnv do
    declare (← edited [] es)
    return (← unitRows sameUnit fun r => return (← r.oldCheck r.old r.right).1).count false

-- A pair under a binder, which mentions what is bound there: Lean is asked with the variable in scope, and the
-- model's pair is the same one with the variable bound.
/--
info: true, some ([true]), true
---
info: true, some ([false]), false
-/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  let watch := #[mkConst ``Nat.succ]
  let [a, b, c] ← [← `(fun x : Nat => Nat.succ (id x)), ← `(fun x : Nat => Nat.succ x), ← `(fun x : Nat => Nat.succ 0)].mapM
    (V24Evidence.elabClosed · (← inferType (mkConst ``Nat.succ))) | throwError "three terms"
  let asks : V30Runs.Asks := ⟨(watch.map txt).contains, fun _ => false⟩
  for b in [b, c] do
    let left ← pairs watch limit #[] a b
    logInfo m!"{left.map (·.map (·.1)) == V30Runs.needs asks limit (txt a) (txt b)}, {left.map (·.map (·.2))}, {
      ← V21Exact.sameRuns watch limit a b}"

/-! ## The axioms of the model's theorems -/

/-- info: 'Cleap.Bridge.V30Runs.accepts_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V30Runs.accepts_iff

/-- info: 'Cleap.Bridge.V30Runs.accepts_of_alike' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V30Runs.accepts_of_alike

/-- info: 'Cleap.Bridge.V30Runs.Alike.rename' does not depend on any axioms -/
#guard_msgs in
#print axioms V30Runs.Alike.rename

/-- info: 'Cleap.Bridge.V30Runs.alike_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V30Runs.alike_sound

end Cleap.Bridge.V30Tests
