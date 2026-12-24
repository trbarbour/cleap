import Cleap.Bridge.V24Checker
import Cleap.Bridge.V23Fixtures

/-!
# Cleap.Bridge.V26Tests: the checked result of refusal G3's exception, and the attacks on it (step V26)

doc/TASK-V26.md K1 to K4, T1 to T3. Test module. T1's other half, that no other level gains the exception, is
in `Cleap.Bridge.V24Exception`, whose pins stand as they were.

The attacks need units that share a name. Each is declared in an environment of its own, which is dropped
afterwards. The hand-written ones are as the lifter writes `List.filter`, but for what the attack changes.
-/

namespace Cleap.Bridge.V26Tests

open Lean Meta Elab Command
open Lean.Elab.Term (TermElabM)
open Cleap.Bridge.V23Term
open Cleap.Bridge.V24Decide (Subject Found decideUnit oblType)
open Cleap.Meta.PairGen (G3Checker G3Exception G3Reading G3Site CheckedUnit checkedUnit g3Exception evidenceFault?)

def exceptionText : G3Exception → String
  | .none => "no checker"
  | .withheld why => s!"withheld: {why}"
  | .proved c => s!"proved, sites {G3Site.line c.sites}"

/-! ## K1, K2, T1: what a rule gets -/

/-- Each part of a checked unit, against the unit's data. -/
def parts (u : Name) : MetaM String := do
  let .proved c ← checkedUnit (u ++ `G) | throwError "no exception"
  let is (n : Name) (e : Expr) : MetaM Bool := do
    let some (.defnInfo ci) := (← getEnv).find? (u ++ n) | return false
    return ci.value == e
  unless c.level == u ++ `G && (← is `occTerm c.term) && (← is `occOps c.table) &&
      c.statement == (← getConstInfo c.thm).type do throwError "a part is not the unit's"
  return s!"{u}: sites {G3Site.line c.sites}, by {c.thm}"

-- the four units of step V24
/--
info: List.filter: sites 0 1r 2r, by List.filter.occObl
---
info: Cleap.Bridge.V23Lams.reject: sites 0 1r 2r, by Cleap.Bridge.V23Lams.reject.occObl
---
info: Cleap.Bridge.V23Lams.inside: sites 0 1r, by Cleap.Bridge.V23Lams.inside.occObl
---
info: Cleap.Bridge.V23Lams.redex: sites 0 1r 2r, by Cleap.Bridge.V23Lams.redex.occObl
-/
#guard_msgs in
#eval show MetaM Unit from do
  for u in [`List.filter] ++ [`reject, `inside, `redex].map (`Cleap.Bridge.V23Lams ++ ·) do logInfo (← parts u)

-- a checked unit can't be made, or changed, outside the validator's file
/-- error: invalid {...} notation, constructor for `CheckedUnit` is marked as private -/
#guard_msgs in
example (c : CheckedUnit) : CheckedUnit := { c with thm := `other }

/--
error: Invalid `⟨...⟩` notation: Constructor for `Cleap.Meta.PairGen.CheckedUnit` is marked as private
-/
#guard_msgs in
example (c : CheckedUnit) : CheckedUnit := ⟨c.level, c.term, c.table, c.sites, c.statement, `other⟩

/-! ## K4: one class answers -/

/--
info: internal: `List.filter` is in 2 classes (a recursion on a list with a predicate; the same again), and one has to answer for it
---
info: `List.map` is in no supported class:
a recursion on a list with a predicate: `List.map.G` doesn't take a supply, a predicate and a list of one element type to such a list
---
info: `List.filter` is in no supported class:
-/
#guard_msgs in
#eval show TermElabM Unit from do
  let some u ← V24Decide.subject? ``List.filter | throwError "not lifted"
  let some m ← V24Decide.subject? ``List.map | throwError "not lifted"
  let two := V24Checker.classes ++ [{ V24Checker.filterClass with name := "the same again" }]
  for (cs, u) in [(two, u), (V24Checker.classes, m), ([], u)] do
    try discard <| V24Checker.dispatch cs u (·.obligation u); logInfo "accepted" catch e => logInfo e.toMessageData

/-! ## T2: a valid theorem, and another unit of the same name -/

/-- Elaborates commands written as text. -/
def declare (cmds : List String) : MetaM Unit := do
  for c in cmds do
    let stx ← ofExcept (Parser.runParserCategory (← getEnv) `command c)
    liftCommandElabM (elabCommand stx)
  if (← getThe Core.State).messages.hasErrors then throwError "the test's commands fail"

/-- A unit `same`: `bound` is what its step binds first, `a` and `b` are the sites of its two calls, and
`no` is what its matcher does with the first arm. -/
def same (bound : String) (a b : Nat) (no : String := "c ()") : List String := [
  s!"def same.M1.G \{γ : Type} [KicsLean.NonDet γ] (k : _root_.Bool.L → _root_.List.L γ) (lvl : Nat)
      (c c₁ : Unit → _root_.List.L γ) : _root_.Bool.L → _root_.List.L γ
    | .false => {no}
    | .true => c₁ ()
    | .choice i ars alts => KicsLean.NonDet.choice i ars fun j => same.M1.G k lvl c c₁ (alts j)
    | .fail => KicsLean.NonDet.fail
    | .hole i => _root_.Bool.L.narrow i k
    | .guard g cn x => KicsLean.NonDet.guard g cn (same.M1.G k lvl c c₁ x)
    | .cut => KicsLean.NonDet.cut",
  "def same.M1.L {γ : Type} [KicsLean.NonDet γ] :
      Nat → (Unit → _root_.List.L γ) → (Unit → _root_.List.L γ) → _root_.Bool.L → _root_.List.L γ
    | 0 => fun c c₁ x => same.M1.G (fun _ => KicsLean.NonDet.cut) 0 c c₁ x
    | m + 1 => fun c c₁ x => same.M1.G (fun x => same.M1.L m c c₁ x) (m + 1) c c₁ x",
  s!"def same.G \{α : Type} [KicsLean.NonDet α]
      (k : KicsLean.Supply → Cleap.Bridge.V20Filter.Pred α → _root_.List.L α → _root_.List.L α) (lvl : Nat)
      (s : KicsLean.Supply) (p : Cleap.Bridge.V20Filter.Pred α) : _root_.List.L α → _root_.List.L α
    | .nil => .nil
    | .cons h t =>
      {bound}
      same.M1.L lvl (fun _ => same.G k lvl (Cleap.Supply.site {a} s) p t)
        (fun _ => .cons h (same.G k lvl (Cleap.Supply.site {b} s) p t)) d
    | .choice i ars alts => KicsLean.NonDet.choice i ars fun m => same.G k lvl s p (alts m)
    | .fail => KicsLean.NonDet.fail
    | .hole i => _root_.List.L.narrow i (k s p)
    | .guard g c x => KicsLean.NonDet.guard g c (same.G k lvl s p x)
    | .cut => KicsLean.NonDet.cut",
  "def same.L {α : Type} [KicsLean.NonDet α] :
      Nat → KicsLean.Supply → Cleap.Bridge.V20Filter.Pred α → _root_.List.L α → _root_.List.L α
    | 0 => fun s p x => same.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s p x
    | n + 1 => fun s p x => same.G (fun s p t => same.L n s p t) (n + 1) s p x"]

/-- The hand-written unit, as a lift of `List.filter`'s source. -/
def sameUnit : Subject := ⟨`same, ``List.filter, `same.M1.L⟩

/-- Production's checker, for a unit that the lifter didn't make. -/
def checker (u : Subject) : MetaM (Option G3Checker) := return some {
  obligation := fun _ => do
    G3Reading.ofStated (← (V24Checker.dispatch V24Checker.classes u (·.obligation u)).run')
  write := fun _ => V29Write.write u
  propose := fun _ => return u.unit ++ `occObl }

/-- The unit's data and theorems, as `#logic_occurrences` makes them. -/
def proveUnit (u : Subject) : MetaM Unit := do
  match ← decideUnit u with
  | .error w => throwError w.message
  | .ok f => (V23Class.prove u f).run'

def evidenceNames (u : Name) : List Name := [`occTerm, `occOps, `occUnit, `occObl].map (u ++ ·)

/-- The declarations of a unit's evidence. -/
def evidenceOf (u : Name) : MetaM (List Declaration) := do
  (evidenceNames u).mapM fun n => do
    match ← getConstInfo n with
    | .thmInfo v => return .thmDecl v
    | .defnInfo v => return .defnDecl v
    | _ => throwError "`{n}` is no evidence"

/-- Declares evidence made in another environment, and says whether the kernel takes it. The kernel answers at
once here, and not in the background. -/
def carry (u : Name) (ds : List Declaration) : MetaM String := do
  try
    withOptions (Elab.async.set · false) <| ds.forM fun d => (addDecl d : CoreM Unit)
    Cleap.Meta.recordGeneratedProofs #[u ++ `occUnit, u ++ `occObl]
    return "takes"
  catch _ => return "rejects"

def bound0 : String := "let d := p (Cleap.Supply.site 0 s) h"

/-- The unit with nothing changed, and its evidence. -/
def original : MetaM (List Declaration) := withoutModifyingEnv do
  declare (same bound0 1 2)
  proveUnit sameUnit
  logInfo m!"the original: {exceptionText (← g3Exception (checker sameUnit) `same.G)}"
  evidenceOf `same

-- One site changed; the two exchanged; a binder that shadows one of the same name, whose call is then a second
-- one; a matcher that runs its first arm twice. The last two change no value, so the kernel takes the theorem
-- about them too: the decision, taken anew on the unit, refuses it.
/--
info: the original: proved, sites 0 1r 2r
---
info: one site changed: withheld: the two readings differ.
From the source: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2)))
From the arm: bind (ask 0) (select (read 0) (call 3) (op1 0 (call 2)))
The kernel rejects the original's theorem here, and the answer with it is the same.
---
info: two sites exchanged: withheld: the two readings differ.
From the source: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2)))
From the arm: bind (ask 0) (select (read 0) (call 2) (op1 0 (call 1)))
The kernel rejects the original's theorem here, and the answer with it is the same.
---
info: a binder shadowed: withheld: the two readings differ.
From the source: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2)))
From the arm: bind (ask 3) (bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2))))
The kernel takes the original's theorem here, and the answer with it is the same.
---
info: another matcher: withheld: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
  k n c c₁ Bool.L.false` is `have _r := c ();
c ()`, not `c ()` as written
The kernel takes the original's theorem here, and the answer with it is the same.
-/
#guard_msgs in
#eval show MetaM Unit from do
  let ds ← original
  for (what, cmds) in [
      ("one site changed", same bound0 3 2),
      ("two sites exchanged", same bound0 2 1),
      ("a binder shadowed", same s!"let d := p (Cleap.Supply.site 3 s) h
      {bound0}" 1 2),
      ("another matcher", same bound0 1 2 "let _r := c (); c ()")] do
    withoutModifyingEnv do
      declare cmds
      let alone := exceptionText (← g3Exception (checker sameUnit) `same.G)
      let carried ← carry `same ds
      unless exceptionText (← g3Exception (checker sameUnit) `same.G) == alone do throwError "another answer"
      logInfo m!"{what}: {alone}\nThe kernel {carried} the original's theorem here, and the answer with it is the same."

/-- A lifted unit `same` with this step. -/
def lifted (step : String) : List String := [s!"@[logic] def same \{α : Type} (p : α → Bool) : List α → List α
    | [] => []
    | a :: as => {step}"]

-- The lifter's own units of one name, with production's checker. The obligation is built anew for the second,
-- and the first's theorem doesn't prove it. The third binds one name twice, and reads the inner one.
/--
info: with its own: proved, sites 0 1r 2r
---
info: with the first's theorem, which the kernel rejects: withheld: `same.occTerm` is not its term
---
info: with its own: proved, sites 0 1r 2r
---
info: with the first's theorem, which the kernel rejects: withheld: `same.occTerm` is not its term
---
info: with its own: proved, sites 0r 1 2r
-/
#guard_msgs in
#eval show MetaM Unit from do
  let steps := [
    "match p a with
      | true => a :: same p as
      | false => same p as",
    "match p a with
      | true => same p as
      | false => a :: same p as",
    "let r := same p as
      let r := a :: r
      match p a with
      | true => r
      | false => same p as"]
  let mut first : Option (List Declaration) := none
  for step in steps do
    let ds ← withoutModifyingEnv do
      declare (lifted step)
      if let some ds := first then
        let carried ← withoutModifyingEnv do
          let carried ← carry `same ds
          return s!"which the kernel {carried}: {exceptionText (← checkedUnit `same.G)}"
        logInfo m!"with the first's theorem, {carried}"
      let some u ← V24Decide.subject? `same | throwError "not lifted"
      proveUnit u
      logInfo m!"with its own: {exceptionText (← checkedUnit `same.G)}"
      evidenceOf `same
    if first.isNone then first := some ds

-- Lean checks a theorem in the background, so one that the kernel rejects is in scope, with its type. In the
-- kernel's own environment it is an axiom, and that is where the validator looks.
/--
info: in scope: true; withheld: `Cleap.Bridge.V26Tests.rejected` rests on [Cleap.Bridge.V26Tests.rejected]
---
error: (kernel) declaration type mismatch, 'Cleap.Bridge.V26Tests.rejected' has type
  True
but it is expected to have type
  ∀ {α : Type} [inst : KicsLean.NonDet α],
    V23Rec.Obl List.filter.L List.filter.G List.filter.M1.L List.filter.occOps List.filter.occTerm
-/
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  let n := `Cleap.Bridge.V26Tests.rejected
  let ty := (← getConstInfo `List.filter.occObl).type
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := mkConst ``True.intro })
  Cleap.Meta.recordGeneratedProofs #[n]
  let c := (← Cleap.Meta.PairGen.G3Policy.checker .withException).map ({ · with propose := fun _ => return n })
  logInfo m!"in scope: {(← getEnv).contains n}; {exceptionText (← g3Exception (return c) `List.filter.G)}"

/-! ## T3: an obligation that drops a site -/

/-- One call's result is discarded: it is made all the same, and no value shows it. -/
@[logic] def discard {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => let _r := discard p as; match p a with
    | true => a :: discard p as
    | false => discard p as

/-- The unit `discard`. -/
def dropper : Name := `Cleap.Bridge.V26Tests.discard

/-- `discard`'s step from the predicate on: what follows its discarded call. -/
def rest {Γ : Cx} {Δ : Cx} : Tm Γ Δ .list :=
  .bind (.ask 1) (.select (.read .here) (.call 2) (.op1 0 (.call 3)))

/-- What a mutant of the trusted function says of `discard`, with a proof of it that the kernel takes:
`e` is the term under the unit's name, and `mutate` changes the honest reading, given one on `e`. -/
def mutant (e : Tm [] [] .list) (mutate : (honest onE : G3Reading) → G3Reading) : MetaM Unit :=
  withoutModifyingEnv do
    let some u ← V24Decide.subject? dropper | throwError "not lifted"
    let .ok f ← decideUnit u | throwError "outside the class"
    let f' : Found := { f with term := e }
    (V23Class.prove u f').run'
    let read (f : Found) : MetaM G3Reading := do
      G3Reading.ofStated (← V24Decide.stated f (← (oblType u).run'))
    let r := mutate (← read f) (← read f')
    let thm := dropper ++ `occObl
    if let some why ← evidenceFault? thm r.statement then throwError "the mutant isn't proved: {why}"
    let c : G3Checker := {
      obligation := fun _ => return r, write := fun _ => V29Write.write u, propose := fun _ => return thm }
    -- without the two arms, where it prints them
    let first := (exceptionText (← g3Exception (return some c) u.G)).takeWhile (· != '\n')
    logInfo m!"the mutant: {first}\n\
      the real one: {exceptionText (← checkedUnit u.G)}"

-- the honest reading
/--
info: Cleap.Bridge.V26Tests.discard: sites 0r 1 2r 3r, by Cleap.Bridge.V26Tests.discard.occObl
-/
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  let some u ← V24Decide.subject? dropper | throwError "not lifted"
  proveUnit u
  logInfo (← parts dropper)

-- The call is dropped from the term, and so from everything made of it: the statement is true, and proved. The
-- validator's own reading of the sites finds it.
/--
info: the mutant: withheld: its obligation is about the sites 1 2r 3r, and `Cleap.Bridge.V26Tests.discard.G` is written with 0r 1 2r 3r
the real one: withheld: `Cleap.Bridge.V26Tests.discard.occTerm` is not its term
-/
#guard_msgs in
#eval mutant rest fun _ onE => onE

-- Dropped from the statement alone: the data beside it is honest.
/--
info: the mutant: withheld: its obligation says nothing about its term
the real one: withheld: `Cleap.Bridge.V26Tests.discard.occTerm` is not its term
-/
#guard_msgs in
#eval mutant rest fun honest _ => honest

-- The sites are honest, and the statement is about the shorter term. The validator finds it by the arm (step
-- V27.3, T1).
/--
info: the mutant: withheld: the arm written from its term is not the one in `Cleap.Bridge.V26Tests.discard.G`.
the real one: withheld: `Cleap.Bridge.V26Tests.discard.occTerm` is not its term
-/
#guard_msgs in
#eval mutant rest fun honest onE => { onE with sites := honest.sites }

-- The call is said to be delayed and never run. Every site is there, no value differs, and the statement is
-- true. The arm written for that term delays the call too, and the level's doesn't (step V27.3, T1).
/--
info: the mutant: withheld: the arm written from its term is not the one in `Cleap.Bridge.V26Tests.discard.G`.
the real one: withheld: `Cleap.Bridge.V26Tests.discard.occTerm` is not its term
-/
#guard_msgs in
#eval mutant (.delay (.call 0) rest) fun _ onE => onE

end Cleap.Bridge.V26Tests
