import Cleap.Bridge.M217Reply
import Cleap.Tests.M211Tests

/-!
# Cleap.Tests.M217Tests: the second reading at a lower price (step M217)

doc/TASK-LEAN-AFTER-1635.md M217; doc/reports/REPORT-M217.md. The queries are step M211's.
-/

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Var)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M217Quick
open Cleap.Tests.M211Tests

namespace Cleap.Tests.M217Tests

/-! ## The same query -/

example : each twice.negQuery.body = M211Each.each twice.negQuery.body := rfl
example {Γ : Ctx} {a : Ty} (e : Tm Γ a) : quick e = M202Front.front e := quick_eq e

/-- A name without anything to move is left where it is, also one that the query needs. -/
example : quick (Γ := []) (.let_ .free (.let_ (.succ (.var .here)) (.var .here)) : Tm [] .nat) = .let_ .free (.let_ (.succ (.var .here)) (.var .here)) := rfl

/-! ## Whether it can help

What the compiled test says of a query is what the proved one says: in `sometimes` the alternative with a `match` can't be read, and the other one can. `lazyBeside` has a guard that may not be moved, and can be read all the same. -/

/-- Both tests of a query. -/
def both (q : Name) : MetaM (Option (List Bool) × Option (List Bool)) := do
  let body ← mkAppM ``NegQuery.body #[mkConst q]
  return (← M217Reply.written? body, ← NegFind.read? (List Bool) (← mkAppM ``M217Reply.hopes #[body]))

#guard_msgs in
run_meta do
  for q in [``twice.negQuery, ``hidden.negQuery, ``team.negQuery, ``one.negQuery, ``lazy.negQuery, ``lazyBeside.negQuery, ``apart.negQuery] do
    let (a, b) ← both q
    unless a == b && (a.any (·.all id)) do throwError "{q}: {a}, {b}"

/--
info: [false, true]
[false]
-/
#guard_msgs in
run_meta do
  let said (q : Name) := do
    let (some a, some b) ← both q | throwError "{q} isn't read"
    unless a == b do throwError "{q}: {a}, {b}"
    return a
  logInfo m!"{← said ``sometimes.negQuery}\n{← said ``only.negQuery}"

/-! **A sum that has a `match` in a name that it doesn't use can be read**, and not where it uses it. -/

/-- `let m := match b with …; y + y`, or `m + y` where `used`. `y` is the input. -/
def beside (used : Bool) : Tm [.nat] .nat :=
  .let_ (.caseNat (.var .here) .nzero (.var .here)) (.recNat (if used then .var .here else .var (.there .here)) (.var (.there .here)) (.succ (.var .here)))

example : could [some ()] (beside false) = true ∧ could [some ()] (beside true) = false := by decide +kernel

/-! ## The replies are the command's

`#m217_find` and `#logic_neg_find` on the same requests. A reply that differs is an error. -/

/-- All sides have one text, and it is shown. -/
elab "same " x:(ident)? e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Command.liftTermElabM do
    let a ← NegShow.ask e NegFind.findCmd
    let input ← x.mapM fun x => return (x.getId.toString, ← NegFind.Change.named a x.getId)
    let was ← M217Reply.say .slow a input
    for how in [M217Reply.How.quick, .tested] do
      let now ← M217Reply.say how a input
      unless now = was do throwError "{repr how}:\n{now}\nand not\n{was}"
    logInfo was

/--
info: no result at this input, since these can't hold together:
  guard 1: z ≤ 1
  guard 2: 3 ≤ z
size: exactly 2 more is enough (3)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
same size twice.replyAny (Request.any (twice.input 1)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: n ≤ 2
  the requested value: 8 ≤ 2·n
alternative 2 of 2, since these can't hold together:
  guard 2: n ≤ 2
  the requested value: 8 ≤ n + 1
seats, for the result 8: exactly 2 more is enough (4), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
same seats team.reply (Request.value (team.input 2) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩
/--
info: undecided by the fast search:
alternative 1 of 2 is open, since it isn't a plain list of guards with a sum as its result
alternative 2 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 5 ≤ b
  guard 2: b ≤ 2
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
need: the fast search hasn't decided about 5 itself; whether more helps is undecided, since alternative 1 of 2 is open from 6 on (it isn't a plain list of guards with a sum as its result); 3 less is enough (2), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open from 4 down to 3 (it isn't a plain list of guards with a sum as its result)
-/
#guard_msgs in
same need sometimes.replyAny (Request.any (sometimes.input 5)) ⟨0, defaultSchedule, 2⟩
/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
need: how it has to change isn't read for this query
-/
#guard_msgs in
same need only.replyAny (Request.any (only.input 5)) ⟨0, defaultSchedule, 2⟩
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 5 ≤ x
  guard 2: x ≤ 3
need: exactly 2 less is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#m217_find (changing := need) lazyBeside.replyAny (Request.any (lazyBeside.input 5)) ⟨0, defaultSchedule, 2⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M217Quick.each_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms each_reading
/-- info: 'Cleap.Bridge.M217Quick.read_could' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms read_could

end Cleap.Tests.M217Tests
