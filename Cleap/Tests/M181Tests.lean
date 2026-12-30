import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M181First

/-!
# Cleap.Tests.M181Tests: a quick look for a solution before the search of `#logic_neg_find` (step M181)

doc/TASK-LEAN-AFTER-1379.md M181; doc/reports/REPORT-M181.md.
-/

open Lean Meta Elab
open Cleap.Std (N)
open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M181First

namespace Cleap.Tests.M181Tests

/-! ## The look -/

/-- `2a ≥ 5` and `3b ≥ 2a`: from 0 it raises `a` to 3 and then `b` to 2. The innermost unknown is first. -/
theorem looks : quick 2 [⟨1, [0, -2], 5⟩, ⟨2, [-3, 2], 0⟩] = some [2, 3] := by decide +kernel

/-- **Adverse:** nothing where there is a solution in fractions only, where there is none, and for `6a + 10b = 16`, where it goes past `a = b = 1`. -/
theorem none_seen : quick 1 [⟨1, [2], -1⟩, ⟨2, [-2], 1⟩] = none ∧ quick 1 [⟨1, [1], 0⟩, ⟨2, [-1], 1⟩] = none ∧ quick 2 [⟨1, [10, 6], -16⟩, ⟨1, [-10, -6], 16⟩] = none := by
  decide +kernel

/-! ## In the command -/

/-- Boxes of `size` things: at least `lo` boxes, and at most `hi` things. -/
@[logic] def boxes : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a + b) &> atom!(4 * a + 6 * b ≤ hi) &> Cleap.Std.add a b
#guard_msgs (drop info) in #logic_graph boxes public lo hi
#guard_msgs (drop info) in #logic_neg_table boxes rules [guardAtom, letFree, guardsClash]
def run : RunReport boxes.ctx boxes.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 3, with a = 2 and b = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#m181_find boxes.replyAny (Request.any (boxes.input 3 14)) run
/-! With more room the look sees `b = 3`. Above it went past the solution, and the search had it. -/

/--
info: has a result: 3, with a = 0 and b = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#m181_find boxes.replyAny (Request.any (boxes.input 3 18)) run
/--
info: has a result: 3, with a = 0 and b = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find boxes.replyAny (Request.any (boxes.input 3 18)) run
/--
info: no result at this input, since these can't hold together:
  guard 1: 3 ≤ a + b
  guard 2: 4·a + 6·b ≤ 11
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#m181_find boxes.replyAny (Request.any (boxes.input 3 11)) run
/-! A requested value: the look sees none here, or one, and it is the requested value's. -/
/--
info: has a result: 3, with a = 2 and b = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#m181_find boxes.reply (Request.value (boxes.input 3 14) (.ofNat 3)) run
/--
info: this value is excluded, since these can't hold together:
  guard 2: 4·a + 6·b ≤ 14
  the requested value: 4 ≤ a + b
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#m181_find boxes.reply (Request.value (boxes.input 3 14) (.ofNat 4)) run

/-! ## What happens to an attempt

`outcome q trouble` asks with the numbers that `q` gives, and with trouble at the start of the first check. It says which checks ran and what the reply was. -/

inductive Trouble where | none | beats | depth | interrupt | other
  deriving DecidableEq

def asked (e : Term) : TermElabM NegShow.Asked := NegShow.ask e NegFind.findCmd

/-- A look that sees nothing and uses up far more than the fast way has under the limit `tight`. -/
def costly : Quick := fun n gs => if (List.range 20000).foldl (fun s k => s + (List.range (1000 + k % 2)).length) (n + gs.length) = 0 then some [] else none

def tight : Nat := 40000000

def outcome (e : Term) (q : Quick) (t : Trouble) (limit : Option Nat := none) : TermElabM String := do
  let a ← asked e
  let checks ← IO.mkRef 0
  let token ← IO.CancelToken.new
  let watch (s : M144Stops.Stage) : MetaM Unit := do
    unless s = .check do return
    checks.modify (· + 1)
    if (← checks.get) = 1 then match t with
      | .none => pure ()
      | .beats => IO.addHeartbeats 40000000
      | .depth => throwMaxRecDepthAt .missing
      | .interrupt => token.set
      | .other => throwError "a fault"
  let x : MetaM String := withTheReader Core.Context (fun c => { c with maxHeartbeats := limit.getD c.maxHeartbeats }) <| withCurrHeartbeats do return (← respond a q (watch := watch)).text
  let said ← (show MetaM String from fun c s c' s' => do
    try x c s { c' with cancelTk? := some token } s' catch err => if err.isInterrupt then return "interrupted" else return s!"thrown: {← err.toMessageData.toString}")
  return s!"{← checks.get} checks: {(said.splitOn "\n").head!}"

elab "#outcomes " e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do Command.liftTermElabM do
  let ways : List (String × Quick) := [("the look", quick), ("nothing", fun _ _ => none), ("wrong numbers", fun n _ => some (List.replicate n 9)), ("too few numbers", fun _ _ => some [])]
  let mut lines := []
  for (name, q) in ways do lines := lines ++ [s!"{name}: {← outcome e q .none}"]
  for (name, t) in [("heartbeats", Trouble.beats), ("depth", .depth), ("interruption", .interrupt), ("another error", .other)] do lines := lines ++ [s!"the look, and {name}: {← outcome e quick t}"]
  lines := lines ++ [s!"a costly look, that sees nothing: {← outcome e costly .none tight}"]
  logInfo ("\n".intercalate lines)

/--
info: the look: 1 checks: has a result: 3, with a = 0 and b = 3
nothing: 1 checks: has a result: 3, with a = 0 and b = 3
wrong numbers: 2 checks: has a result: 3, with a = 0 and b = 3
too few numbers: 2 checks: has a result: 3, with a = 0 and b = 3
the look, and heartbeats: 2 checks: has a result: 3, with a = 0 and b = 3
the look, and depth: 2 checks: has a result: 3, with a = 0 and b = 3
the look, and interruption: 1 checks: interrupted
the look, and another error: 1 checks: thrown: a fault
a costly look, that sees nothing: 1 checks: has a result: 3, with a = 0 and b = 3
-/
#guard_msgs in
#outcomes boxes.replyAny (Request.any (boxes.input 3 18)) run
/--
info: the look: 1 checks: no result at this input, since these can't hold together:
nothing: 1 checks: no result at this input, since these can't hold together:
wrong numbers: 2 checks: no result at this input, since these can't hold together:
too few numbers: 2 checks: no result at this input, since these can't hold together:
the look, and heartbeats: 1 checks: no result at this input, since these can't hold together:
the look, and depth: 1 checks: asked the query's table, as `#logic_neg_show` does, since the fast way met Lean's recursion depth limit:
the look, and interruption: 1 checks: interrupted
the look, and another error: 1 checks: thrown: a fault
a costly look, that sees nothing: 1 checks: no result at this input, since these can't hold together:
-/
#guard_msgs in
#outcomes boxes.replyAny (Request.any (boxes.input 3 11)) run

/-! ## A query with a choice -/

@[logic] def either : N :=
  let need : N := free; let a : N := free
  atom!(a ≤ 3) &> ((atom!(need ≤ a) &> a) <|> (let t : N := Cleap.Std.add a a; atom!(need ≤ t) &> t))
#guard_msgs (drop info) in #logic_graph either public need
#guard_msgs (drop info) in #logic_neg_table either rules [guardAtom, letFree, guardsClash, alternatives]
def runE : RunReport either.ctx either.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: the look: 1 checks: has a result: 3, by alternative 1 of 2, with a = 3
nothing: 1 checks: has a result: 3, by alternative 1 of 2, with a = 3
wrong numbers: 2 checks: has a result: 3, by alternative 1 of 2, with a = 3
too few numbers: 2 checks: has a result: 3, by alternative 1 of 2, with a = 3
the look, and heartbeats: 2 checks: has a result: 3, by alternative 1 of 2, with a = 3
the look, and depth: 2 checks: has a result: 3, by alternative 1 of 2, with a = 3
the look, and interruption: 1 checks: interrupted
the look, and another error: 1 checks: thrown: a fault
a costly look, that sees nothing: 1 checks: has a result: 3, by alternative 1 of 2, with a = 3
-/
#guard_msgs in
#outcomes either.replyAny (Request.any (either.input 3)) runE
/--
info: the look: 1 checks: has a result: 6, by alternative 2 of 2, with a = 3
nothing: 1 checks: has a result: 6, by alternative 2 of 2, with a = 3
wrong numbers: 3 checks: has a result: 6, by alternative 2 of 2, with a = 3
too few numbers: 3 checks: has a result: 6, by alternative 2 of 2, with a = 3
the look, and heartbeats: 2 checks: has a result: 6, by alternative 2 of 2, with a = 3
the look, and depth: 2 checks: has a result: 6, by alternative 2 of 2, with a = 3
the look, and interruption: 1 checks: interrupted
the look, and another error: 1 checks: thrown: a fault
a costly look, that sees nothing: 1 checks: has a result: 6, by alternative 2 of 2, with a = 3
-/
#guard_msgs in
#outcomes either.replyAny (Request.any (either.input 5)) runE
/--
info: the look: 1 checks: no result at this input, since no alternative has one:
nothing: 1 checks: no result at this input, since no alternative has one:
wrong numbers: 3 checks: no result at this input, since no alternative has one:
too few numbers: 3 checks: no result at this input, since no alternative has one:
the look, and heartbeats: 1 checks: no result at this input, since no alternative has one:
the look, and depth: 1 checks: asked the query's table, as `#logic_neg_show` does, since the fast way met Lean's recursion depth limit:
the look, and interruption: 1 checks: interrupted
the look, and another error: 1 checks: thrown: a fault
a costly look, that sees nothing: 1 checks: no result at this input, since no alternative has one:
-/
#guard_msgs in
#outcomes either.replyAny (Request.any (either.input 7)) runE

/-! One value of it (step M179A): the question is the command's own, and so are the replies. -/

/--
info: the look: 1 checks: has a result: 6, by alternative 2 of 2, with a = 3
nothing: 1 checks: has a result: 6, by alternative 2 of 2, with a = 3
wrong numbers: 3 checks: has a result: 6, by alternative 2 of 2, with a = 3
too few numbers: 3 checks: has a result: 6, by alternative 2 of 2, with a = 3
the look, and heartbeats: 2 checks: has a result: 6, by alternative 2 of 2, with a = 3
the look, and depth: 2 checks: has a result: 6, by alternative 2 of 2, with a = 3
the look, and interruption: 1 checks: interrupted
the look, and another error: 1 checks: thrown: a fault
a costly look, that sees nothing: 1 checks: has a result: 6, by alternative 2 of 2, with a = 3
-/
#guard_msgs in
#outcomes either.reply (Request.value (either.input 5) (.ofNat 6)) runE
/--
info: the look: 1 checks: this value is excluded, since no alternative has it:
nothing: 1 checks: this value is excluded, since no alternative has it:
wrong numbers: 3 checks: this value is excluded, since no alternative has it:
too few numbers: 3 checks: this value is excluded, since no alternative has it:
the look, and heartbeats: 1 checks: this value is excluded, since no alternative has it:
the look, and depth: 1 checks: asked the query's table, as `#logic_neg_show` does, since the fast way met Lean's recursion depth limit:
the look, and interruption: 1 checks: interrupted
the look, and another error: 1 checks: thrown: a fault
a costly look, that sees nothing: 1 checks: this value is excluded, since no alternative has it:
-/
#guard_msgs in
#outcomes either.reply (Request.value (either.input 5) (.ofNat 3)) runE

/-! ## An answer that the search doesn't have, and only the table does

One of step M173's drawn requests. The search finds nothing more to try. The look sees a solution, and the table's own is another one. -/

@[logic] def missed : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  atom!(9 + p ≤ 6 * a) &> atom!(13 ≤ 3 * a + 6 * d) &> atom!(6 * b ≤ 5 * a + 4 * c + 2 * e + 2) &> atom!(6 ≤ 2 * b + c) &> atom!(6 * b + 13 ≤ 6 * d) &> atom!(3 * c + 4 * d + 15 ≤ 7 * a + 3 * f) &>
  atom!(13 ≤ 4 * a + 3 * c + 2 * e + 7 * f) &> atom!(7 * f ≤ 2 * b + 6 * d + 6 * e + 14) &> Cleap.Std.add a f
#guard_msgs (drop info) in #logic_graph missed public p
#guard_msgs (drop info) in #logic_neg_table missed rules [guardAtom, letFree, guardsClash]
def runM : RunReport missed.ctx missed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 6, with a = 6, b = 3, c = 0, d = 6, e = 0 and f = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#m181_find missed.replyAny (Request.any (missed.input 0)) runM
/--
info: asked the query's table, as `#logic_neg_show` does, since the first search found nothing more to try, and there was no second search, since no division was left out:
has a result: 6, with a = 6, b = 2, c = 2, d = 5, e = 0 and f = 0 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find missed.replyAny (Request.any (missed.input 0)) runM

/-! ## An importing client

The numbers that the look finds give the result of the original query, by the command's own statement. -/

theorem client : ∃ v, Total v ∧ Derives (Inp.env (boxes.input 3 18)) boxes.negQuery.body v :=
  (NegFind.shows_sound (input := boxes.input 3 18) (e := boxes.negQuery.body) (us := (quick 2 [⟨1, [-1, -1], 3⟩, ⟨2, [6, 4], -18⟩]).get!.reverse) (r := 3) (NegFind.Reading.any (.tested _)) (by decide +kernel)).yes

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M181First.point_sol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M181First.point_sol
/-- info: 'Cleap.Bridge.M181First.point_seen' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M181First.point_seen
/-- info: 'Cleap.Bridge.M181First.point_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M181First.point_none
/-- info: 'Cleap.Tests.M181Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms client

end Cleap.Tests.M181Tests
