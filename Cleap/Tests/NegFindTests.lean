import Cleap.Bridge.LU1Client
import Cleap.Bridge.M2Client
import Cleap.Bridge.M9Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.NegFind
import Cleap.Tests.M115Tests

/-!
# Cleap.Tests.NegFindTests: `#logic_neg_find`, its answers, and each way in which it asks the table instead (step LU4)

doc/trace/LU4.md. The weeks of step LU1 are measured by `scripts/lu4`.
-/

open Cleap.Std (N)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.LU1Client Cleap.Bridge.M2Client Cleap.Bridge.M13Client
open Cleap.Bridge.NegFind

namespace Cleap.Tests.NegFindTests

/-! ## Answers: a result, none, a value that is one, and one that isn't -/

/--
info: has a result: 1, with aMon = 1, aTue = 1, aWed = 0, aThu = 1, aFri = 2, bMon = 1, bTue = 1, bWed = 2, bThu = 1 and bFri = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find ask ⟨2, 5, 5, 2, 2, 0, 1, 2, 1, 2, 2, 1, 0⟩

/-! **Three guards, all about Thursday.** -/

/--
info: no result at this input, since these can't hold together:
  guard 10: aThu ≤ 0
  guard 11: bThu ≤ 1
  guard 12: 2 ≤ aThu + bThu
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find ask ⟨2, 5, 5, 2, 2, 0, 0, 2, 1, 2, 2, 1, 0⟩

/--
info: has a result: 2, with y = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find between.reply (Request.value (between.input 1 3) (.ofNat 2)) full

/--
info: this value is excluded, since these can't hold together:
  guard 2: y ≤ 3
  the requested value: 4 ≤ y
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find between.reply at13v4 full

/--
info: this value is excluded, since these can't hold together:
  guard 1: 1 ≤ y
  the requested value: y ≤ 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find between.reply at13v0 full

/-! **An input may be as large as you like**, since a number is never counted. `#logic_neg_show` meets Lean's recursion depth limit somewhere below 10,000. -/

/--
info: has a result: 1, with y = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find between.replyAny (Request.any (between.input 1 (10 ^ 30))) full

/-! **Also beside an input that isn't written as a number**, or as a successor of one (step M138 found that this failed: all inputs were counted as soon as one had to be). -/

/--
info: has a result: 4, with a = 2 and b = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find Cleap.Tests.M115Tests.spare.replyAny (Request.any (.cons (.ofNat (10 ^ 30)) (.cons (.succ (.succ .nzero)) .nil))) Cleap.Tests.M115Tests.run
/--
info: has a result: 2000000000000000000000000000002, with a = 1000000000000000000000000000001 and b = 1000000000000000000000000000001
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find Cleap.Tests.M115Tests.spare.replyAny (Request.any (.cons (.succ .nzero) (.cons (.succ (.ofNat (10 ^ 30))) .nil))) Cleap.Tests.M115Tests.run
/--
info: has a result: 1, with y = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find between.replyAny (Request.any (.cons (.succ (.ofNat (10 ^ 30))) (.cons (.succ .nzero) .nil))) full
/--
info: this value is excluded, since these can't hold together:
  guard 1: 1000000000000000000000000000000 ≤ y
  guard 2: y ≤ 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find between.reply (Request.value (.cons (.succ .nzero) (.cons (.ofNat (10 ^ 30)) .nil)) (.succ (.succ .nzero))) full

/-! The table is asked in the same way: beside an input that isn't defined, and in a pair. -/

/--
info: asked the query's table, as `#logic_neg_show` does, since an input isn't defined:
unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find Cleap.Tests.M115Tests.spare.replyAny (Request.any (.cons (.ofNat (10 ^ 30)) (.cons (.succ .bot) .nil))) Cleap.Tests.M115Tests.run
open Cleap.Bridge.R1Client in
/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
certified: no result at this input, by the rule guardProjAtom (tree guardProjAtom; every total output excluded)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_find G4Tutorial.qa.replyAny (Request.any (.pair (.ofNat 0) (.ofNat (10 ^ 30)))) round1

/-! ## The table isn't used: here it has no rule for guards that clash, and `#logic_neg_show` says so -/

/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: no result: each way to share out what a guard lacks is refuted (tree of 7 nodes, 6 cases refuted); the rule guardsClash, which certifies this, is not in the table
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show M9Client.partBare.replyAny (Request.any (M9Client.partBare.input 5 1 1)) M9Client.runB

/--
info: no result at this input, since these can't hold together:
  guard 1: 5 ≤ a + b
  guard 2: a ≤ 1
  guard 3: b ≤ 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find M9Client.partBare.replyAny (Request.any (M9Client.partBare.input 5 1 1)) M9Client.runB

/-! ## A query without names: its unknowns are numbered, and no term is left out -/

noncomputable def plain := between.negQuery
noncomputable def plainAnswer : AnyAnswer between.negChecker plain between.negTable at31 _ full := between.replyAny at31 full

/--
info: no result at this input, since these can't hold together:
  guard 1: 3 ≤ unknown 1
  guard 2: unknown 1 ≤ 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find plainAnswer

/-! ## Each reason to ask the table -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the request asks for every rule that applies:
has a result: 2, with y = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_find between.reply (Request.value (between.input 1 3) (.ofNat 2) (listAll := true)) full

#guard_msgs (drop info) in #logic_neg_confirm (pinned.reply (Request.value pinned.input (.ofNat 1)) runP) as findNot1

/-! **Evidence of the user's own is kept.** -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the request supplies its own answer:
excluded: output excluded by a direct refutation, proved independently; rule applicability unknown (the checker's knowledge of the table is not supplied)
searches of the table not exact at this input: valueClash (checker: libXVChecker)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_find pinned.reply (Request.value pinned.input (.ofNat 1) rfl (some ⟨pinned.findNot1.excluded⟩)) runP

/-! The rows of a requested value are read only where the result is a difference (step M9). -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the equation of the requested value isn't one that the fast search reads:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find M9Client.partBare.reply (Request.value (M9Client.partBare.input 5 1 1) (.ofNat 9)) M9Client.runB

/-! An input that isn't defined. -/

/--
info: asked the query's table, as `#logic_neg_show` does, since an input isn't defined:
unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_find between.replyAny (Request.any (Cleap.Source.Env.cons .bot (.cons (.ofNat 3) .nil))) full

/-- Choices. -/
@[logic] def either : N :=
  let hi : N := free; let y : N := free; atom!(y ≤ hi) &> (y <|> hi)
#guard_msgs (drop info) in #logic_graph either public hi
#guard_msgs (drop info) in #logic_neg_table either rules [guardAtom, letFree]
def runE : RunReport either.ctx either.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
has a result: 0, with y = 0 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_find either.replyAny (Request.any (either.input 2)) runE

/-- error: #logic_neg_find: `3` is not an answer (`Cleap.Bridge.NegTable.Answer` or `Cleap.Bridge.NegTable.AnyAnswer`): Nat -/
#guard_msgs in #logic_neg_find 3

/-! ## A request that is hard for the search, from step M39: `2c·a = 2c·b + c` with a large `c`

Step M30's finder tried divisors up to a derived coefficient, 105 seconds of them. Here the number of divisors is limited. -/

@[logic] def big : N :=
  let a : N := free; let b : N := free; atom!(200000 * a = 200000 * b + 100000) &> a
#guard_msgs (drop info) in #logic_graph big
#guard_msgs (drop info) in #logic_neg_table big rules [guardAtom, letFree, guardsClash, parity]
def runBig : RunReport big.ctx big.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: no result at this input, since these can't hold together:
  guard 1: 200000·a ≤ 200000·b + 100000
  guard 1: 200000·b + 100000 ≤ 200000·a
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find big.replyAny (Request.any big.input) runBig

/-! ## The reply as data: every cause, and what the fast way may cost -/

section Data

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)

/-- The reply to `e`, in short, with these limits of the search and this part of the heartbeat limit. -/
def short (e : Term) (lim : M92Joint.Limits := limits) (part : Nat := 4) : TermElabM String := do
  let a ← NegShow.ask e findCmd
  let deep (c : Core.Context) : Core.Context := { c with maxRecDepth := max c.maxRecDepth NegTableGen.showDepth }
  match ← withOptions NegShow.options (withTheReader Core.Context deep (reply a lim part)) with
  | .direct (.yes _ us m) => return s!"yes: {m} at {us}"
  | .direct (.no _ _ m D) => return s!"no, value {m}, rows {M88Plan.named D}"
  | .table w _ r => return s!"the table, for {repr w}: {match r with | .value _ => "a value's reply" | .any _ => "any result's reply"}"

/-- Rows that need more than one step: `8 ≤ 3a + 4b`, `3a + 2b ≤ 7` and `3b + 2 ≤ 5a` have no solution, but a rational one. -/
@[logic] def tight : N :=
  let a : N := free; let b : N := free
  atom!(8 ≤ 3 * a + 4 * b) &> atom!(3 * a + 2 * b ≤ 7) &> atom!(3 * b + 2 ≤ 5 * a) &> a
#guard_msgs (drop info) in #logic_graph tight
#guard_msgs (drop info) in #logic_neg_table tight rules [guardAtom, letFree, guardsClash]
def runT : RunReport tight.ctx tight.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- info: no, value none, rows [0, 1, 2, 0, 1] -/
#guard_msgs in
run_elab do logInfo (← short (← `(tight.replyAny (Request.any tight.input) runT)))

/-! Each limit of the search by itself. The table is then asked, and says what it can. -/

/--
info: rounds: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit): any result's reply
---
info: pivots: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit): any result's reply
---
info: divisors: no, value none, rows [0, 1, 2, 0, 1]
---
info: facts: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit): any result's reply
---
info: table: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit): any result's reply
-/
#guard_msgs in
run_elab do
  let e ← `(tight.replyAny (Request.any tight.input) runT)
  for (what, lim) in [("rounds", { limits with rounds := 0 }), ("pivots", { limits with pivots := 0 }), ("divisors", { limits with divisors := 0 }), ("facts", { limits with facts := 0 }),
      ("table", { limits with caps := { limits.caps with table := 0 } })] do
    logInfo m!"{what}: {← short e lim}"

/-! Lean's own limit. **A fast way that uses up its share leaves the table its own**: here the share is a millionth, and the table answers. -/

/-- info: the table, for Cleap.Bridge.NegFind.Why.spent (Cleap.Bridge.NegFind.Resource.heartbeats): any result's reply -/
#guard_msgs in
run_elab do logInfo (← short (← `(between.replyAny at13 full)) limits 1000000)

run_elab do
  let seen : MetaM (Nat × Nat) := return (maxHeartbeats.get (← getOptions), (← readThe Core.Context).maxHeartbeats)
  let all ← seen
  unless (← withShare 4 seen) = (all.1 / 4, all.2 / 4) do throwError "another share"
  unless (← withOptions (maxHeartbeats.set · 0) (withTheReader Core.Context ({ · with maxHeartbeats := 0 }) (withShare 4 seen))) = (0, 0) do throwError "no limit has no share"

/-! **What is shown is what was checked.** Any other number, order, row or value is refused, although each of these requests has the answer "yes" or "no". -/

def verdict (e : Term) (d : Direct) : TermElabM String := do
  let t ← Target.of (← NegShow.ask e findCmd)
  return match ← confirms? (← d.claim t (← t.known)) with
    | none => "accepted"
    | some w => s!"{repr w}"

/--
info: as found: accepted; another row: Cleap.Bridge.NegFind.Why.refused; the rows turned round: Cleap.Bridge.NegFind.Why.refused; a value: Cleap.Bridge.NegFind.Why.refused; a name left out: Cleap.Bridge.NegFind.Why.refused; no lines: Cleap.Bridge.NegFind.Why.refused
-/
#guard_msgs in
run_elab do
  let e ← `(tight.replyAny (Request.any tight.input) runT)
  let a ← NegShow.ask e findCmd
  let .ok (.no names gs m D) ← direct a | throwError "no answer"
  let changed := gs.map fun g => { g with k := g.k + 1 }
  logInfo m!"as found: {← verdict e (.no names gs m D)}; another row: {← verdict e (.no names changed m D)}; the rows turned round: {← verdict e (.no names gs.reverse m D)}; \
    a value: {← verdict e (.no names gs (some 1) D)}; a name left out: {← verdict e (.no names.tail gs m D)}; no lines: {← verdict e (.no names gs m { D with lines := [] })}"

@[logic] def unequal : N :=
  let a : N := free; let b : N := free; atom!(a + 3 ≤ b) &> atom!(b ≤ 5) &> Cleap.Std.add a b
#guard_msgs (drop info) in #logic_graph unequal
#guard_msgs (drop info) in #logic_neg_table unequal rules [guardAtom, letFree, guardsClash]
def runQ : RunReport unequal.ctx unequal.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: right: accepted; another result: Cleap.Bridge.NegFind.Why.refused; turned round: Cleap.Bridge.NegFind.Why.refused; one left out: Cleap.Bridge.NegFind.Why.refused
---
info: the requested value: accepted; a result, but not the requested one: Cleap.Bridge.NegFind.Why.refused
-/
#guard_msgs in
run_elab do
  let e ← `(unequal.replyAny (Request.any unequal.input) runQ)
  let v ← `(unequal.reply (Request.value unequal.input (.ofNat 5)) runQ)
  let say (us : List Nat) (m : Nat) : Direct := .yes ["b", "a"] us m
  logInfo m!"right: {← verdict e (say [1, 4] 5)}; another result: {← verdict e (say [1, 4] 6)}; turned round: {← verdict e (say [4, 1] 5)}; one left out: {← verdict e (say [1] 5)}"
  logInfo m!"the requested value: {← verdict v (say [1, 4] 5)}; a result, but not the requested one: {← verdict v (say [0, 3] 3)}"

/-! **Evidence against one value isn't evidence against every value.** -/

/-- info: against 4: accepted; against 5: Cleap.Bridge.NegFind.Why.refused; against any: Cleap.Bridge.NegFind.Why.refused -/
#guard_msgs in
run_elab do
  let four ← `(between.reply at13v4 full)
  let .ok (.no names gs m D) ← direct (← NegShow.ask four findCmd) | throwError "no answer"
  logInfo m!"against 4: {← verdict four (.no names gs m D)}; against 5: {← verdict four (.no names gs (some 5) D)}; \
    against any: {← verdict (← `(between.replyAny at13 full)) (.no names gs none D)}"

/-! **An interruption stops the command**, and so does an error without a name in `Why`. Lean's limits are causes. -/

/--
info: an interruption is thrown on: true; an error: thrown on; the depth: a cause, Cleap.Bridge.NegFind.Why.spent (Cleap.Bridge.NegFind.Resource.depth)
-/
#guard_msgs in
run_elab do
  let outcome (x : MetaM (Except Why Unit)) : MetaM String := do
    try
      match ← limited x with
      | .ok _ => return "done"
      | .error w => return s!"a cause, {repr w}"
    catch _ => return "thrown on"
  let interrupted : Bool ← (show MetaM Bool from fun c s => fun c' s' => do
    try let _ ← limited (α := Unit) (do throwInterruptException) c s c' s'; return false
    catch x => return x.isInterrupt)
  logInfo m!"an interruption is thrown on: {interrupted}; an error: {← outcome (throwError "a fault")}; the depth: {← outcome (throwMaxRecDepthAt .missing)}"

end Data

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.NegFind.shows_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shows_sound
/-- info: 'Cleap.Bridge.NegFind.Shown.yes' does not depend on any axioms -/
#guard_msgs in
#print axioms Shown.yes
/-- info: 'Cleap.Bridge.NegFind.excludes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms excludes_sound
/-- info: 'Cleap.Bridge.NegFind.outside_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms outside_none

end Cleap.Tests.NegFindTests
