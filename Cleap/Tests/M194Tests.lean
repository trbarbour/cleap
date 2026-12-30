import Cleap.Bridge.M194Stops
import Cleap.Tests.M144Tests
import Cleap.Tests.M178Tests

/-!
# Cleap.Tests.M194Tests: which limit stopped which search, in the user's words (step M194)

doc/TASK-LEAN-AFTER-1440.md M194; doc/reports/REPORT-M194.md. One example for each distinction, with the whole message. `scripts/m194` compares the limits with counters that the search doesn't have.
-/

open Lean Meta Elab
open Cleap.Std (N)
open Cleap.Bridge.NegTable
open Cleap.Bridge
open Cleap.Bridge.M194Stops
open Cleap.Bridge.M135Miss (Barrier)
open Cleap.Bridge.M144Stops (Watch)

namespace Cleap.Tests.M194Tests

open Cleap.Tests.M178Tests
open Cleap.Tests.M144Tests (fresh)

/-- The words of the private copy. **Where the fast way answers, they have to be the command's.** -/
def said (e : Term) (lim : M92Joint.Limits := NegFind.commandLimits) (watch : Watch := fun _ => pure ()) : TermElabM Unit := do
  let a ← NegShow.ask e NegFind.findCmd
  let t ← fresh (respond a lim (watch := watch))
  let now ← fresh (NegFind.respond a lim (watch := watch))
  if t.ended.isNone && t.text lim != now.text then throwError "another reply"
  logInfo (t.text lim)

/-! ## One example for each distinction -/

/-! **Both searches stopped**, and they have limits of their own. -/

@[logic] def purse : N :=
  let d : N := free; let c : N := free; let b : N := free; let a : N := free
  atom!(1981 * a + 182 * b + 315 * c + 354 * d = 6933) &> a
#guard_msgs (drop info) in #logic_graph purse
#guard_msgs (drop info) in #logic_neg_table purse rules [guardAtom, letFree, guardsClash, alternatives]
def runPurse : RunReport purse.ctx purse.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts):
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at d = 0, c = 0, b = 0 and a = 0 (1 case left open)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_elab do said (← `(purse.replyAny (Request.any purse.input) runPurse))

/-! Today the message names no limit here, and doesn't say that there were two searches. -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the fast search reached one of its own limits:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at d = 0, c = 0, b = 0 and a = 0 (1 case left open)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_find purse.replyAny (Request.any purse.input) runPurse

/-! **The first search used up its steps**, so there was no second one. -/

@[logic] def parts : N :=
  let e : N := free; let d : N := free; let c : N := free; let b : N := free; let a : N := free
  atom!(307 * a + 918 * b + 1684 * c + 690 * d + 865 * e = 3489) &> a
#guard_msgs (drop info) in #logic_graph parts
#guard_msgs (drop info) in #logic_neg_table parts rules [guardAtom, letFree, guardsClash, alternatives]
def runParts : RunReport parts.ctx parts.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since the first search reached its limits (2000 steps; 1000 divisions; 60 facts), and no second search is made after the limit for steps:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at e = 0, d = 0, c = 0, b = 0 and a = 0 (1 case left open)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_elab do said (← `(parts.replyAny (Request.any parts.input) runParts))

/-! **The numbers of a table were too long**, so there was no second search either. -/

@[logic] def long : N :=
  let b : N := free; let a : N := free
  atom!(92388683422471803095646642860776518051656776327618745961940634227681700623366334 ≤ 295405324503550832289503157262015751133387914177972659624576439557141058056208186 * a + 312249214276303606087175230383961529639677142180145133173370506673109531863948990 * b) &> atom!(222591388856853963648447675400449380706109586785836457499379424153929147132484106 * b + 252818745621054603409271753409158159443303054090416859728903617451625011361751585 ≤ 904847563614267394348650380590504631608413107527639262287651895667473872676813517 * a) &> atom!(251236882595193991414822935400739202516421211098207016080555328176303584155506092 ≤ 120786540892573921691993319383409412585914700139233764210617097382349904700775369 * a + 873244290698859549340642165662201473359658352474213411686494538152967188356645139 * b) &> a
#guard_msgs (drop info) in #logic_graph long
#guard_msgs (drop info) in #logic_neg_table long rules [guardAtom, letFree, guardsClash, freeN]
def runLong : RunReport long.ctx long.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since the first search reached its limits (numbers of 1024 bits in a table, where about 1069 were needed), and no second search is made after the limit for the numbers in a table:
has a result: 1, with b = 1 and a = 1 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_elab do said (← `(long.replyAny (Request.any long.input) runLong))

/-! **No division was left out.** Here the search may make no round at all. With the command's limits this didn't happen in 13,419 searches. -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the first search reached its limits (0 rounds), and there was no second search, since no division was left out:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at d = 0, c = 0, b = 0 and a = 0 (1 case left open)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_elab do said (← `(purse.replyAny (Request.any purse.input) runPurse)) { NegFind.commandLimits with rounds := 0 }

/-! **One alternative of a choice**, beside one that has no result. -/

/--
info: undecided by the fast search:
alternative 1 of 2 is open, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
alternative 2 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 6 ≤ a
  guard 2: a ≤ 5
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: guard 1 pushes up three or more private unknowns, and fails at unknown 1 = 0, unknown 2 = 0, unknown 3 = 0 and unknown 4 = 0 (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
run_elab do said (← `(stuck.replyAny (Request.any (stuck.input 6)) runT))

/-! **The table stopped too.** 400,000 heartbeats are used up when it starts its round. -/

/--
info: undecided: the query's table was asked, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts),
and it stopped at Lean's heartbeat limit (200000), while its search round was read.
cuts of the round: not read
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
-/
#guard_msgs in
run_elab do said (← `(purse.replyAny (Request.any purse.input) runPurse)) (watch := fun s => if s = .round then IO.addHeartbeats 400000000 else pure ())

/-! **Lean's heartbeats stopped the fast way**, not a limit of the search. These are the command's words. -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the fast way used up its share of Lean's heartbeat limit:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at d = 0, c = 0, b = 0 and a = 0 (1 case left open)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_elab do said (← `(purse.replyAny (Request.any purse.input) runPurse)) (watch := fun s => if s = .request then IO.addHeartbeats 100000000 else pure ())

/-! ## Answers keep their words -/

/-! The second search answers, and nothing is said about it. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: 9·a + x ≤ 27·b + 3
  guard 3: 1 ≤ x
  guard 4: 27·b + x ≤ 9·a
alternative 2 of 2, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do said (← `(stops.replyAny (Request.any (stops.input 6)) runS))
/--
info: has a result: 6, by alternative 2 of 2, with a = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do said (← `(both.replyAny (Request.any (both.input 6)) runB))

/-! ## Words for ends that no search had -/

def lim : M92Joint.Limits := NegFind.commandLimits

/-- **A limit that both halves of a search reached is named once**, with the longer number, and in a fixed order. Divisions that were left out are the limit for facts. -/
example : limitsText lim [.divisor ⟨.skipped, ⟨.row 0, 2⟩⟩, .sum ⟨.final, 131⟩, .facts, .sum ⟨.final, 140⟩, .divisor ⟨.exhausted, ⟨.row 0, 2⟩⟩, .steps] =
    "2000 steps; 1000 divisions; 60 facts; sums of 128 bits, where about 140 were needed" := by decide +kernel

/--
info: the first search found nothing more to try, and there was no second search, since no division was left out
the first search reached its limits (1000 divisions), and the second one found nothing more to try
the first search put together something that it refuses itself, which is an error in the search, and there was no second search, since no division was left out
the first search reached its limits (1000 derived lines; 8 rounds; a last sum of 1024 bits, where about 1100 were needed; sums of 128 bits in its own check, where about 130 were needed), and there was no second search, since no division was left out
-/
#guard_msgs in
#eval IO.println ("\n".intercalate [
  Stops.text lim ⟨⟨.closed, []⟩, .skipped .complete⟩,
  Stops.text lim ⟨⟨.limit, [.divisor ⟨.exhausted, ⟨.row 0, 2⟩⟩]⟩, .stopped ⟨.closed, []⟩⟩,
  Stops.text lim ⟨⟨.fault, [.error none]⟩, .skipped .complete⟩,
  Stops.text lim ⟨⟨.limit, [.archive, .rounds, .final 1100, .replay 130]⟩, .skipped .complete⟩])

/-- The reason for no second search, in the command's order: the steps come first. -/
example : whyNot [.divisor ⟨.exhausted, ⟨.row 0, 2⟩⟩, .table (.start 1100), .steps] = some .steps ∧ whyNot [.divisor ⟨.exhausted, ⟨.row 0, 2⟩⟩, .facts] = none ∧ whyNot [.facts] = some .complete := by decide

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M194Stops.look_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms look_same
/-- info: 'Cleap.Bridge.M194Stops.whyNot_missed' depends on axioms: [propext] -/
#guard_msgs in #print axioms whyNot_missed
/-- info: 'Cleap.Bridge.M194Stops.mem_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_reached

end Cleap.Tests.M194Tests
