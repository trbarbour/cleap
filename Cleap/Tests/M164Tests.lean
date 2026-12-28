import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M164Value
import Cleap.Tests.M154Tests

/-!
# Cleap.Tests.M164Tests: requested values, read with step M154's reader (step M164)

doc/reports/REPORT-M164.md; doc/trace/M164.md. `early`, `hidden`, `same` and `choice` are step M154's, and `three` is step M143's.
-/

open Cleap.Std (N)
open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable

namespace Cleap.Tests.M164Tests

open Lean Meta Elab
open Cleap.Bridge.NegFind (Direct Target)
open Cleap.Tests.M154Tests (replied runE runH runS runC)

/-- The variant's reply. -/
def asked (e : Term) : TermElabM String := do return (← replied e fun a => M164Value.respond a).text

/-- Whether the kernel accepts `d` as an answer to `e`. -/
def verdict (e : Term) (d : Direct) : TermElabM String := do
  let t ← Target.of (← NegShow.ask e NegFind.findCmd)
  return match ← NegFind.confirms? (← M164Value.claim t (← t.known) d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => s!"{repr w}"

/-! ## A named total in a guard: `3 ≤ a`, `a + b ≤ hi`, and the result is `3·a + 2·b` -/

/--
info: has a result: 13, with a = 3 and b = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: this value is excluded, since these can't hold together:
  guard 1: 3 ≤ a
  the requested value: 3·a + 2·b ≤ 10
  the requested value: 10 ≤ 3·a + 2·b
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 9, with a = 3 and b = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 11, with a = 3 and b = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← asked (← `(M154Tests.early.reply (Request.value (M154Tests.early.input 5) (.ofNat 13)) runE)))
  -- 10 isn't a result, and its neighbours 9 and 11 are.
  for v in [10, 9, 11] do logInfo (← asked (← `(M154Tests.early.reply (Request.value (M154Tests.early.input 5) (.ofNat $(quote v))) runE)))

/-! ## An unknown that is bound after a guard, a name for two sums, and two unknowns with one name -/

/--
info: has a result: 11, with a = 2 and b = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: this value is excluded, since these can't hold together:
  guard 1: 3 ≤ 2·a
  guard 2: 5·a + b ≤ 11
  the requested value: 12 ≤ 4·a + 2·b + 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 9, with b = 2 and b#2 = 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← asked (← `(M154Tests.hidden.reply (Request.value (M154Tests.hidden.input 3 11) (.ofNat 11)) runH)))
  logInfo (← asked (← `(M154Tests.hidden.reply (Request.value (M154Tests.hidden.input 3 11) (.ofNat 12)) runH)))
  logInfo (← asked (← `(M154Tests.same.reply (Request.value (M154Tests.same.input 3) (.ofNat 9)) runS)))

/-! ## What stays with the table: a choice, and an input that isn't defined -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
---
info: asked the query's table, as `#logic_neg_show` does, since an input isn't defined:
unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
run_elab do
  logInfo (← asked (← `(M154Tests.choice.reply (Request.value (M154Tests.choice.input 2) (.ofNat 1)) runC)))
  logInfo (← asked (← `(M154Tests.early.reply (Request.value (.bot : Cleap.Source.Val .nat) (.ofNat 9)) runE)))

/-! ## What the command reads today has the same reply, and so has any result -/

/-- info: 6 replies, the same as the command's -/
#guard_msgs in
run_elab do
  let es := #[← `(Cleap.Tests.M143Tests.three.reply (Request.value (Cleap.Tests.M143Tests.three.input 2) (.ofNat 6)) Cleap.Tests.M143Tests.run3),
    ← `(Cleap.Tests.M143Tests.three.reply (Request.value (Cleap.Tests.M143Tests.three.input 2) (.ofNat 5)) Cleap.Tests.M143Tests.run3),
    ← `(Cleap.Bridge.M5Client.sum2.reply (Request.value (Cleap.Bridge.M5Client.sum2.input 2) (.ofNat 3)) Cleap.Tests.M143Tests.run2),
    ← `(Cleap.Bridge.M7Client.twice.replyAny (Request.any (Cleap.Bridge.M7Client.twice.input 2 5)) ⟨0, Cleap.Bridge.defaultSchedule, 2⟩),
    ← `(M154Tests.early.replyAny (Request.any (M154Tests.early.input 5)) runE), ← `(M154Tests.choice.replyAny (Request.any (M154Tests.choice.input 2)) runC)]
  for e in es do
    let old := (← replied e fun a => NegFind.respond a).text
    let new ← asked e
    unless new == old do logError m!"{e}: {new}\nnot: {old}"
  logInfo m!"{es.size} replies, the same as the command's"

/-! ## What the kernel refuses -/

/--
info: its own request: accepted
its own request: accepted
another value: refused
another value: refused
another input: refused
another input: refused
another result: refused
the two numbers exchanged: refused
one unknown too few: refused
no value named: refused
another value named: refused
without the value's last row: refused
any result: refused
-/
#guard_msgs in
run_elab do
  let ask (hi v : Nat) : TermElabM Term := `(M154Tests.early.reply (Request.value (M154Tests.early.input $(quote hi)) (.ofNat $(quote v))) runE)
  let get (e : Term) : TermElabM Direct := do
    let .ok d ← (M164Value.answer (fun _ => pure ()) (← NegShow.ask e NegFind.findCmd) NegFind.limits).run | throwError "no answer"
    return d
  let yes ← get (← ask 5 13)
  let no ← get (← ask 5 10)
  let .yes ns us r := yes | throwError "expected a result"
  let .no _ gs m D := no | throwError "expected no result"
  let mut out := #[]
  for (what, e, d) in [("its own request", ← ask 5 13, yes), ("its own request", ← ask 5 10, no), ("another value", ← ask 5 11, yes), ("another value", ← ask 5 9, no), ("another input", ← ask 4 13, yes),
      ("another input", ← ask 6 10, no), ("another result", ← ask 5 13, .yes ns us (r + 1)), ("the two numbers exchanged", ← ask 5 13, .yes ns us.reverse r), ("one unknown too few", ← ask 5 13, .yes ns us.tail r),
      ("no value named", ← ask 5 10, .no ns gs none D), ("another value named", ← ask 5 10, .no ns gs (m.map (· + 1)) D), ("without the value's last row", ← ask 5 10, .no ns gs.dropLast m D),
      ("any result", ← `(M154Tests.early.replyAny (Request.any (M154Tests.early.input 5)) runE), yes)] do
    out := out.push s!"{what}: {← verdict e d}"
  logInfo ("\n".intercalate out.toList)

/-! ## The theorem used from outside: the results of `early` at 4 -/

theorem early_values (v : Nat) : Derives (Inp.env (M154Tests.early.input 4)) M154Tests.early.negQuery.body (.ofNat v) ↔ v = 9 ∨ v = 11 ∨ v = 12 := by
  have hr : M50Numbers.Reads (Inp.env (M154Tests.early.input 4)) (.cons (some 4) .nil) := M50Numbers.Reads.nil.number 4
  have ht : EnvTotal (Inp.env (M154Tests.early.input 4)) := ⟨Total.ofNat 4, trivial⟩
  obtain ⟨k, l, hk, hl, rows⟩ : ∃ k l : Int, k = -v ∧ l = v ∧ M164Value.valueRows (.cons (some 4) .nil) M154Tests.early.negQuery.body (some v) =
      some (2, [⟨1, [0, -1], 3⟩, ⟨2, [1, 1], -4⟩, ⟨0, [2, 3], k⟩, ⟨0, [-2, -3], l⟩]) := ⟨0 - v, -(0 - v), by omega, by omega, rfl⟩
  subst hk hl
  rw [M164Value.rows_iff hr ht rows]
  constructor
  · rintro ⟨y, hl, hy⟩
    obtain ⟨b, a, rfl⟩ : ∃ b a, y = [b, a] := match y, hl with | [b, a], _ => ⟨b, a, rfl⟩
    have h1 := of_decide_eq_true (hy _ (.head _))
    have h2 := of_decide_eq_true (hy _ (.tail _ (.head _)))
    have h3 := of_decide_eq_true (hy _ (.tail _ (.tail _ (.head _))))
    have h4 := of_decide_eq_true (hy _ (.tail _ (.tail _ (.tail _ (.head _)))))
    simp only [LeastPoint.dot] at h1 h2 h3 h4
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨[0, 3], rfl, by unfold LeastPoint.Sol; decide⟩
    · exact ⟨[1, 3], rfl, by unfold LeastPoint.Sol; decide⟩
    · exact ⟨[0, 4], rfl, by unfold LeastPoint.Sol; decide⟩

/-- info: 'Cleap.Tests.M164Tests.early_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms early_values

/-- info: 'Cleap.Bridge.M164Value.pair_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M164Value.pair_iff

/-- info: 'Cleap.Bridge.M164Value.plain_of_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M164Value.plain_of_flat

end Cleap.Tests.M164Tests
