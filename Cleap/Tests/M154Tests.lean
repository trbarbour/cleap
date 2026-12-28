import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M154Any
import Cleap.Tests.M143Tests

/-!
# Cleap.Tests.M154Tests: any result of a query whose sums are nested or have names (step M154)

doc/reports/REPORT-M154.md; doc/trace/M154.md. All queries but `three` (step M143) are new here.
-/

open Cleap.Std (N)
open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable

namespace Cleap.Tests.M154Tests

open Lean Meta Elab
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.NegFind (Direct Target Why)

/-- The reply to `e`, with the depth of the command. -/
def replied (e : Term) (way : Asked → MetaM M144Stops.Reply := fun a => M154Any.respond a) : TermElabM M144Stops.Reply := do
  let a ← NegShow.ask e NegFind.findCmd
  let deep (c : Core.Context) : Core.Context := { c with maxRecDepth := max c.maxRecDepth NegTableGen.showDepth }
  withOptions NegShow.options (withTheReader Core.Context deep (way a))

/-- Whether the kernel accepts `d` as an answer to `e`. -/
def verdict (e : Term) (d : Direct) : TermElabM String := do
  let t ← Target.of (← NegShow.ask e NegFind.findCmd)
  return match ← NegFind.confirms? (← M154Any.claim t (← t.known) d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => s!"{repr w}"

/-! ## A total of three numbers -/

/--
info: has a result: 6, with a = 2, b = 2 and c = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← replied (← `(Cleap.Tests.M143Tests.three.replyAny (Request.any (Cleap.Tests.M143Tests.three.input 2)) Cleap.Tests.M143Tests.run3))).text

/-! ## A sum that is named before the guards, and used in one of them and twice in the result -/

@[logic] def early : N :=
  let hi : N := free; let a : N := free; let b : N := free
  let t : N := Cleap.Std.add a b
  atom!(3 ≤ a) &> atom!(t ≤ hi) &> Cleap.Std.add t (Cleap.Std.add a t)
#guard_msgs (drop info) in #logic_graph early public hi
#guard_msgs (drop info) in #logic_neg_table early rules [guardAtom, letFree, guardsClash]
def runE : RunReport early.ctx early.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 9, with a = 3 and b = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: no result at this input, since these can't hold together:
  guard 1: 3 ≤ a
  guard 2: a + b ≤ 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← replied (← `(early.replyAny (Request.any (early.input 5)) runE))).text
  logInfo (← replied (← `(early.replyAny (Request.any (early.input 2)) runE))).text

/-! ## Repeated and hidden names, and a private number that is bound after a sum and a guard -/

@[logic] def hidden : N :=
  let lo : N := free; let hi : N := free; let a : N := free
  let t : N := Cleap.Std.add a a
  atom!(lo ≤ t) &>
  let b : N := free
  let t : N := Cleap.Std.add (Cleap.Std.add t b) t
  atom!(t + a ≤ hi) &> atom!(1 ≤ b) &> N.succ (Cleap.Std.add t b)
#guard_msgs (drop info) in #logic_graph hidden public lo hi
#guard_msgs (drop info) in #logic_neg_table hidden rules [guardAtom, letFree, guardsClash]
def runH : RunReport hidden.ctx hidden.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 11, with a = 2 and b = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: no result at this input, since these can't hold together:
  guard 1: 3 ≤ 2·a
  guard 2: 5·a + b ≤ 10
  guard 3: 1 ≤ b
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← replied (← `(hidden.replyAny (Request.any (hidden.input 3 11)) runH))).text
  logInfo (← replied (← `(hidden.replyAny (Request.any (hidden.input 3 10)) runH))).text

/-! ## Two unknowns with the same name -/

@[logic] def same : N :=
  let lo : N := free; let b : N := free
  let t : N := Cleap.Std.add b b
  atom!(lo ≤ t) &>
  let b : N := free
  atom!(t + 1 ≤ b) &> atom!(b ≤ 5) &> Cleap.Std.add t b
#guard_msgs (drop info) in #logic_graph same public lo
#guard_msgs (drop info) in #logic_neg_table same rules [guardAtom, letFree, guardsClash]
def runS : RunReport same.ctx same.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 9, with b = 2 and b#2 = 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: no result at this input, since these can't hold together:
  guard 1: 5 ≤ 2·b
  guard 2: 2·b + 1 ≤ b#2
  guard 3: b#2 ≤ 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← replied (← `(same.replyAny (Request.any (same.input 3)) runS))).text
  logInfo (← replied (← `(same.replyAny (Request.any (same.input 5)) runS))).text

/-! ## What stays with the table: a choice, a named greatest number, and an input that isn't defined -/

@[logic] def choice : N :=
  let lo : N := free; let a : N := free; let b : N := free
  let t : N := Cleap.Std.add a b
  atom!(lo ≤ t) &> (Cleap.Std.add t a <|> t)
#guard_msgs (drop info) in #logic_graph choice public lo
#guard_msgs (drop info) in #logic_neg_table choice rules [guardAtom, letFree, guardsClash]
def runC : RunReport choice.ctx choice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

@[logic] def mixed : N :=
  let hi : N := free; let a : N := free; let b : N := free
  let t : N := Cleap.Std.add a b
  atom!(t ≤ hi) &> match a with
    | .zero => t
    | .succ m => m
#guard_msgs (drop info) in #logic_graph mixed public hi
#guard_msgs (drop info) in #logic_neg_table mixed rules [guardAtom, letFree, guardsClash]
def runM : RunReport mixed.ctx mixed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
---
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
---
info: asked the query's table, as `#logic_neg_show` does, since an input isn't defined:
unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
run_elab do
  logInfo (← replied (← `(choice.replyAny (Request.any (choice.input 2)) runC))).text
  logInfo (← replied (← `(mixed.replyAny (Request.any (mixed.input 2)) runM))).text
  logInfo (← replied (← `(early.replyAny (Request.any (.bot : Cleap.Source.Val .nat)) runE))).text

/-! ## What the kernel refuses: another input's answer, another result, another order of the unknowns, one unknown too few, another query's rows -/

/--
info: its own input: accepted
its own input: accepted
another input: refused
another input: refused
another result: refused
another order: refused
one unknown too few: refused
one guard too few: refused
a requested value: refused
one guard twice: refused
another query: refused
-/
#guard_msgs in
run_elab do
  let big ← `(early.replyAny (Request.any (early.input 5)) runE)
  let small ← `(early.replyAny (Request.any (early.input 2)) runE)
  let get (e : Term) : TermElabM Direct := do
    let .ok d ← (M154Any.answer (fun _ => pure ()) (← NegShow.ask e NegFind.findCmd) NegFind.limits).run | throwError "no answer"
    return d
  let yes ← get big
  let no ← get small
  let .yes names us r := yes | throwError "expected a result"
  let .no _ gs m D := no | throwError "expected no result"
  let mut out := #[]
  for (what, e, d) in [("its own input", big, yes), ("its own input", small, no), ("another input", small, yes), ("another input", big, no), ("another result", big, .yes names us (r + 1)),
      ("another order", big, .yes names us.reverse r), ("one unknown too few", big, .yes names us.tail r), ("one guard too few", small, .no names gs.tail m D),
      ("a requested value", small, .no names gs (some 9) D), ("one guard twice", small, .no names (gs ++ gs.take 1) m D), ("another query", ← `(hidden.replyAny (Request.any (hidden.input 3 10)) runH), no)] do
    out := out.push s!"{what}: {← verdict e d}"
  logInfo ("\n".intercalate out.toList)

/-! ## The other requests are as they were: a requested value, and a query without names -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
---
info: has a result: 4, with a = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  for e in [← `(early.reply (Request.value (early.input 5) (.ofNat 9)) runE), ← `(Cleap.Bridge.M7Client.twice.replyAny (Request.any (Cleap.Bridge.M7Client.twice.input 2 5)) ⟨0, Cleap.Bridge.defaultSchedule, 2⟩)] do
    let old ← replied e fun a => NegFind.respond a
    let new ← replied e
    logInfo (if old.text == new.text then new.text else s!"different: {old.text}\n{new.text}")

/-! ## The theorem used from outside: `early` has a result exactly when `3 ≤ hi` -/

theorem early_iff (hi : Nat) : (∃ v, Total v ∧ Derives (Inp.env (early.input hi)) early.negQuery.body v) ↔ 3 ≤ hi := by
  have hr : M50Numbers.Reads (Inp.env (early.input hi)) (.cons (some hi) .nil) := M50Numbers.Reads.nil.number hi
  have ht : EnvTotal (Inp.env (early.input hi)) := ⟨Total.ofNat hi, trivial⟩
  obtain ⟨k, hk, rows⟩ : ∃ k : Int, k = -hi ∧ M154Any.anyRows (.cons (some hi) .nil) early.negQuery.body = some (2, [⟨1, [0, -1], 3⟩, ⟨2, [1, 1], k⟩]) :=
    ⟨0 + (0 + (-1 * (hi : Int) + 0)) + (0 + 0), by omega, rfl⟩
  subst hk
  rw [M154Any.any_iff hr ht rows]
  constructor
  · rintro ⟨y, hl, hy⟩
    obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := match y, hl with | [a, b], _ => ⟨a, b, rfl⟩
    have h1 := of_decide_eq_true (hy _ (.head _))
    have h2 := of_decide_eq_true (hy _ (.tail _ (.head _)))
    simp only [LeastPoint.dot] at h1 h2
    omega
  · intro h
    refine ⟨[0, 3], rfl, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · cases List.mem_singleton.mp hc
      refine decide_eq_true ?_
      simp only [LeastPoint.dot]
      omega

/-- info: 'Cleap.Tests.M154Tests.early_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms early_iff

end Cleap.Tests.M154Tests
