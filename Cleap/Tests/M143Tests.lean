import Cleap.Bridge.M143Sums
import Cleap.Bridge.M15Client
import Cleap.Bridge.M5Client
import Cleap.Bridge.M7Client

/-!
# Cleap.Tests.M143Tests: a requested value of `a + b` and of `a + a + 1`, by its rows (step M143)

doc/reports/REPORT-M143.md; doc/trace/M143.md. The experiment, with Ada's hours, is in `scripts/m143`. The two queries with other coefficients are new here, the other ones are clients of earlier steps.
-/

open Cleap.Std (N)
open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M5Client Cleap.Bridge.M7Client Cleap.Bridge.M15Client

namespace Cleap.Tests.M143Tests

open Lean Meta Elab
open Cleap.Bridge.NegFind (Direct Target Why limits)

def run2 : RunReport sum2.ctx sum2.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- The reply to `e`, with the depth of the command. -/
def replied (e : Term) (lim : M92Joint.Limits := limits) : TermElabM NegFind.Reply := do
  let a ← NegShow.ask e NegFind.findCmd
  let deep (c : Core.Context) : Core.Context := { c with maxRecDepth := max c.maxRecDepth NegTableGen.showDepth }
  withOptions NegShow.options (withTheReader Core.Context deep (M143Sums.reply a lim))

/-- Whether the kernel accepts `d` as an answer to `e`. -/
def verdict (e : Term) (d : Direct) : TermElabM String := do
  let t ← Target.of (← NegShow.ask e NegFind.findCmd)
  return match ← NegFind.confirms? (← M143Sums.claim t (← t.known) d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => s!"{repr w}"

/-! ## A sum of two unknowns: `a + b` with `2 ≤ a` and `2 ≤ b` -/

/--
info: this value is excluded, since these can't hold together:
  guard 1: 2 ≤ a
  guard 2: 2 ≤ b
  the requested value: a + b ≤ 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 4, with a = 2 and b = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← replied (← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 3)) run2))).text
  logInfo (← replied (← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) run2))).text

/-! ## Repeated unknown: `a + a + 1` is 5 and 7, and never 6. **An impossible value beside possible ones.** -/

/--
info: 5: has a result: 5, with a = 2
---
info: 6: this value is excluded, since these can't hold together:
---
info: 7: has a result: 7, with a = 3
-/
#guard_msgs in
run_elab do
  for (n, e) in [(5, ← `(odd.reply (Request.value (odd.input 1) (.ofNat 5)) runO)), (6, ← `(odd.reply (Request.value (odd.input 1) (.ofNat 6)) runO)),
      (7, ← `(odd.reply (Request.value (odd.input 1) (.ofNat 7)) runO))] do
    logInfo m!"{n}: {((← replied e).text.splitOn "\n").head!}"

/-! ## A request that the table leaves open -/

/-- info: this value is excluded, since these can't hold together: -/
#guard_msgs in
run_elab do logInfo ((← replied (← `(pinnedSum.reply (Request.value pinnedSum.input (.ofNat 1)) runS))).text.splitOn "\n").head!

/-! ## Each part of the request changed by itself

The evidence against 6 for `a + a + 1` with `1 ≤ a` is refused for another coefficient, input, value and scope, also where the answer there is "no" too. -/

/-- `3·a + 1`, with the same guard. -/
@[logic] def triple : N :=
  let lo : N := free; let a : N := free
  atom!(lo ≤ a) &> N.succ (Cleap.Std.add a (Cleap.Std.add a a))
#guard_msgs (drop info) in #logic_graph triple public lo
#guard_msgs (drop info) in #logic_neg_table triple rules [guardAtom, letFree]
def runT : RunReport triple.ctx triple.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- `a + a + 1` with the guard `lo ≤ 2·a`. -/
@[logic] def half : N :=
  let lo : N := free; let a : N := free
  atom!(lo ≤ 2 * a) &> N.succ (Cleap.Std.add a a)
#guard_msgs (drop info) in #logic_graph half public lo
#guard_msgs (drop info) in #logic_neg_table half rules [guardAtom, letFree]
def runH : RunReport half.ctx half.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: as found: accepted
---
info: a coefficient of the result: refused
---
info: a coefficient of the guard: refused
---
info: the input: refused
---
info: the value: refused
---
info: any result: refused
-/
#guard_msgs in
run_elab do
  let e ← `(odd.reply (Request.value (odd.input 1) (.ofNat 6)) runO)
  let .direct d ← replied e | throwError "no answer"
  for (what, e) in [("as found", e), ("a coefficient of the result", ← `(triple.reply (Request.value (triple.input 1) (.ofNat 6)) runT)),
      ("a coefficient of the guard", ← `(half.reply (Request.value (half.input 1) (.ofNat 6)) runH)), ("the input", ← `(odd.reply (Request.value (odd.input 2) (.ofNat 6)) runO)),
      ("the value", ← `(odd.reply (Request.value (odd.input 1) (.ofNat 7)) runO)), ("any result", ← `(odd.replyAny (Request.any (odd.input 1)) runO))] do
    logInfo m!"{what}: {← verdict e d}"

/-! **Numbers for one value are refused for another**, and so are numbers that break a guard. They are accepted where the request allows them. -/

/-- info: 7: accepted; 6: refused; 7 with 3 ≤ a: accepted; 7 with 4 ≤ a: refused; any result: accepted -/
#guard_msgs in
run_elab do
  let d : Direct := .yes ["a"] [3] 7
  let at7 (lo : Nat) : TermElabM String := do verdict (← `(odd.reply (Request.value (odd.input $(quote lo)) (.ofNat 7)) runO)) d
  logInfo m!"7: {← at7 1}; 6: {← verdict (← `(odd.reply (Request.value (odd.input 1) (.ofNat 6)) runO)) d}; 7 with 3 ≤ a: {← at7 3}; 7 with 4 ≤ a: {← at7 4}; \
    any result: {← verdict (← `(odd.replyAny (Request.any (odd.input 1)) runO)) d}"

/-! ## What stays as it is

A search that is cut short asks the table, for the same reason as before. Requests for every rule, and with an answer of their own, never come here. -/

/--
info: no steps: asked the query's table, as `#logic_neg_show` does, since the fast search reached one of its own limits:
---
info: every rule: asked the query's table, as `#logic_neg_show` does, since the request asks for every rule that applies:
-/
#guard_msgs in
run_elab do
  let first (r : NegFind.Reply) : String := (r.text.splitOn "\n").head!
  logInfo m!"no steps: {first (← replied (← `(odd.reply (Request.value (odd.input 1) (.ofNat 6)) runO)) { limits with pivots := 0, divisors := 0 })}"
  logInfo m!"every rule: {first (← replied (← `(sum2.reply ⟨sum2.input 2, .ofNat 3, .ofNat 3, none, true⟩ run2)))}"

/-! ## A total of three numbers

`a + (b + c)` reaches the source language as `let t := b + c; a + t`, which the recogniser of step M5 doesn't take for a sum. -/

/-- `a + (b + c)` with `lo ≤ a ≤ b ≤ c`. -/
@[logic] def three : N :=
  let lo : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> atom!(b ≤ c) &> Cleap.Std.add a (Cleap.Std.add b c)
#guard_msgs (drop info) in #logic_graph three public lo
#guard_msgs (drop info) in #logic_neg_table three rules [guardAtom, letFree, guardsClash]
def run3 : RunReport three.ctx three.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

theorem three_reads : (AnyWitness.sumBody three.negQuery.body, AnyWitness.sumBody (M143Flat.flat three.negQuery.body)) = (false, true) := by decide +kernel

/--
info: this value is excluded, since these can't hold together:
  guard 1: 2 ≤ a
  guard 2: a ≤ b
  guard 3: b ≤ c
  the requested value: a + b + c ≤ 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 7, with a = 2, b = 2 and c = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: numbers with another total: refused
-/
#guard_msgs in
run_elab do
  let seven ← `(three.reply (Request.value (three.input 2) (.ofNat 7)) run3)
  logInfo (← replied (← `(three.reply (Request.value (three.input 2) (.ofNat 5)) run3))).text
  logInfo (← replied seven).text
  logInfo m!"numbers with another total: {← verdict seven (.yes ["c", "b", "a"] [2, 2, 4] 7)}"

/-! ## Used from outside: the rows decide the request

`derives_iff` for `a + a + 1 = 2n`: whatever the input, no numbers satisfy the two rows, so no even number is a result. -/

theorem no_even (lo n : Nat) : ¬ Derives (Inp.env (odd.input lo)) odd.negQuery.body (.ofNat (2 * n)) := by
  have hr : M50Numbers.Reads (Inp.env (odd.input lo)) (.cons (some lo) .nil) := M50Numbers.Reads.nil.number lo
  have ht : EnvTotal (Inp.env (odd.input lo)) := ⟨Total.ofNat lo, trivial⟩
  rw [M143Sums.derives_iff hr ht rfl]
  rintro ⟨y, hl, hy⟩
  obtain ⟨a, rfl⟩ : ∃ a, y = [a] := match y, hl with | [a], _ => ⟨a, rfl⟩
  have h1 := of_decide_eq_true (hy ⟨0, [2], 1 - ((2 * n : Nat) : Int)⟩ (.tail _ (.head _)))
  have h2 := of_decide_eq_true (hy ⟨0, [-2], -(1 - ((2 * n : Nat) : Int))⟩ (.tail _ (.tail _ (.head _))))
  simp only [LeastPoint.dot] at h1 h2
  omega

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M143Sums.valuePair_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M143Sums.valuePair_iff
/--
info: 'Cleap.Bridge.M143Sums.derives_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M143Sums.derives_iff
/--
info: 'Cleap.Bridge.M143Sums.valuePair_kept' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M143Sums.valuePair_kept
/--
info: 'Cleap.Bridge.M143Sums.outside_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M143Sums.outside_value
/--
info: 'Cleap.Bridge.M143Sums.sumExcludes_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M143Sums.sumExcludes_sound
/--
info: 'Cleap.Bridge.M143Sums.sumShows_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M143Sums.sumShows_sound
/--
info: 'Cleap.Bridge.M143Flat.flat_derives' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M143Flat.flat_derives
/--
info: 'Cleap.Tests.M143Tests.no_even' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms no_even

end Cleap.Tests.M143Tests
