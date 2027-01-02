import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M225Graph

/-!
# Cleap.Tests.M225Tests: the ordinary commands on queries with a `match` on a `Bool` unknown (step M225)

doc/TASK-LEAN-AFTER-1702.md M225; doc/reports/REPORT-M225.md. Each query gets its graph by the private `#m225_graph`. Its table, `#logic_neg_find` and `#logic_neg_show` are the public commands, unchanged.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M225Graph (draw outcomes)

namespace Cleap.Tests.M225Tests

/-! ## Two matches on one unknown

A long shift has three hours of work and a break of one, a short one has one and no break. So 2 and 3 are never results. -/

@[logic] def shift : N :=
  let hours : N := free
  let long : Bool := free
  let work : N := (match long with | true => .succ (.succ (.succ .zero)) | false => .succ .zero)
  atom!(work ≤ hours) &> Cleap.Std.add work (match long with | true => .succ .zero | false => .zero)

/--
error: #logic_pairing: `Cleap.Tests.M225Tests.shift.M1.L` is not a generated recursion with at most one fixed parameter (two or more are outside the table, step V7 W8), nor a match on one number whose alternatives are `0` and `succ p`, or `0`, `succ 0` and `succ (succ w)`, with numbers as results
-/
#guard_msgs in
#logic_graph shift public hours

/--
info: Cleap.Tests.M225Tests.shift: a graph with a case for each value
alternative 1 of 2 is the query with long = false
alternative 2 of 2 is the query with long = true
-/
#guard_msgs in
#m225_graph shift public hours
#guard_msgs (drop info) in
#logic_neg_table shift rules [guardAtom, letFree, guardsClash, alternatives]

/-! **A result, an exclusion and a change.** -/

/--
info: has a result: 4, by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find shift.reply (Request.value (shift.input 3) (.ofNat 4)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 2 ≤ 1
alternative 2 of 2, since these can't hold together:
  the requested value: 4 ≤ 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find shift.reply (Request.value (shift.input 5) (.ofNat 2)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 4 ≤ 1
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
hours, for the result 4: exactly 1 more is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := hours) shift.reply (Request.value (shift.input 2) (.ofNat 4)) ⟨0, defaultSchedule, 2⟩

/-! The table answers by itself too. -/

/--
info: has a result: 4 (checked: every guard holds there, and the result is the requested value)
the result is alternative 2 of 2 (right)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show shift.reply (Request.value (shift.input 3) (.ofNat 4)) ⟨0, defaultSchedule, 2⟩

/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(outsideImage, outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): no preimage: the one result at this input is 1
  alternative 2 (right): no preimage: the one result at this input is 4
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show shift.reply (Request.value (shift.input 5) (.ofNat 2)) ⟨0, defaultSchedule, 2⟩

/--
info: certified: no result at this input, by the rule alternatives (tree alternatives(guardsClash(guard 1, private numbers at least ), guardsClash(guard 1, private numbers at least )); every total output excluded)
reason: none of the 2 alternatives has a result:
  alternative 1 (left): no result, since guard 1 fails at private numbers  and above, where the other guards allow nothing smaller
  alternative 2 (right): no result, since guard 1 fails at private numbers  and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show shift.replyAny (Request.any (shift.input 0)) ⟨0, defaultSchedule, 2⟩

/-- **The graph is the source's**, at every input. -/
example (u : shift.sel.PEnv) (v : Val .nat) : Graph.selGraph shift.sel shift.body u v ↔ Total v ∧ Graph.Fixed shift.sel u .nil (source% shift) v := shift.source u v

/-- **Both outcomes of the one draw**, before any reader: a value of the query as it was written is one with `long = false` or with `long = true`, in every `match`. -/
example {ρ : Env [.nat]} {v : Val .nat} : Derives ρ shift.written v ↔
    Derives (.cons .zero ρ) (M219Split.pick .here false (match shift.written with | .let_ (a := .bit) _ b => b | _ => .failed)) v ∨
      Derives (.cons .one ρ) (M219Split.pick .here true (match shift.written with | .let_ (a := .bit) _ b => b | _ => .failed)) v := outcomes

/-- The body without the unknown is the query's own, by computation. -/
example : shift.body = draw shift.written := shift.cases

/-! **The first thing that is still refused**: what is said of the compiled query goes through the translation that has no such `match`. -/

/--
error: #logic_pairing: `Cleap.Tests.M225Tests.shift.M1.L` is not a generated recursion with at most one fixed parameter (two or more are outside the table, step V7 W8), nor a match on one number whose alternatives are `0` and `succ p`, or `0`, `succ 0` and `succ (succ w)`, with numbers as results
-/
#guard_msgs in
#logic_graph_sound shift

/-! ## The control: an unknown for each `match`

With a draw for each, 2 is a result. So a graph that drew twice would be wrong for `shift`. -/

@[logic] def drawnTwice : N :=
  let hours : N := free
  let long : Bool := free
  let rest : Bool := free
  let work : N := (match long with | true => .succ (.succ (.succ .zero)) | false => .succ .zero)
  atom!(work ≤ hours) &> Cleap.Std.add work (match rest with | true => .succ .zero | false => .zero)

/--
info: Cleap.Tests.M225Tests.drawnTwice: a graph with a case for each value
alternative 1 of 4 is the query with long = false and rest = false
alternative 2 of 4 is the query with long = false and rest = true
alternative 3 of 4 is the query with long = true and rest = false
alternative 4 of 4 is the query with long = true and rest = true
-/
#guard_msgs in
#m225_graph drawnTwice public hours
#guard_msgs (drop info) in
#logic_neg_table drawnTwice rules [guardAtom, letFree, guardsClash, alternatives]

/--
info: has a result: 2, by alternative 2 of 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find drawnTwice.reply (Request.value (drawnTwice.input 5) (.ofNat 2)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 2 (checked: every guard holds there, and the result is the requested value)
the result is alternative 2 of 4 (right, left)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show drawnTwice.reply (Request.value (drawnTwice.input 5) (.ofNat 2)) ⟨0, defaultSchedule, 2⟩

/-! ## A dead branch, and an unknown that nobody looks at -/

@[logic] def unused : N :=
  let n : N := free
  let _spare : Bool := free
  let full : Bool := free
  match full with
  | true => (atom!(n + 1 ≤ n) &> n)
  | false => .succ n

/--
info: Cleap.Tests.M225Tests.unused: a graph with a case for each value
alternative 1 of 2 is the query with full = false
alternative 2 of 2 is the query with full = true
-/
#guard_msgs in
#m225_graph unused public n
#guard_msgs (drop info) in
#logic_neg_table unused rules [guardAtom, letFree, guardsClash, alternatives]

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 5 ≤ 3
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
n, for the result 5: exactly 2 more is enough (4), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := n) unused.reply (Request.value (unused.input 2) (.ofNat 5)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 5 (checked: every guard holds there, and the result is the requested value)
the result is alternative 1 of 2 (left)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show unused.reply (Request.value (unused.input 4) (.ofNat 5)) ⟨0, defaultSchedule, 2⟩

/-! ## Shadowing

The `b` of `x` is another one than the `b` outside. -/

@[logic] def hidden : N :=
  let n : N := free
  let b : Bool := free
  let x : N := (let b : Bool := free; (match b with | true => n | false => .zero))
  atom!(1 ≤ n) &> Cleap.Std.add x (match b with | true => .succ (.succ .zero) | false => .zero)

/--
info: Cleap.Tests.M225Tests.hidden: a graph with a case for each value
alternative 1 of 4 is the query with b = false and b#2 = false
alternative 2 of 4 is the query with b = false and b#2 = true
alternative 3 of 4 is the query with b = true and b#2 = false
alternative 4 of 4 is the query with b = true and b#2 = true
-/
#guard_msgs in
#m225_graph hidden public n
#guard_msgs (drop info) in
#logic_neg_table hidden rules [guardAtom, letFree, guardsClash, alternatives]

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 4, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 4, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 3 of 4, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 4 of 4, since these can't hold together:
  guard 1: 1 ≤ 0
n, for the result 9: exactly 7 more is enough (7), by alternative 4 of 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := n) hidden.reply (Request.value (hidden.input 0) (.ofNat 9)) ⟨0, defaultSchedule, 2⟩

/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(outsideImage, outsideImage, outsideImage, outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 4 alternatives excludes it:
  alternative 1 (left): no preimage: the one result at this input is 0
  alternative 2 (right, left): no preimage: the one result at this input is 6
  alternative 3 (right, right, left): no preimage: the one result at this input is 2
  alternative 4 (right, right, right): no preimage: the one result at this input is 8
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show hidden.reply (Request.value (hidden.input 6) (.ofNat 9)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 9, by alternative 4 of 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.reply (Request.value (hidden.input 7) (.ofNat 9)) ⟨0, defaultSchedule, 2⟩

/-! ## Eight alternatives, and a ninth

The table has no rule for a sum of three names, so it can't answer about `eight` by itself. With a ninth alternative the query stays as it was written, and the first alternative still has its answer. -/

@[logic] def eight : N :=
  let n : N := free
  let a : Bool := free
  let b : Bool := free
  let c : Bool := free
  Cleap.Std.add (match a with | true => n | false => .zero) (Cleap.Std.add (match b with | true => n | false => .zero) (match c with | true => n | false => .zero))

/--
info: Cleap.Tests.M225Tests.eight: a graph with a case for each value
alternative 1 of 8 is the query with a = false and b = false and c = false
alternative 2 of 8 is the query with a = false and b = false and c = true
alternative 3 of 8 is the query with a = false and b = true and c = false
alternative 4 of 8 is the query with a = false and b = true and c = true
alternative 5 of 8 is the query with a = true and b = false and c = false
alternative 6 of 8 is the query with a = true and b = false and c = true
alternative 7 of 8 is the query with a = true and b = true and c = false
alternative 8 of 8 is the query with a = true and b = true and c = true
-/
#guard_msgs in
#m225_graph eight public n
#guard_msgs (drop info) in
#logic_neg_table eight rules [guardAtom, letFree, guardsClash, alternatives]

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 8, since these can't hold together:
  the requested value: 5 ≤ 0
alternative 2 of 8, since these can't hold together:
  the requested value: 5 ≤ 2
alternative 3 of 8, since these can't hold together:
  the requested value: 5 ≤ 2
alternative 4 of 8, since these can't hold together:
  the requested value: 5 ≤ 4
alternative 5 of 8, since these can't hold together:
  the requested value: 5 ≤ 2
alternative 6 of 8, since these can't hold together:
  the requested value: 5 ≤ 4
alternative 7 of 8, since these can't hold together:
  the requested value: 5 ≤ 4
alternative 8 of 8, since these can't hold together:
  the requested value: 6 ≤ 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find eight.reply (Request.value (eight.input 2) (.ofNat 5)) ⟨0, defaultSchedule, 2⟩

/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show eight.reply (Request.value (eight.input 2) (.ofNat 5)) ⟨0, defaultSchedule, 2⟩

@[logic] def nine : N :=
  let n : N := free
  let a : Bool := free
  let b : Bool := free
  let c : Bool := free
  (atom!(n ≤ 3) &> n) <|>
    Cleap.Std.add (match a with | true => n | false => .zero) (Cleap.Std.add (match b with | true => n | false => .zero) (match c with | true => n | false => .zero))

/--
info: Cleap.Tests.M225Tests.nine: a graph of the query as it was written, since it has 9 alternatives and the search reads 8
-/
#guard_msgs in
#m225_graph nine public n
#guard_msgs (drop info) in
#logic_neg_table nine rules [guardAtom, letFree, guardsClash, alternatives]

/--
info: has a result: 2, by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find nine.reply (Request.value (nine.input 2) (.ofNat 2)) ⟨0, defaultSchedule, 2⟩

/--
info: undecided by the fast search:
alternative 1 of 2 hasn't this value, since these can't hold together (checked by the kernel):
  the requested value: 6 ≤ 2
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find nine.reply (Request.value (nine.input 2) (.ofNat 6)) ⟨0, defaultSchedule, 2⟩

/-- So the graph of `nine` is the one of the query as it was written. -/
example : nine.body = nine.written := rfl

/-! ## A name with unknowns of its own

The names of the unknowns are lost: the command reads them off the definition, which has one alternative. -/

@[logic] def named : N :=
  let hours : N := free
  let long : Bool := free
  let x : N := free
  let y : N := (let z : N := free; atom!(z ≤ hours) &> atom!(x ≤ z) &> (match long with | true => Cleap.Std.add z z | false => .succ z))
  atom!(1 ≤ x) &> Cleap.Std.add y x

/--
info: Cleap.Tests.M225Tests.named: a graph with a case for each value
alternative 1 of 2 is the query with long = false
alternative 2 of 2 is the query with long = true
-/
#guard_msgs in
#m225_graph named public hours
#guard_msgs (drop info) in
#logic_neg_table named rules [guardAtom, letFree, guardsClash, alternatives]

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: unknown 2 ≤ 2
  guard 2: unknown 1 ≤ unknown 2
  the requested value: 9 ≤ unknown 1 + unknown 2 + 1
alternative 2 of 2, since these can't hold together:
  guard 1: unknown 2 ≤ 2
  guard 2: unknown 1 ≤ unknown 2
  the requested value: 9 ≤ unknown 1 + 2·unknown 2
hours, for the result 9: exactly 1 more is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := hours) named.reply (Request.value (named.input 2) (.ofNat 9)) ⟨0, defaultSchedule, 2⟩

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M225Graph.outcomes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms outcomes
/--
info: 'Cleap.Bridge.M225Graph.graph_source' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M225Graph.graph_source
/--
info: 'Cleap.Tests.M225Tests.shift.source' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms shift.source

end Cleap.Tests.M225Tests
