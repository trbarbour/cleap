import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M234Graph

/-!
# Cleap.Tests.M234Tests: a `match` on a sum with a part that may have no value (step M234)

doc/TASK-LEAN-AFTER-1763.md M234; doc/reports/REPORT-M234.md. Each query gets its graph by the private `#m234_graph`. Its table and `#logic_neg_find` are the public commands, unchanged.
-/

open Cleap.Std
open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M234Open

namespace Cleap.Tests.M234Tests

/-! ## A branch that doesn't look at the predecessor

`y` has a value only where `hi` is 3 at least. With `n = 1` the sum is a successor without `y`. So the query has a result there, and a reader that wanted the value of the sum first would miss it. -/

@[logic] def ignores : N :=
  let hi : N := free
  let n : N := free
  let w : N := free
  atom!(w ≤ hi) &>
    let y : N := atom!(3 ≤ hi) &> w
    match add n y with | .zero => .zero | .succ _ => .succ .zero

/--
info: Cleap.Tests.M234Tests.ignores: a graph with a case for each value
alternative 1 of 3: number 1 is 0, number 2 is 0
alternative 2 of 3: number 1 is 0, number 2 is a successor
alternative 3 of 3: number 1 is a successor
-/
#guard_msgs in
#m234_graph ignores public hi n
#guard_msgs (drop info) in
#logic_neg_table ignores rules [guardAtom, letFree, guardsClash, alternatives]

/-! `y` has no value, and `n = 1`: a result. -/
/--
info: has a result: 1, by alternative 3 of 3, with unknown 1 = 0 and unknown 2 = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find ignores.replyAny (Request.any (ignores.input 1 1)) ⟨0, defaultSchedule, 2⟩
/-! With `n = 0` the sum needs `y`. Either input can be changed. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 3, since these can't hold together:
  guard 3: 2 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 3: 2 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 1: unknown 1 + 1 ≤ 0
n: exactly 1 more is enough (1), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := n) ignores.replyAny (Request.any (ignores.input 1 0)) ⟨0, defaultSchedule, 2⟩
/--
info: no result at this input, since no alternative has one:
alternative 1 of 3, since these can't hold together:
  guard 3: 2 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 3: 2 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 1: unknown 1 + 1 ≤ 0
hi: exactly 2 more is enough (3), by alternative 1 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := hi) ignores.replyAny (Request.any (ignores.input 1 0)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 3 of 3, since these can't hold together:
  the requested value: 1 ≤ 0
n, for the result 0: exactly 2 less is enough (0), by alternative 1 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := n) ignores.reply (Request.value (ignores.input 4 2) (.ofNat 0)) ⟨0, defaultSchedule, 2⟩

/-! ## A branch that does -/

@[logic] def demands : N :=
  let hi : N := free
  let n : N := free
  let w : N := free
  atom!(w ≤ hi) &>
    let y : N := atom!(3 ≤ hi) &> w
    match add n y with | .zero => .zero | .succ p => p

#guard_msgs (drop info) in
#m234_graph demands public hi n
#guard_msgs (drop info) in
#logic_neg_table demands rules [guardAtom, letFree, guardsClash, alternatives]
/-! The same input has no result here, and it is `hi` that has to change. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 3, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 3: 2 ≤ 0
hi: exactly 2 more is enough (3), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := hi) demands.replyAny (Request.any (demands.input 1 1)) ⟨0, defaultSchedule, 2⟩
/--
info: has a result: 4, by alternative 3 of 3, with unknown 1 = 1 and unknown 2 = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find demands.reply (Request.value (demands.input 3 2) (.ofNat 4)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 1: unknown 1 ≤ 1
  guard 2: unknown 2 ≤ 3
  the requested value: 5 ≤ unknown 1 + unknown 2
n, for the result 5: exactly 1 more is enough (3), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := n) demands.reply (Request.value (demands.input 3 2) (.ofNat 5)) ⟨0, defaultSchedule, 2⟩

/-! ## The source itself

`hi = n = 1`. The two queries have the same `match`, and differ in the branch only. These proofs use the source's own rules, and no case of this step. -/

/-- `let y := failed; match 1 + y with | 0 => 0 | p + 1 => f p`. -/
def sample (f : Tm [.nat, .nat] .nat) : Tm [] .nat := .let_ .failed (.caseNat (.recNat (.succ .nzero) (.var .here) (.succ (.var .here))) .nzero f)

example : Derives .nil (sample (.succ .nzero)) (.ofNat 1) := .let_ .bot (.caseSucc (Derives.recNat_iff.mpr ⟨.succ .bot, .succ .bot, .succ .bot (.succ .bot)⟩) (.succ .nzero))

/-- The sum itself has no total value, since `y` has none. -/
theorem no_sum {u : Val .nat} (h : Derives (.cons .bot .nil) (.recNat (.succ .nzero) (.var .here) (.succ (.var .here)) : Tm [.nat] .nat) u) : ¬ Total u := by
  intro hu
  obtain ⟨_, j, _, hj, _⟩ := Cleap.Source.Recursion.add_total h hu
  have hj := Derives.var_iff.mp hj
  cases j <;> cases hj

/-- With the predecessor there is no total result, whatever it is. -/
example (v : Val .nat) (hv : Total v) : ¬ Derives .nil (sample (.var .here)) v := by
  intro h
  obtain ⟨y, hy, h⟩ := Derives.let_iff.mp h
  cases Derives.failed_iff.mp hy
  rcases Derives.caseNat_iff.mp h with rfl | ⟨hs, _⟩ | ⟨u, hs, hd⟩
  · cases hv
  · exact no_sum hs .nzero
  · have hu := Total.le_eq hv (Derives.var_iff.mp hd)
    subst hu
    exact no_sum hs (.succ hv)

/-- **An eager reader loses the first one.** It names the sum, and asks for a number `p` with `sum = p + 1`. -/
example (v : Val .nat) (hv : Total v) : ¬ Derives .nil (.let_ .failed (.let_ (.recNat (.succ .nzero) (.var .here) (.succ (.var .here))) (M226Number.succAt .here (.caseNat (.var .here) .nzero (.succ .nzero))))) v := by
  intro h
  obtain ⟨y, hy, h⟩ := Derives.let_iff.mp h
  cases Derives.failed_iff.mp hy
  obtain ⟨u, hu, h⟩ := Derives.let_iff.mp h
  obtain ⟨⟨w, hw, hx⟩, _⟩ := (M226Number.succAt_iff hv).mp h
  cases hx
  exact no_sum hu (.succ hw)

/-- The rule is about every value, also one that isn't finished: `p + 1` without a value for `p`. -/
example {ρ : Env [.nat, .nat]} {v : Val .nat} : Derives ρ (on (.recNat (.var .here) (.var (.there .here)) (.succ (.var .here))) .nzero (.succ (.var .here))) v ↔
    Derives ρ (.caseNat (.recNat (.var .here) (.var (.there .here)) (.succ (.var .here))) .nzero (.succ (.var .here))) v := on_iff ..
example : Derives (.cons (.ofNat 1) (.cons .bot .nil)) (on (.recNat (.var .here) (.var (.there .here)) (.succ (.var .here))) .nzero (.succ (.var .here)) : Tm [.nat, .nat] .nat) (.succ .bot) :=
  on_iff .. |>.mpr (.caseSucc (Derives.recNat_iff.mpr ⟨_, .var (.refl _), .succ .bot (.succ .bot)⟩) (.succ .bot))

/-! ## The same sum twice, by its name

Both matches have one predecessor. So the result is `2 * (n + y - 1)`, or 1 where `n + y` is 0. -/

@[logic] def twice : N :=
  let hi : N := free
  let n : N := free
  let y : N := atom!(n ≤ 2) &> hi
  let t : N := add n y
  add (match t with | .zero => .zero | .succ p => p) (match t with | .zero => .succ .zero | .succ r => r)

/--
info: Cleap.Tests.M234Tests.twice: a graph with a case for each value
alternative 1 of 3: number 1 is 0, number 2 is 0
alternative 2 of 3: number 1 is 0, number 2 is a successor
alternative 3 of 3: number 1 is a successor
-/
#guard_msgs in
#m234_graph twice public hi n
#guard_msgs (drop info) in
#logic_neg_table twice rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 8, by alternative 3 of 3, with unknown 1 = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 3 2) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 1: 1 ≤ unknown 1
  the requested value: 2·unknown 1 + 6 ≤ 7
hi, for the result 7: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := hi) twice.reply (Request.value (twice.input 3 2) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩

/-! ## One `match` on the predecessor of another

`n + y` is 2 at least. With `n = 2` nothing looks at `y`. -/

@[logic] def deeper : N :=
  let n : N := free
  let y : N := Logic.failed
  match add n y with | .zero => .zero | .succ p => match p with | .zero => .zero | .succ _ => n

/--
info: Cleap.Tests.M234Tests.deeper: a graph with a case for each value
alternative 1 of 3: number 1 is 0
alternative 2 of 3: number 1 is a successor, number 2 is 0
alternative 3 of 3: number 1 is a successor, number 2 is a successor
-/
#guard_msgs in
#m234_graph deeper public n
#guard_msgs (drop info) in
#logic_neg_table deeper rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 2, by alternative 3 of 3, with unknown 1 = 1 and unknown 2 = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find deeper.replyAny (Request.any (deeper.input 2)) ⟨0, defaultSchedule, 2⟩
/--
info: no result at this input, since no alternative has one:
alternative 1 of 3, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 3: 1 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 1: unknown 2 + 1 ≤ unknown 1
  guard 2: unknown 1 ≤ 0
n: exactly 1 more is enough (2), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := n) deeper.replyAny (Request.any (deeper.input 1)) ⟨0, defaultSchedule, 2⟩

/-! ## A reply in part

The second way is a product, which no reader reads. What is known of the others is said, and nothing of the whole. -/

@[logic] def times (a : N) : N → N
  | .zero => .zero
  | .succ b => add a (times a b)

@[logic] def partly : N :=
  let hi : N := free
  let n : N := free
  let y : N := atom!(3 ≤ hi) &> hi
  (match add n y with | .zero => .zero | .succ _ => .succ .zero) <|> times n n

/--
info: Cleap.Tests.M234Tests.partly: a graph with a case for each value
alternative 1 of 4: alternative 1 of the query's 2, number 1 is 0, number 2 is 0
alternative 2 of 4: alternative 1 of the query's 2, number 1 is 0, number 2 is a successor
alternative 3 of 4: alternative 1 of the query's 2, number 1 is a successor
alternative 4 of 4: alternative 2 of the query's 2
-/
#guard_msgs in
#m234_graph partly public hi n
#guard_msgs (drop info) in
#logic_neg_table partly rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 1, by alternative 3 of 4, with unknown 1 = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find partly.reply (Request.value (partly.input 1 4) (.ofNat 1)) ⟨0, defaultSchedule, 2⟩
/--
info: undecided by the fast search:
alternative 1 of 4 hasn't this value, since these can't hold together (checked by the kernel):
  guard 2: 2 ≤ 0
alternative 2 of 4 hasn't this value, since these can't hold together (checked by the kernel):
  guard 2: 2 ≤ 0
alternative 3 of 4 hasn't this value, since these can't hold together (checked by the kernel):
  guard 1: unknown 1 + 1 ≤ 0
alternative 4 of 4 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 4 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
n, for the result 1: the fast search hasn't decided about 0 itself; exactly 1 more is enough (1), by alternative 3 of 4
-/
#guard_msgs in
#logic_neg_find (changing := n) partly.reply (Request.value (partly.input 1 0) (.ofNat 1)) ⟨0, defaultSchedule, 2⟩

/-! ## Eight cases, and nine

A sum of two parts has three cases: both are 0, only the first is, or the first is a successor. -/

@[logic] def eight : N :=
  let hi : N := free
  let n : N := free
  let y : N := atom!(3 ≤ hi) &> hi
  (match add n y with | .zero => .zero | .succ _ => .succ .zero) <|> ((match add hi y with | .zero => .zero | .succ p => p) <|> (match n with | .zero => .zero | .succ p => p))

/--
info: Cleap.Tests.M234Tests.eight: a graph with a case for each value
alternative 1 of 8: alternative 1 of the query's 3, number 1 is 0, number 2 is 0
alternative 2 of 8: alternative 1 of the query's 3, number 1 is 0, number 2 is a successor
alternative 3 of 8: alternative 1 of the query's 3, number 1 is a successor
alternative 4 of 8: alternative 2 of the query's 3, number 1 is 0, number 2 is 0
alternative 5 of 8: alternative 2 of the query's 3, number 1 is 0, number 2 is a successor
alternative 6 of 8: alternative 2 of the query's 3, number 1 is a successor
alternative 7 of 8: alternative 3 of the query's 3, number 1 is 0
alternative 8 of 8: alternative 3 of the query's 3, number 1 is a successor
-/
#guard_msgs in
#m234_graph eight public hi n
#guard_msgs (drop info) in
#logic_neg_table eight rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 7, by alternative 6 of 8, with unknown 1 = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find eight.reply (Request.value (eight.input 4 3) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩

@[logic] def nine : N :=
  let hi : N := free
  let n : N := free
  let y : N := atom!(3 ≤ hi) &> hi
  let z : N := atom!(3 ≤ n) &> n
  add (match add n y with | .zero => .zero | .succ _ => .succ .zero) (match add hi z with | .zero => .zero | .succ _ => .succ .zero)

/--
info: Cleap.Tests.M234Tests.nine: a graph of the query as it was written, since it has 9 alternatives and the search reads 8
-/
#guard_msgs in
#m234_graph nine public hi n
example : nine.body = nine.written := rfl

/-! ## The sum of a successor and nothing

Step M226 left this `match` as it was written (`M226Tests.hollow`). -/

example : (cases (.let_ (.succ .failed) (.caseNat (.var .here) (.succ .nzero) .nzero) : Tm [] .nat)).map (·.map (·.opened)) = some [true] := by decide +kernel

/-! ## For other files: the query and its graph, at every total input -/

example (u : ignores.sel.PEnv) (hu : Graph.PEnvTotal ignores.sel u) (v : Val .nat) : Graph.selGraph ignores.sel ignores.body u v ↔ Total v ∧ Graph.Fixed ignores.sel u .nil (source% ignores) v := ignores.source u hu v

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M234Open.on_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms on_iff
/--
info: 'Cleap.Bridge.M234Open.split_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms split_iff
/--
info: 'Cleap.Tests.M234Tests.ignores.source' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ignores.source

end Cleap.Tests.M234Tests
