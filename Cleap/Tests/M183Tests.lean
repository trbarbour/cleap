import Cleap.Bridge.M183Client

/-!
# Cleap.Tests.M183Tests: a second change under a first one, where the query names its sums (step M183)

doc/TASK-LEAN-AFTER-1379.md M183; doc/reports/REPORT-M183.md. The replies are computed again in each build. `scripts/m183` has many more, judged without Lean.
-/

open Cleap.Source (Env Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M171Client Cleap.Bridge.M183Client Cleap.Bridge.M183Named
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M172Fixed (Given)

namespace Cleap.Tests.M183Tests

/-! ## Replies -/

/-! **An input that is used several times**: `each` is in two names, and one of them is doubled. With 3 of it, 2·(4 + 3) has to fit. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 2·x ≤ 4
  guard 2: 6 ≤ x
with each = 3: most: exactly 8 more is enough (14)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 each := 3, most, twice.replyAny (Request.any (twice.input 1 6 7)) run

/-! **Two inputs with the same number today**, 7. Which one is changed first matters. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: x + 1 ≤ 0
with left = 4: no change of right is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 left := 4, right, seesaw.replyAny (Request.any (seesaw.input 7 7)) run
/--
info: no result at this input, since these can't hold together:
  guard 1: x + 1 ≤ 0
with right = 4: left: exactly 2 less is enough (5)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 right := 4, left, seesaw.replyAny (Request.any (seesaw.input 7 7)) run

/-! **An input that cancels out.** As the first change it alters nothing, and as the second it is of no use. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 7 ≤ x
  guard 2: x ≤ y
  guard 3: y ≤ 4
with extra = 9: hi: exactly 3 more is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 extra := 9, hi, cancels.replyAny (Request.any (cancels.input 2 7 4)) run
/--
info: no result at this input, since these can't hold together:
  guard 1: 7 ≤ x
  guard 2: x ≤ y
  guard 3: y ≤ 4
with hi = 6: extra: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 hi := 6, extra, cancels.replyAny (Request.any (cancels.input 2 7 4)) run

/-! **Hours and money.** Both answers are given as they are asked for. Which pair is better isn't said, and units aren't added up. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 8 ≤ a + b
  guard 3: 15·a + 20·b ≤ 100
with hours = 7: money: exactly 15 more is enough (115)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 hours := 7, money, shift.replyAny (Request.any (shift.input 8 100)) run
/--
info: no result at this input, since these can't hold together:
  guard 1: 8 ≤ a + b
  guard 3: 15·a + 20·b ≤ 100
with money = 120: hours: exactly 1 less is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 money := 120, hours, shift.replyAny (Request.any (shift.input 8 100)) run

/-! **A larger first change can make the second one larger.** With a lid of 1 the size has to grow by 1 from 12, and with a lid of 4 by 4. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 7
  guard 1: 7 ≤ 6·x
with lid = 1: size: exactly 1 more is enough (13); exactly 5 less is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 lid := 1, size, crates.replyAny (Request.any (crates.input 12 5)) run
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 7
  guard 1: 7 ≤ 6·x
with lid = 4: size: exactly 4 more is enough (16); exactly 2 less is enough (10)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 lid := 4, size, crates.replyAny (Request.any (crates.input 12 5)) run
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 7
  guard 1: 7 ≤ 6·x
with lid = 0: no change of size is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 lid := 0, size, crates.replyAny (Request.any (crates.input 12 5)) run

/-! **The same name twice**, a name that isn't there, and the name of a sum. -/
/-- error: #logic_neg_find: the second input has to be another one -/
#guard_msgs in
#logic_m183 right := 6, right, seesaw.replyAny (Request.any (seesaw.input 7 7)) run
/-- error: #logic_neg_find: `rihgt` isn't an input of this query. Its inputs are left, right. -/
#guard_msgs in
#logic_m183 rihgt := 6, left, seesaw.replyAny (Request.any (seesaw.input 7 7)) run
/-- error: #logic_neg_find: `sum` isn't an input of this query. Its inputs are left, right. -/
#guard_msgs in
#logic_m183 sum := 6, right, seesaw.replyAny (Request.any (seesaw.input 7 7)) run

/-! Nothing is said about a change where today's request has a result, where a value is asked for, and where the query isn't read. -/
/--
info: has a result: 12, with x = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 lid := 1, size, crates.replyAny (Request.any (crates.input 12 0)) run
/--
info: this value is excluded, since these can't hold together:
  guard 5: 8 ≤ aMon + bMon
  guard 6: 4 ≤ aTue + bTue
  the requested value: aMon + aTue + bMon + bTue ≤ 11
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 needMon := 7, budget, shared.reply (Request.value (shared.input 8 13 5) (.ofNat 11)) run
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: x ≤ 0
  guard 2: 5 ≤ x
alternative 2 of 2, since these can't hold together:
  guard 2: 5 ≤ x
  guard 3: x ≤ 3
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 2: number 1 is 0
  alternative 2 of 2: number 1 is a successor
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m183 lo := 4, lo, partly.replyAny (Request.any (partly.input 5)) run

section Search

open Lean Meta Elab Command

/-- What the search and the kernel say about input `y` once `x` is `b`, with these limits. -/
def line (e : TermElabM Term) (x : Name) (b : Nat) (y : Name) (lim : M92Joint.Limits) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  let named (x : Name) := NegFind.Change.named a x
  match ← M183Seek.second a ⟨← named x, b⟩ (← named y) lim with
  | some s => logInfo (s.text (toString x) b (toString y))
  | none => logInfo "not read"

/-! **A second search that is stopped gives no number**, with one bit for each. The first change is still said. -/
/-- info: with needMon = 8: budget: whether another number helps is undecided, since the fast search reached one of its own limits -/
#guard_msgs in
run_elab line `(shared.replyAny (Request.any (shared.input 7 10 5)) run) `needMon 8 `budget { NegFind.limits with caps := { table := 1, rounds := 1, final := 1 } }

/-! **Written again by hand**, with 3 of `each`: the installed command says the same number. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 2·x ≤ 0
  guard 2: 4 ≤ x
most: exactly 8 more is enough (14)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := most) twice.replyAny (Request.any (twice.input 3 6 7)) run

end Search

/-! ## What the answer means -/

local notation "seesaw!" => seesaw.negQuery.body
/-- Left 7 and right 7. The last input comes first. -/
def today : Nums [.nat, .nat] := .cons (some 7) (.cons (some 7) .nil)
/-- The first change: 4 for `right`, which is input 0. The second is about `left`, input 1. -/
def four : Given := ⟨0, 4⟩

/-- **By hand**: with 4 for `right`, neither 6 nor 7 will do for `left`. The rows are `x + left ≤ 6` and `4 ≤ 2x + 3`, and then the range: `left ≤ 7` (row 2) and `6 ≤ left` (row 3). So `1 ≤ x`, and then `left ≤ 5`. -/
def beneath : Derivation := ⟨[⟨.div 2 (.row 1), ([-1, 0], 1)⟩, ⟨.sum [(1, .row 0), (1, .line 0), (1, .row 3)], ([0, 0], 1)⟩], .line 1⟩
theorem rows : M171Change.openRows (NegFind.Change.putN today 0 4) seesaw! 1 = some (2, [⟨1, [1, 1], -6⟩, ⟨2, [-2, 0], 1⟩]) := rfl
theorem five : given? today seesaw! four 1 .atMost (.upTo 5 beneath (some [1])) = .ok (.exactly 5) := rfl

noncomputable abbrev here : Env [.nat, .nat] := Inp.env (seesaw.input 7 7)
theorem reads : Reads here today := Reads.number (Reads.number (ρ := .nil) (ns := .nil) (fun x => nomatch x) 7) 7

theorem reading : NegFind.Reading (seesaw.input 7 7) (.any : M33First.Ask .nat) today none := ⟨reads, rfl⟩

/-- **What it says**, about the query itself, once `right` is 4: 5 has a result, and neither 6 nor 7 has one. -/
theorem five_means : four.Means here seesaw! 1 .atMost (.exactly 5) := given_ok reads five

/-- **The other order is another question.** With 5 for `left` first, `right` may be 5 and needn't go down to 4. -/
theorem other_order : Given.At ⟨1, 5⟩ here seesaw! 0 5 := shows_ok (us := [1]) reading rfl

/-- **Written again**, with 4 for `right`, the request gets the same answer from step M171's check. -/
theorem again : M171Change.answer? (.cons (some 4) (.cons (some 7) .nil)) seesaw! 1 .atMost (.upTo 5 beneath (some [1])) = .ok (.exactly 5) := (reentered (NegFind.Change.reads_put reads 0 4) five).1

/-- The rows for the pair are the same whichever input was opened, here with 4 and 5. -/
theorem both_orders : ((M171Change.openRows (NegFind.Change.putN today 0 4) seesaw! 1).map fun s => (s.1 - 1, s.2.map (M171Change.fixCon (s.1 - 1) 5))) =
    (M171Change.openRows (NegFind.Change.putN today 1 5) seesaw! 0).map fun s => (s.1 - 1, s.2.map (M171Change.fixCon (s.1 - 1) 4)) := either_first (by decide) 5 4

/-! ## Two equal numbers at different positions

Both inputs are 7. A change is about a position, not about a number: the first change of `left` isn't one of `right`. -/
example : NegFind.Change.putN today 0 4 = .cons (some 4) (.cons (some 7) .nil) ∧ NegFind.Change.putN today 1 4 = .cons (some 7) (.cons (some 4) .nil) := ⟨rfl, rfl⟩

/-! ## An input that cancels out -/

/-- Extra 2, lo 7 and hi 4. `extra` is input 2, and it is in both names. -/
def slack : Nums [.nat, .nat, .nat] := .cons (some 4) (.cons (some 7) (.cons (some 2) .nil))
theorem extra_idle : idle slack cancels.negQuery.body 2 = true := rfl
/-- Every number for `extra` gives the same rows, so none of them changes what the others need. -/
theorem extra_first (m b : Nat) : M163Any.anyRows (NegFind.Change.putN slack 2 m) cancels.negQuery.body = M163Any.anyRows (NegFind.Change.putN slack 2 b) cancels.negQuery.body := idle_first extra_idle m b
/-- `hi` doesn't cancel out, and neither does an input that is used twice. -/
theorem others : idle slack cancels.negQuery.body 0 = false ∧ idle (.cons (some 7) (.cons (some 6) (.cons (some 1) .nil))) twice.negQuery.body 2 = false := ⟨rfl, rfl⟩

/-! ## What is refused -/

/-- The same input twice, an input that isn't there, the other direction, another number, and evidence for another first change. -/
theorem refused : given? today seesaw! ⟨1, 4⟩ 1 .atMost (.upTo 5 beneath (some [1])) = .error .first ∧ given? today seesaw! ⟨2, 4⟩ 1 .atMost (.upTo 5 beneath (some [1])) = .error .first ∧
    given? today seesaw! four 1 .atLeast (.upTo 5 beneath (some [1])) = .error (.second .direction) ∧ (given? today seesaw! four 1 .atMost (.upTo 4 beneath (some [1]))).toOption = none ∧
    (given? today seesaw! ⟨0, 7⟩ 1 .atMost (.upTo 5 beneath (some [1]))).toOption = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Nothing is said where the first change is enough**: with 4 for `left` today's 7 has a result, so evidence against it can't be true. -/
theorem enough : Given.At ⟨1, 4⟩ here seesaw! 0 7 := shows_ok (us := [2]) reading rfl

/-- **The first unmet obligation** outside of these queries: a guard on an unknown bound inside a name isn't read, so there are no rows. -/
theorem unread : M171Change.openRows (.cons (some 5) .nil) partly.negQuery.body 0 = none := rfl

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M183Named.given_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms given_reading
/-- info: 'Cleap.Bridge.M183Named.reentered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reentered
/-- info: 'Cleap.Bridge.M183Named.either_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms either_first
/-- info: 'Cleap.Bridge.M183Named.idle_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms idle_first
/-- info: 'Cleap.Bridge.M183Named.shows_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shows_ok
/-- info: 'Cleap.Tests.M183Tests.five_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms five_means

end Cleap.Tests.M183Tests
