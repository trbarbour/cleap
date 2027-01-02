import Cleap.Bridge.M171Client
import Cleap.Bridge.M172Client
import Cleap.Bridge.M180Client
import Cleap.Bridge.M183Client
import Cleap.Bridge.M192Client

/-!
# Cleap.Tests.M192Tests: two readers for the second change, and one answer (step M192)

doc/TASK-LEAN-AFTER-1440.md M192; doc/reports/REPORT-M192.md. The replies are computed again in each build. `scripts/m192` has many more, judged without Lean.
-/

open Cleap.Source (Env)
open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M192Client Cleap.Bridge.M192First
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M172Fixed (Given)

namespace Cleap.Tests.M192Tests

/-! ## Replies

**A sum named like an input.** `size` in the request is the input, 4, and not the sum. The two other queries say the same: `clear` names its sum otherwise, and `flat` has no name and is read by step M172's reader. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: x + 1 ≤ 0
with size = 4: lid: exactly 2 more is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 size := 4, lid, shadow.replyAny (Request.any (shadow.input 6 5)) M171Client.run
/--
info: no result at this input, since these can't hold together:
  guard 1: x + 1 ≤ 0
with size = 4: lid: exactly 2 more is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 size := 4, lid, clear.replyAny (Request.any (clear.input 6 5)) M171Client.run
/--
info: no result at this input, since these can't hold together:
  guard 1: x + 1 ≤ 0
with size = 4: lid: exactly 2 more is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 size := 4, lid, flat.replyAny (Request.any (flat.input 6 5)) M171Client.run

/-! The input is also what is meant where `size` is the second name. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: x + 1 ≤ 0
with lid = 7: size: exactly 2 less is enough (4)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 lid := 7, size, shadow.replyAny (Request.any (shadow.input 6 5)) M171Client.run
/--
info: no result at this input, since these can't hold together:
  guard 1: x + 1 ≤ 0
with size = 1: no change of lid is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 size := 1, lid, shadow.replyAny (Request.any (shadow.input 6 5)) M171Client.run

/-! **Written again** with 4 for `size`: the installed command says the same number. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: x ≤ 1
  guard 2: 3 ≤ x
lid: exactly 2 more is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := lid) shadow.replyAny (Request.any (shadow.input 4 5)) M171Client.run

/-! **A query with a choice isn't read, and nothing was searched.** -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 4, since these can't hold together:
  guard 2: 9 ≤ 2·a
  guard 3: 3·a ≤ 3
alternative 2 of 4, since these can't hold together:
  guard 2: 9 ≤ 2·a
  guard 3: 3·a ≤ 3
alternative 3 of 4, since these can't hold together:
  guard 2: 9 ≤ 2·b
  guard 3: a + 2·b ≤ 3
alternative 4 of 4, since these can't hold together:
  guard 2: 9 ≤ 2·b
  guard 3: a + 2·b ≤ 3
hi: how it has to change isn't read for a query with a choice. Nothing was searched
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 lo := 7, hi, M180Client.pairUp.replyAny (Request.any (M180Client.pairUp.input 9 3)) M171Client.run

/-! Nothing is said where there is a result today, where a value is asked for, and where the query isn't only guards and sums. -/
/--
info: has a result: 3, with x = 3
lid: no change is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 size := 1, lid, flat.replyAny (Request.any (flat.input 2 5)) M171Client.run
/--
info: this value is excluded, since these can't hold together:
  guard 1: x + 1 ≤ 0
lid: how it has to change is only said for a request for any result (`Request.any`)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 size := 4, lid, flat.reply (Request.value (flat.input 6 5) (.ofNat 3)) M171Client.run
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: x + 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: unknown 2 + 1 ≤ x
  guard 2: x + 1 ≤ 0
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 2: number 1 is 0
  alternative 2 of 2: number 1 is a successor
lid: how it has to change isn't read for this query, which isn't only guards and sums. Nothing was searched
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m192 size := 4, lid, cased.replyAny (Request.any (cased.input 6 5)) M171Client.run

/-! The same input twice, and a sum's own name. -/
/-- error: #logic_neg_find: the second input has to be another one -/
#guard_msgs in
#logic_m192 size := 4, size, shadow.replyAny (Request.any (shadow.input 6 5)) M171Client.run
/-- error: #logic_neg_find: `all` isn't an input of this query. Its inputs are size, lid. -/
#guard_msgs in
#logic_m192 all := 4, lid, clear.replyAny (Request.any (clear.input 6 5)) M171Client.run

section Search

open Lean Meta Elab Command

/-- Which reader was used, or why none was, and the words. -/
def line (e : TermElabM Term) (x : Name) (b : Nat) (y : Name) (lim : M92Joint.Limits) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  let named (x : Name) := NegFind.Change.named a x
  let o ← M192Seek.second a ⟨← named x, b⟩ (← named y) lim
  let by_ := match o with
    | .read r _ => s!"{repr r}"
    | .unsupported u => s!"{repr u}"
  logInfo s!"{by_}\n{o.text (toString x) b (toString y)}"

/-- One bit for each number. -/
def narrow : M92Joint.Limits := { NegFind.limits with caps := { table := 1, rounds := 1, final := 1 } }

/-! **Which reader it was.** Neither reply says it, since the answer doesn't depend on it. -/
/--
info: Cleap.Bridge.M192First.Reader.plain
with size = 4: lid: exactly 2 more is enough (7)
-/
#guard_msgs in
run_elab line `(flat.replyAny (Request.any (flat.input 6 5)) M171Client.run) `size 4 `lid NegFind.commandLimits
/--
info: Cleap.Bridge.M192First.Reader.named
with size = 4: lid: exactly 2 more is enough (7)
-/
#guard_msgs in
run_elab line `(shadow.replyAny (Request.any (shadow.input 6 5)) M171Client.run) `size 4 `lid NegFind.commandLimits

/-! **A search that stops is another thing than a query that isn't read.** With one bit for each number both searches stop, and the reader stays the same. The two others aren't read with any limits. -/
/--
info: Cleap.Bridge.M192First.Reader.plain
with size = 4: lid: whether another number helps is undecided, since the fast search reached one of its own limits
-/
#guard_msgs in
run_elab line `(flat.replyAny (Request.any (flat.input 6 5)) M171Client.run) `size 4 `lid narrow
/--
info: Cleap.Bridge.M192First.Reader.named
with size = 4: lid: whether another number helps is undecided, since the fast search reached one of its own limits
-/
#guard_msgs in
run_elab line `(shadow.replyAny (Request.any (shadow.input 6 5)) M171Client.run) `size 4 `lid narrow
/--
info: Cleap.Bridge.M192Seek.Unsupported.choice
hi: how it has to change isn't read for a query with a choice. Nothing was searched
-/
#guard_msgs in
run_elab line `(M180Client.pairUp.replyAny (Request.any (M180Client.pairUp.input 9 3)) M171Client.run) `lo 7 `hi narrow
/--
info: Cleap.Bridge.M192Seek.Unsupported.form
lid: how it has to change isn't read for this query, which isn't only guards and sums. Nothing was searched
-/
#guard_msgs in
run_elab line `(cased.replyAny (Request.any (cased.input 6 5)) M171Client.run) `size 4 `lid NegFind.commandLimits

end Search

/-! ## What the answer means -/

/-- Size 6 and lid 5. The last input comes first. -/
def today : Nums [.nat, .nat] := .cons (some 5) (.cons (some 6) .nil)
/-- The first change: 4 for `size`, which is input 1. The second is about `lid`, input 0. -/
def four : Given := ⟨1, 4⟩

noncomputable abbrev here : Env [.nat, .nat] := Inp.env (flat.input 6 5)
theorem reads : Reads here today := Reads.number (Reads.number (ρ := .nil) (ns := .nil) (fun x => nomatch x) 6) 5

/-- **By hand**: with 4 for `size`, 6 isn't enough for `lid`. The rows are `x + 4 ≤ lid` and `3 ≤ x`, then the range `lid ≤ 6` (row 3). Their sum is `7 ≤ 6`. -/
def beneath : Derivation := ⟨[⟨.sum [(1, .row 0), (1, .row 1), (1, .row 3)], ([0, 0], 1)⟩], .line 0⟩
/-- The same with a line that adds nothing: other evidence for the same answer. -/
def longer : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 3)], ([-1, 1], -3)⟩, ⟨.sum [(1, .line 0), (1, .row 0)], ([0, 0], 1)⟩], .line 1⟩

theorem seven_plain : first? .plain today flat.negQuery.body four 0 .atLeast (.upTo 7 beneath (some [3])) = some (.exactly 7) := rfl
theorem seven_named : first? .named today flat.negQuery.body four 0 .atLeast (.upTo 7 longer (some [3])) = some (.exactly 7) := rfl
/-- **The named sum**, by the same steps. -/
theorem seven_shadow : first? .named today shadow.negQuery.body four 0 .atLeast (.upTo 7 beneath (some [3])) = some (.exactly 7) := rfl

/-- **What it says**, about the query itself: 7 has a result for `lid` once `size` is 4, and neither 5 nor 6 has one. -/
theorem seven_means : four.Means here flat.negQuery.body 0 .atLeast (.exactly 7) := first_ok reads seven_plain
theorem shadow_means : four.Means here shadow.negQuery.body 0 .atLeast (.exactly 7) := first_ok reads seven_shadow

/-- **Whatever else a reader accepts for this question agrees with 7.** -/
theorem only_seven (r : Reader) (f : M167Repair.Found) {a : M167Repair.Answer} (h : first? r today flat.negQuery.body four 0 .atLeast f = some a) : Agree .atLeast (.exactly 7) a :=
  one_answer seven_means.2.2 (first_ok reads h).2.2
/-- So a complete one is 7. -/
example (r : Reader) (f : M167Repair.Found) {a : M167Repair.Answer} (h : first? r today flat.negQuery.body four 0 .atLeast f = some a) (c : Complete a) : a = .exactly 7 :=
  ((only_seven r f h).eq trivial c).symm

/-- **Agreement isn't always equality.** A bound of 6 agrees with 7, and one of 8 doesn't. For less, it is the other way round. -/
example : Agree .atLeast (.atLeast 6) (.exactly 7) ∧ ¬ Agree .atLeast (.atLeast 8) (.exactly 7) ∧ ¬ Agree .atLeast .never (.exactly 7) ∧ Agree .atMost (.atLeast 8) (.exactly 7) :=
  ⟨(by decide : 6 ≤ 7), (by decide : ¬ 8 ≤ 7), fun h => h, (by decide : 7 ≤ 8)⟩
/-- And a stopped search of the quick reader gives such a bound. -/
theorem bound : first? .plain today flat.negQuery.body four 0 .atLeast (.upTo 7 beneath none) = some (.atLeast 7) := rfl

/-- **Written again**, with 4 for `size`: any answer of the installed command agrees with 7. -/
theorem again {ρ' : Env [.nat, .nat]} (h : Reads ρ' (NegFind.Change.putN today 1 4)) {f : M167Repair.Found} {b : M167Repair.Answer}
    (hb : M171Change.answer? (NegFind.Change.putN today 1 4) shadow.negQuery.body 0 .atLeast f = .ok b) : Agree .atLeast (.exactly 7) b := written_again h seven_shadow hb

/-! ## What is refused -/

/-- **The quick reader doesn't read a name**, and says nothing then. The same evidence is right for the other one. -/
theorem quick_refuses : first? .plain today shadow.negQuery.body four 0 .atLeast (.upTo 7 beneath (some [3])) = none ∧ AnyWitness.sumBody shadow.negQuery.body = false ∧ AnyWitness.sumBody flat.negQuery.body = true := ⟨rfl, rfl, rfl⟩
/-- Another number, the other direction, another first change, and the same input twice, for either reader. -/
theorem refused : ∀ r, first? r today flat.negQuery.body four 0 .atLeast (.upTo 8 beneath (some [3])) = none ∧ first? r today flat.negQuery.body four 0 .atMost (.upTo 7 beneath (some [3])) = none ∧
    first? r today flat.negQuery.body ⟨1, 3⟩ 0 .atLeast (.upTo 7 beneath (some [3])) = none ∧ first? r today flat.negQuery.body ⟨0, 4⟩ 0 .atLeast (.upTo 7 beneath (some [3])) = none
  | .plain => ⟨rfl, rfl, rfl, rfl⟩
  | .named => ⟨rfl, rfl, rfl, rfl⟩
/-- A case on an unknown has no rows. -/
theorem unread : M171Change.openRows today cased.negQuery.body 0 = none := rfl

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M192First.readers_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms readers_agree
/-- info: 'Cleap.Bridge.M192First.not_enough' depends on axioms: [propext] -/
#guard_msgs in
#print axioms not_enough
/-- info: 'Cleap.Bridge.M192First.first_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms first_ok
/-- info: 'Cleap.Bridge.M192First.first_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms first_again
/-- info: 'Cleap.Bridge.M192First.written_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms written_again
/-- info: 'Cleap.Tests.M192Tests.only_seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms only_seven

end Cleap.Tests.M192Tests
