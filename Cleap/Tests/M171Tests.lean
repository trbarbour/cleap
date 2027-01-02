import Cleap.Bridge.M171Client
import Cleap.Tests.M163Tests

/-!
# Cleap.Tests.M171Tests: how an input has to change where the query names its sums (step M171)

doc/TASK-LEAN-AFTER-1314.md M171; doc/reports/REPORT-M171.md. The replies are computed again in each build. `scripts/m171` has many more, judged without Lean.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M171Client Cleap.Bridge.M171Change
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M163Any (anyRows)
open Cleap.Bridge.NegFind.Change (putN)
open Cleap.Tests.M163Tests

namespace Cleap.Tests.M171Tests

/-! ## Replies -/

/-! The total is a name that three guards use. -/
/--
info: no result at this input, since these can't hold together:
  guard 5: 7 ≤ aMon + bMon
  guard 6: 4 ≤ aTue + bTue
  guard 7: aMon + aTue + bMon + bTue ≤ 10
budget: exactly 1 more is enough (11)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := budget) shared.replyAny (Request.any (shared.input 7 10 5)) run

/-! Crates of six: a larger and a smaller number. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 8
  guard 1: 8 ≤ 6·x
size: exactly 4 more is enough (12); exactly 2 less is enough (6)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) crates.replyAny (Request.any (crates.input 8)) run

/--
info: no result at this input, since these can't hold together:
  guard 1: 2·x ≤ 2·y + 1
  guard 1: 2·y + 1 ≤ 2·x
extra: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := extra) odd.replyAny (Request.any (odd.input 8)) run

/-! Where nothing is said about a change: there is a result. A requested value is kept, and has a line of its own (step M188A). Last, a query with a `match`: step M171's search doesn't read it, and the command does since step M226A, by its two cases. -/
/--
info: has a result: 36, with x = 3
size: no change is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) crates.replyAny (Request.any (crates.input 18)) run
/--
info: this value is excluded, since these can't hold together:
  guard 5: 8 ≤ aMon + bMon
  guard 6: 4 ≤ aTue + bTue
  the requested value: aMon + aTue + bMon + bTue ≤ 11
needMon, for the result 11: exactly 1 less is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := needMon) direct.reply (Request.value (direct.input 8) (.ofNat 11)) run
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
lo: exactly 2 less is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := lo) partly.replyAny (Request.any (partly.input 5)) run

section Search

open Lean Meta Elab Command

/-- What the search and the kernel say about input `x`, and the number of searches upwards and downwards. -/
def line (e : TermElabM Term) (x : Name) (lim : M92Joint.Limits := NegFind.commandLimits) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  match ← M171Seek.change a (← NegFind.Change.named a x) lim with
  | some (c, n) => logInfo s!"{c.text (toString x)}. Searches: {n}"
  | none => logInfo "not read"

/-! Step M163's query with a sum named between two unknowns. -/
/-- info: hi: exactly 1 more is enough (6). Searches: (2, 1) -/
#guard_msgs in run_elab line `(bounded.replyAny (Request.any (bounded.input 3 5)) runB) `hi
/-- info: lo: exactly 1 less is enough (2). Searches: (1, 3) -/
#guard_msgs in run_elab line `(bounded.replyAny (Request.any (bounded.input 3 5)) runB) `lo
/-- info: not read -/
#guard_msgs in run_elab line `(partly.replyAny (Request.any (partly.input 5)) run) `lo

/-! **A stopped search gives no number**, with one bit for each. -/
/-- info: budget: whether another number helps is undecided, since the fast search reached one of its own limits. Searches: (2, 2) -/
#guard_msgs in run_elab line `(shared.replyAny (Request.any (shared.input 7 10 5)) run) `budget { NegFind.limits with caps := { table := 1, rounds := 1, final := 1 } }

end Search

/-! ## The rows of the crates -/

local notation "crates!" => crates.negQuery.body
def at8 : Nums [.nat] := .cons (some 8) .nil

/-- `6x = size`, `x ≤ 3`, `1 ≤ x` and `2 · size = 12x`, with `size` open: it is the last unknown. **The number 8 isn't in them.** -/
theorem crate_rows : openRows at8 crates! 0 = some (2, [⟨1, [6, -1], 0⟩, ⟨1, [-6, 1], 0⟩, ⟨2, [1, 0], -3⟩, ⟨3, [-1, 0], 1⟩, ⟨4, [-12, 2], 0⟩, ⟨4, [12, -2], 0⟩]) := by decide +kernel

/-- **The rows that the command reads today, for every size**, are these with the number put in. -/
theorem crate_put (m : Nat) : anyRows (.cons (some m) .nil) crates! = some (1, [⟨1, [6], 0 + -1 * m⟩, ⟨1, [-6], 0 + 1 * m⟩, ⟨2, [1], -3 + 0 * m⟩, ⟨3, [-1], 1 + 0 * m⟩, ⟨4, [-12], 0 + 2 * m⟩, ⟨4, [12], 0 + -2 * m⟩]) := by
  have := openRows_put (ns := at8) (e := crates!) (i := 0) m
  rwa [crate_rows] at this

/-- **By hand**: from 8 to 11 no size will do. Row 6 is `8 ≤ size`, row 7 is `size ≤ 11`. So `8 ≤ 6x`, which makes `2 ≤ x`, and `6x ≤ 11`, which makes `x ≤ 1`. -/
def between : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 6)], ([-6, 0], 8)⟩, ⟨.div 6 (.line 0), ([-1, 0], 2)⟩, ⟨.sum [(1, .row 0), (1, .row 7)], ([6, 0], -11)⟩, ⟨.div 6 (.line 2), ([1, 0], -1)⟩,
  ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0], 1)⟩], .line 4⟩

theorem twelve : answer? at8 crates! 0 .atLeast (.upTo 12 between (some [2])) = .ok (.exactly 12) := rfl

/-- What that says: with 12 there is a result, and any size from 8 on that has one is at least 12. -/
theorem twelve_means : (∃ v, Total v ∧ Derives (put (Inp.env (crates.input 8)) 0 12) crates! v) ∧
    ∀ m, 8 ≤ m → (∃ v, Total v ∧ Derives (put (Inp.env (crates.input 8)) 0 m) crates! v) → 12 ≤ m :=
  have h := answer_ok (ρ := Inp.env (crates.input 8)) (M50Numbers.Reads.number (ρ := .nil) (ns := .nil) (fun x => nomatch x) 8) twelve
  ⟨h.2.1.2, fun m hm hv => h.2.2 m ⟨hm, hv⟩⟩

/-! ## What is withheld -/

/-- **Without a plan, or with a wrong one, the answer isn't "exactly".** -/
theorem no_plan : answer? at8 crates! 0 .atLeast (.upTo 12 between none) = .ok (.atLeast 12) ∧ answer? at8 crates! 0 .atLeast (.upTo 12 between (some [1])) = .ok (.atLeast 12) ∧
    answer? at8 crates! 0 .atLeast (.upTo 12 between (some [])) = .ok (.atLeast 12) := ⟨rfl, rfl, rfl⟩

/-- **A number too far is refused**, although 18 has a result: the evidence doesn't reach up to it. It also doesn't prove that no number helps. -/
theorem too_far : (answer? at8 crates! 0 .atLeast (.upTo 18 between (some [3]))).toOption = none ∧ (answer? at8 crates! 0 .atLeast (.never between)).toOption = none := by decide +kernel

/-- Today's number, a number in the other direction, and an input that isn't there or whose number isn't known. -/
theorem outside : answer? at8 crates! 0 .atLeast (.upTo 8 between (some [2])) = .error .direction ∧ answer? at8 crates! 0 .atMost (.upTo 12 between (some [2])) = .error .direction ∧
    answer? at8 crates! 1 .atLeast (.upTo 12 between (some [2])) = .error .input ∧ answer? (.cons none .nil) crates! 0 .atLeast (.upTo 12 between (some [2])) = .error .input := ⟨rfl, rfl, rfl, rfl⟩

/-- **A query that isn't read as a whole has no answer**, whatever is proposed for it. -/
theorem nothing_partly (m : Nat) (side : M98Source.Side) (f : M167Repair.Found) : answer? (.cons (some m) .nil) partly.negQuery.body 0 side f = .error .unread := by
  have h : openRows (.cons (some m) .nil) partly.negQuery.body 0 = none := rfl
  unfold answer?
  rw [h]; rfl

/-! ## The first unknown put in, on a query where a name has an input in it -/

/-- `s = x + p`, `t = s + s`, `t ≤ q + 3` and `t = 7 + x`, with result `t`. The inputs are `q` and `p`. -/
def inside : Tm [.nat, .nat] .nat :=
  .let_ .free (.let_ (.recNat (.var .here) (.var (.there (.there .here))) (.succ (.var .here))) (.let_ (.recNat (.var .here) (.var .here) (.succ (.var .here)))
    (.guard (.atom .le [(1, .here), (-1, .there (.there (.there .here)))] (-3)) (.guard (.atom .eq [(1, .here), (-1, .there (.there .here))] (-7)) (.var .here)))))

-- Both ways to the rows, for each of the two inputs and 11 numbers.
#guard (List.range 11).all fun m => [0, 1].all fun i =>
  let ns : Nums [.nat, .nat] := .cons (some 4) (.cons (some 5) .nil)
  let rows := anyRows (putN ns i m) inside
  rows.isSome && rows = (openRows ns inside i).map fun s => (s.1 - 1, s.2.map (fixCon (s.1 - 1) m))

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M171Change.plan_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms plan_fix
/-- info: 'Cleap.Bridge.M171Change.openRows_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms openRows_iff
/-- info: 'Cleap.Bridge.M171Change.answer_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms answer_reading
/-- info: 'Cleap.Tests.M171Tests.twelve_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twelve_means

end Cleap.Tests.M171Tests
