import Cleap.Bridge.REP223Two
import Cleap.Tests.REP201Queries
import Cleap.Tests.REP223Queries

/-!
# Cleap.Tests.REP223Client: counts with two unknown numbers (step REP223)

doc/TASK-LEAN-AFTER-1702.md, "REP223"; `Cleap/Bridge/REP223Two.lean`; doc/reports/REPORT-REP223.md. The texts of the calls come from the
definition `callingDeep`, by the reader of step REP200. The clients' labels and their body are written by hand, and **`two_call`**, `one_call` and
`four_call` prove that the generated queries are these programs.

1. **`two_exact`**, `one_exact`, `four_exact`: one search for all pairs of numbers from 0 to 2, and nothing is missing.
   `own_draw`: the same for a body that draws.
2. **`bounds`**: with any fuels and budget. `short`: each fuel one short. `enough`: what suffices for any two numbers.
3. **`product`**: with a bit for each call the counts are those of a product, in all 9 cases. With a shared bit none of them is.
4. `repeated`, **`left_open`**: positions and assignments. A path that left a number open counts for each of its values.
5. `same_label`, `own_bit`: labels that meet, and the counts are wrong.
-/

namespace Cleap.Tests.REP223Client

open Cleap.REP190 Cleap.REP223
open Cleap.REP201 (says fails cuts opens)
open Cleap.Tests.REP178Queries Cleap.Tests.REP223Queries
open Cleap.REP76 (isTest IsTest)
open KicsLean (ID Supply)

/-! ## The clients -/

/-- A call of `callingDeep`, with the text from the reader. -/
def deepCall (num label bit : Nat) : Call := ⟨fuels% callingDeep, num, label, fun _ => .inr bit⟩
/-- The body: the second answer if the first is `true`. -/
def both : REP190.Text false 0 2 := .test (.var 0) (.var 1) (.lit false)
def calls (a b : Call) : Fin 2 → Call | 0 => a | 1 => b

/-- **Two numbers and one bit**, one number for both calls, and two numbers with a bit for each. -/
def two : Client := ⟨[0, 1], [2], calls (deepCall 0 3 2) (deepCall 1 4 2), both, 5⟩
def one : Client := ⟨[0], [1], calls (deepCall 0 2 1) (deepCall 0 3 1), both, 4⟩
def four : Client := ⟨[0, 1], [2, 3], calls (deepCall 0 4 2) (deepCall 1 5 3), both, 6⟩

theorem two_apart : Client.Apart two := Client.apart_sound (by decide +kernel)
theorem one_apart : Client.Apart one := Client.apart_sound (by decide +kernel)
theorem four_apart : Client.Apart four := Client.apart_sound (by decide +kernel)

/-- The generated call is the program of the text. -/
theorem call_run (x l b k : Nat) : (callingDeep.L k (Supply.site l Supply.root) (KicsLean.NonDet.hole (Supply.idAt x Supply.root))
    (KicsLean.NonDet.hole (Supply.idAt b Supply.root))).toRef = (deepCall x l b).run (fun j => (j, j)) k :=
  ((fuels_agreement% callingDeep) k _ (.hole (Supply.idAt x Supply.root)) fun _ => .hole (Supply.idAt b Supply.root)).trans
    (congrFun (congrFun (congrFun (REP210.spread_run _ k) _) _) _).symm

/-- A match on two calls, and the match on its answer. -/
theorem both_run (a b : Call) {nums bits : List Nat} {start : Nat} (n : Nat) :
    REP31.test .true .false n (REP31.test (b.run (fun j => (j, j)) n) .false n (a.run (fun j => (j, j)) n)) =
      Client.run ⟨nums, bits, calls a b, both, start⟩ (.all _ n) :=
  congrArg (REP31.test .true .false n) (REP190.Text.opened_const _ _ n _).symm

/-- **The generated queries are these programs**, at every fuel. -/
theorem two_call (n : Nat) : (twoDeep.L n Supply.root).toRef = two.run (.all _ n) := by
  show (twoDeep.M2.L n (fun _ => .false) (fun _ => .true) (twoDeep.M1.L n (fun _ => .false) (fun _ => _) _)).toRef = _
  rw [(isTest twoDeep.M2.G : IsTest twoDeep.M2.L), (isTest twoDeep.M1.G : IsTest twoDeep.M1.L), call_run, call_run]
  exact both_run _ _ n
theorem one_call (n : Nat) : (oneDeep.L n Supply.root).toRef = one.run (.all _ n) := by
  show (oneDeep.M2.L n (fun _ => .false) (fun _ => .true) (oneDeep.M1.L n (fun _ => .false) (fun _ => _) _)).toRef = _
  rw [(isTest oneDeep.M2.G : IsTest oneDeep.M2.L), (isTest oneDeep.M1.G : IsTest oneDeep.M1.L), call_run, call_run]
  exact both_run _ _ n
theorem four_call (n : Nat) : (fourApart.L n Supply.root).toRef = four.run (.all _ n) := by
  show (fourApart.M2.L n (fun _ => .false) (fun _ => .true) (fourApart.M1.L n (fun _ => .false) (fun _ => _) _)).toRef = _
  rw [(isTest fourApart.M2.G : IsTest fourApart.M2.L), (isTest fourApart.M1.G : IsTest fourApart.M1.L), call_run, call_run]
  exact both_run _ _ n

/-! ## Exact counts -/

/-- The assignments for `true` and for `false`, those that fail, those that are cut, and those that wait. -/
def counts (cs : List Case) (t : REP157.Bit) (budget : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (Case.massAll cs (says t budget true), Case.massAll cs (says t budget false), Case.massAll cs (fails t budget),
    Case.massAll cs (cuts t budget), Case.massAll cs (REP24.round t budget).2)

/-- All pairs of numbers from 0 to 2, and for one number the numbers. -/
abbrev nine : List (Nat × Nat) := Client.grid [0, 1, 2] [0, 1, 2]
abbrev three : List Case := [0, 1, 2].map fun d => one.case fun _ => d

theorem exact {c : Client} (h : Client.Apart c) (G : Fuels c.size) {i : Nat} {l : List (Nat × Nat)} {budget : Nat}
    (ho : Case.massAll (c.pairs i l) (opens (c.run G) budget) = 0) :
    (∀ v, Case.massAll (c.pairs i l) (says (c.run G) budget v) = Case.total (c.pairs i l) v) ∧
      Case.massAll (c.pairs i l) (fails (c.run G) budget) = Case.deadAll (c.pairs i l) :=
  Case.total_exact (Client.pairs_fine h) (Client.pairs_reads h G) ho

/-- **Two numbers**: 9 assignments for `true`, 28 for `false` and 61 failures, and these are all that there are. -/
theorem two_exact : counts (two.pairs 0 nine) (twoDeep.L 4 Supply.root).toRef 2000 = (9, 28, 61, 0, 0) ∧
    (∀ v, Case.massAll (two.pairs 0 nine) (says (twoDeep.L 4 Supply.root).toRef 2000 v) = Case.total (two.pairs 0 nine) v) ∧
    Case.massAll (two.pairs 0 nine) (fails (twoDeep.L 4 Supply.root).toRef 2000) = Case.deadAll (two.pairs 0 nine) := by
  rw [two_call]; exact ⟨by decide +kernel, exact two_apart _ (by decide +kernel)⟩

/-- **One number for both calls**: it has the counts of the pairs of equal numbers, and there are no other cases. Each call has draws of its own. -/
theorem one_exact : counts three (oneDeep.L 4 Supply.root).toRef 2000 = (3, 11, 28, 0, 0) ∧
    (∀ v, Case.massAll three (says (oneDeep.L 4 Supply.root).toRef 2000 v) = Case.total three v) ∧
    Case.massAll three (fails (oneDeep.L 4 Supply.root).toRef 2000) = Case.deadAll three ∧
    counts (two.pairs 0 [(0, 0), (1, 1), (2, 2)]) (twoDeep.L 4 Supply.root).toRef 2000 = (3, 11, 28, 0, 0) := by
  rw [one_call, two_call]
  have h := Case.total_exact (cs := three) (t := one.run (.all _ 4)) (budget := 2000)
    (fun b hb => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb; exact one_apart.fine _)
    (fun b hb => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb; exact Client.reads one_apart _) (by decide +kernel)
  exact ⟨by decide +kernel, h.1, h.2, by decide +kernel⟩

theorem four_exact : counts (four.pairs 0 nine) (fourApart.L 4 Supply.root).toRef 4000 = (9, 68, 119, 0, 0) ∧
    (∀ v, Case.massAll (four.pairs 0 nine) (says (fourApart.L 4 Supply.root).toRef 4000 v) = Case.total (four.pairs 0 nine) v) ∧
    Case.massAll (four.pairs 0 nine) (fails (fourApart.L 4 Supply.root).toRef 4000) = Case.deadAll (four.pairs 0 nine) := by
  rw [four_call]; exact ⟨by decide +kernel, exact four_apart _ (by decide +kernel)⟩

/-- **A body with a draw of its own**, written by hand: after `true` it draws its answer, at the label 5. -/
def drawing : Client := ⟨[0, 1], [2], calls (deepCall 0 3 2) (deepCall 1 4 2), .test (.var 0) .free (.var 1), 5⟩
theorem own_draw : counts (drawing.pairs 0 nine) (drawing.run (.all _ 4)) 2000 = (21, 53, 122, 0, 0) ∧
    (∀ v, Case.massAll (drawing.pairs 0 nine) (says (drawing.run (.all _ 4)) 2000 v) = Case.total (drawing.pairs 0 nine) v) :=
  ⟨by decide +kernel, (exact (Client.apart_sound (by decide +kernel)) _ (by decide +kernel)).1⟩

/-! ## The product -/

/-- What one call gives for a number: assignments for `true`, for `false`, and failures. This is step REP201's count. -/
def alone (d : Nat) : Nat × Nat × Nat :=
  let a : REP168.Ask 1 := ⟨(fuels% callingDeep : REP190.Rec 1).plain, 2, fun _ => .inr 1⟩
  (a.ways d true, a.ways d false, (a.dead d).mass)
/-- The body over two independent calls: the second counts only if the first is `true`, and else each of its assignments does. -/
def times (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let all := b.1 + b.2.1 + b.2.2
  (a.1 * b.1, a.2.1 * all + a.1 * b.2.1, a.2.2 * all + a.1 * b.2.2)
def ways (c : Case) : Nat × Nat × Nat := (c.ways true, c.ways false, c.dead)

/-- **With a bit for each call every case is a product.** All assignments are gone through, without a search. With a shared bit none of the 9 cases
is, since the second call sees the bit that the first one found. -/
theorem product : nine.map (fun p => ways (four.case (Client.pair 0 p.1 p.2))) = nine.map (fun p => times (alone p.1) (alone p.2)) ∧
    nine.countP (fun p => decide (ways (two.case (Client.pair 0 p.1 p.2)) = times (alone p.1) (alone p.2))) = 0 := by decide +kernel

/-! ## Each fuel short -/

/-- **The bounds for a list of pairs**, whichever fuel is short, and at every budget. -/
theorem bounds (G : Fuels two.size) (l : List (Nat × Nat)) (budget : Nat) (v : Bool) :
    (Case.massAll (two.pairs 0 l) (says (two.run G) budget v) ≤ Case.total (two.pairs 0 l) v ∧
      Case.total (two.pairs 0 l) v ≤ Case.massAll (two.pairs 0 l) (says (two.run G) budget v) +
        Case.massAll (two.pairs 0 l) (opens (two.run G) budget)) ∧
    Case.massAll (two.pairs 0 l) (fails (two.run G) budget) ≤ Case.deadAll (two.pairs 0 l) ∧
      Case.deadAll (two.pairs 0 l) ≤ Case.massAll (two.pairs 0 l) (fails (two.run G) budget) +
        Case.massAll (two.pairs 0 l) (opens (two.run G) budget) :=
  Case.total_between (Client.pairs_fine two_apart) (Client.pairs_reads two_apart G) v

/-- Fuels: constructors of the two numbers, matches in the two calls, the match of the body, and the last one. -/
def fuels (l₀ l₁ n₀ n₁ b k : Nat) : Fuels 2 :=
  ⟨fun | 0 => fun _ => (n₀, 0) | 1 => fun _ => (n₁, 0), fun | 0 => l₀ | 1 => l₁, (b, 0), k⟩

/-- **Each of the six fuels one short**, and then a small budget. The first row has what is needed. What is missing is cut or waits, and no
count is too large. -/
theorem short : [fuels 3 3 2 2 1 1, fuels 2 3 2 2 1 1, fuels 3 2 2 2 1 1, fuels 3 3 1 2 1 1, fuels 3 3 2 1 1 1, fuels 3 3 2 2 0 1,
      fuels 3 3 2 2 1 0].map (fun G => counts (two.pairs 0 nine) (two.run G) 2000) =
    [(9, 28, 61, 0, 0), (6, 28, 57, 7, 0), (6, 28, 61, 3, 0), (3, 28, 53, 14, 0), (3, 28, 61, 6, 0), (6, 21, 57, 14, 0),
      (6, 28, 61, 3, 0)] ∧ counts (two.pairs 0 nine) (two.run (fuels 3 3 2 2 1 1)) 20 = (3, 28, 52, 0, 15) := by decide +kernel

/-- **What is enough for two numbers**: one constructor more than each has, two units for the matches, and one for each of the others. -/
theorem enough {l₀ l₁ d e : Nat} (h₀ : d < l₀) (h₁ : e < l₁) (budget : Nat) :
    (two.case (Client.pair 0 d e)).mass (cuts (two.run (fuels l₀ l₁ 2 2 1 1)) budget) = 0 := by
  have deep : ∀ (F : Nat → Nat × Nat), (∀ j, F j = (2, 0)) → ∀ l d : Nat, d < l → REP210.Enough (fuels% callingDeep : REP190.Rec 1) F l d := by
    intro F hF l
    induction l with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ l ih => exact fun
      | 0, _ => by show _ ≤ (F l).1 ∧ _ ≤ (F l).2; rw [hF]; exact (by decide : 0 ≤ 2 ∧ 0 ≤ 0)
      | d + 1, h => ⟨by show _ ≤ (F l).1 ∧ _ ≤ (F l).2; rw [hF]; exact (by decide : 2 ≤ 2 ∧ 0 ≤ 0), ih d (Nat.lt_of_succ_lt_succ h)⟩
  have all : ∀ i : Fin 2, REP210.Enough (two.calls i).text ((fuels l₀ l₁ 2 2 1 1).matches' i) ((fuels l₀ l₁ 2 2 1 1).opened i)
      (Client.pair 0 d e (two.calls i).num) := fun | 0 => deep _ (fun _ => rfl) _ _ h₀ | 1 => deep _ (fun _ => rfl) _ _ h₁
  exact Client.cut_none (G := fuels l₀ l₁ 2 2 1 1) two_apart ⟨all, (by decide : 1 ≤ 1 ∧ 0 ≤ 0), Nat.succ_pos 0⟩ budget

/-! ## Positions and assignments -/

/-- **Positions are counted.** `(1, 1)` stands twice and counts twice, and its path has two equal tags. -/
theorem repeated : counts (two.pairs 0 [(1, 1), (1, 1), (0, 2)]) (two.run (.all _ 4)) 2000 = (3, 8, 13, 0, 0) ∧
    counts (two.pairs 0 [(1, 1), (0, 2)]) (two.run (.all _ 4)) 2000 = (2, 6, 8, 0, 0) ∧
    (says (two.run (.all _ 4)) 2000 true).map (fun D => (Case.tags (two.pairs 0 [(1, 1), (1, 1), (0, 2)]) D).length) = [0, 0, 0, 0, 2, 1, 0, 0, 0] := by
  decide +kernel

/-- **A path can leave a number open.** The list has no repetition. The paths for `true` found both numbers, and each has one tag. The two paths
for `false` didn't look at the second number. One of them didn't finish the first one either. They have 3 and 6 tags, which are all different, and
each tag has the draws of its own case. -/
theorem left_open : (says (two.run (.all _ 4)) 2000 true).map (fun D => (Case.tags (two.pairs 0 nine) D).length) = [1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    (says (two.run (.all _ 4)) 2000 false).map (fun D => (Case.tags (two.pairs 0 nine) D).map fun t => (t.1, t.2.length)) =
      [[([1, 0], 2), ([1, 1], 3), ([1, 2], 4), ([2, 0], 3), ([2, 1], 4), ([2, 2], 5)], [([0, 0], 1), ([0, 1], 2), ([0, 2], 3)]] ∧
    (says (two.run (.all _ 4)) 2000 false).map (fun D => (two.pairs 0 nine).map (·.weight D)) =
      [[0, 0, 0, 1, 2, 4, 2, 4, 8], [1, 2, 4, 0, 0, 0, 0, 0, 0]] := by decide +kernel

/-! ## Labels that meet -/

/-- **Both calls at one label**: they get the same draws, and each is counted twice. -/
def same_label : Client := ⟨[0, 1], [2], calls (deepCall 0 3 2) (deepCall 1 3 2), both, 4⟩
/-- **The second number's own unknown as a bit.** -/
def own_bit : Client := ⟨[0, 1], [1], calls (deepCall 0 3 1) (deepCall 1 4 1), both, 5⟩

theorem labels_wrong : (same_label.apart, own_bit.apart) = (false, false) ∧
    counts (same_label.pairs 0 nine) (same_label.run (.all _ 4)) 2000 = (9, 19, 32, 0, 0) ∧
    (Case.total (same_label.pairs 0 nine) true, Case.total (same_label.pairs 0 nine) false, Case.deadAll (same_label.pairs 0 nine)) = (15, 28, 55) ∧
    counts (own_bit.pairs 0 nine) (own_bit.run (.all _ 4)) 2000 = (0, 28, 70, 0, 0) ∧
    (Case.total (own_bit.pairs 0 nine) true, Case.total (own_bit.pairs 0 nine) false, Case.deadAll (own_bit.pairs 0 nine)) = (9, 28, 61) := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP223.Case.sat_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP223.Case.sat_iff
/-- info: 'Cleap.REP223.Case.answers_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP223.Case.answers_between
/-- info: 'Cleap.REP223.Case.total_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP223.Case.total_between
/-- info: 'Cleap.REP223.Case.total_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP223.Case.total_exact
/-- info: 'Cleap.REP223.Case.one_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP223.Case.one_tag
/-- info: 'Cleap.REP223.Client.Apart.fine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP223.Client.Apart.fine
/-- info: 'Cleap.REP223.Client.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP223.Client.reads
/-- info: 'Cleap.REP223.Client.cut_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP223.Client.cut_none
/-- info: 'Cleap.Tests.REP223Client.two_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_call
/-- info: 'Cleap.Tests.REP223Client.one_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_call
/-- info: 'Cleap.Tests.REP223Client.four_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_call
/-- info: 'Cleap.Tests.REP223Client.two_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_exact
/-- info: 'Cleap.Tests.REP223Client.one_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_exact
/-- info: 'Cleap.Tests.REP223Client.four_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_exact
/-- info: 'Cleap.Tests.REP223Client.own_draw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms own_draw
/-- info: 'Cleap.Tests.REP223Client.product' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms product
/-- info: 'Cleap.Tests.REP223Client.bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounds
/-- info: 'Cleap.Tests.REP223Client.short' depends on axioms: [propext] -/
#guard_msgs in #print axioms short
/-- info: 'Cleap.Tests.REP223Client.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms enough
/-- info: 'Cleap.Tests.REP223Client.repeated' depends on axioms: [propext] -/
#guard_msgs in #print axioms repeated
/-- info: 'Cleap.Tests.REP223Client.left_open' depends on axioms: [propext] -/
#guard_msgs in #print axioms left_open
/-- info: 'Cleap.Tests.REP223Client.labels_wrong' depends on axioms: [propext] -/
#guard_msgs in #print axioms labels_wrong

end Cleap.Tests.REP223Client
