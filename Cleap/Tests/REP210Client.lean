import Cleap.Bridge.REP210Count
import Cleap.Tests.REP201Queries
import Cleap.Tests.REP210Queries

/-!
# Cleap.Tests.REP210Client: counts of `callingDeep` from its definition (step REP210)

doc/TASK-LEAN-AFTER-1635.md, "REP210"; `Cleap/Bridge/REP210Count.lean`; doc/reports/REPORT-REP210.md. No text is written by hand here, except for
one control.

1. **`query_call`**: the query of step REP201 is the program of the text that the reader gives. **`exact`**: 4, 8 and 18 assignments for 0 to 3.
2. **Either fuel short**: `short` is a table with the fuels apart, and `bounds` holds for all of them.
3. Draws that meet: `same` gives one draw twice and is right. `clash` gives the number's own unknown, and is wrong.
4. Numbers that stand twice.
-/

namespace Cleap.Tests.REP210Client

open Cleap.REP190 Cleap.REP201 Cleap.REP210
open Cleap.Tests.REP178Queries Cleap.Tests.REP201Queries Cleap.Tests.REP167Queries Cleap.Tests.REP210Queries
open Cleap.REP76 (isTest IsTest)
open KicsLean (ID Supply)

/-! ## The query -/

/-- **The call in `anyDeep`**, with the text from the reader: at the label 2, with the draw at the label 1. -/
def call : Ask 1 := ⟨fuels% callingDeep, 2, fun _ => .inr 1⟩

/-- What the generated query is at the fuel `n`. -/
abbrev query (n : Nat) : REP157.Bit := (anyDeep.L n Supply.root).toRef

/-- **The generated query is the program of that text**, at every fuel. Both the text and the proof come from the definition. -/
theorem query_call (n : Nat) : query n = call.ask unknown n Supply.root :=
  query_ask (m := 1) (q := fun n s x e => callingDeep.L n s x (e 0)) (fuels_agreement% callingDeep)
    (isTest anyDeep.M1.G : IsTest anyDeep.M1.L) 2 _ (e := fun _ => .hole (.prog [1])) (fun _ => rfl) n

theorem free (d : Nat) : Free call.plain d := (free_iff _ d).mpr fun _ _ h => by cases h; decide

theorem query_reads (d n : Nat) : Reads call.plain d (query n) := query_call n ▸ Ask.reads (free d) n

/-- On the paths of a round: the assignments for `true` and for `false`, those that fail, those that are cut, and those that wait. -/
def counts {m : Nat} (a : REP168.Ask m) (t : REP157.Bit) (ds : List Nat) (budget : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (a.massAll ds (says t budget true), a.massAll ds (says t budget false), a.massAll ds (fails t budget),
    a.massAll ds (cuts t budget), a.massAll ds (REP24.round t budget).2)

/-- **4 assignments for `true`, 8 for `false` and 18 failures** for the numbers 0 to 3, and the first two are all that the text has. They say
nothing of larger numbers. -/
theorem exact : counts call.plain (query 5) [0, 1, 2, 3] 400 = (4, 8, 18, 0, 0) ∧
    ∀ v, call.plain.massAll [0, 1, 2, 3] (says (query 5) 400 v) = call.plain.total [0, 1, 2, 3] v :=
  ⟨by decide +kernel, fun v => total_exact v (fun d _ => free d) (fun d _ => query_reads d 5) (by decide +kernel)⟩

/-! ## Either fuel short -/

/-- **The bounds, whichever fuel is short**: `l` constructors can be opened, `F` has the fuels of the matches and their callers, and `c` is for
the match on the answer. -/
theorem bounds (F : Nat → Nat × Nat) (l c d budget : Nat) (v : Bool) :
    (call.plain.mass d (says (ask call F l c) budget v) ≤ call.plain.ways d v ∧
      call.plain.ways d v ≤ call.plain.mass d (says (ask call F l c) budget v) + call.plain.mass d (opens (ask call F l c) budget)) ∧
    call.plain.mass d (fails (ask call F l c) budget) ≤ (call.plain.dead d).mass ∧
      (call.plain.dead d).mass ≤ call.plain.mass d (fails (ask call F l c) budget) + call.plain.mass d (opens (ask call F l c) budget) :=
  ⟨answers_between (free d) (reads (free d) l c) v, failed_between (free d) (reads (free d) l c)⟩

/-- **The table for 0 to 3.** In a row `l` constructors can be opened, and the matches have the fuels 0 to 3. Two units are enough for the
matches, and four constructors for the number 3. What is missing is always cut, and never a wrong answer. The caller's fuel is 0 here. -/
theorem short : [0, 1, 2, 3, 4].map (fun l => [0, 1, 2, 3].map fun n => counts call.plain (ask call (fun _ => (n, 0)) l 1) [0, 1, 2, 3] 400) =
    [[(0, 0, 0, 30, 0), (0, 0, 0, 30, 0), (0, 0, 0, 30, 0), (0, 0, 0, 30, 0)],
     [(1, 1, 0, 28, 0), (1, 8, 14, 7, 0), (1, 8, 14, 7, 0), (1, 8, 14, 7, 0)],
     [(1, 1, 0, 28, 0), (1, 8, 17, 4, 0), (2, 8, 17, 3, 0), (2, 8, 17, 3, 0)],
     [(1, 1, 0, 28, 0), (1, 8, 18, 3, 0), (3, 8, 18, 1, 0), (3, 8, 18, 1, 0)],
     [(1, 1, 0, 28, 0), (1, 8, 18, 3, 0), (4, 8, 18, 0, 0), (4, 8, 18, 0, 0)]] := by decide +kernel

/-- **The match on the answer needs a unit too.** Without it the number 0 is cut, since its answer is the unknown bit itself. -/
theorem answer_short : counts call.plain (ask call (fun _ => (2, 0)) 4 0) [0, 1, 2, 3] 400 = (3, 7, 18, 2, 0) := by decide +kernel

/-- **What is enough**: one constructor more than the number has, and two units for the matches. -/
theorem enough (l d : Nat) (h : d < l) (budget : Nat) : call.plain.mass d (cuts (ask call (fun _ => (2, 0)) l 1) budget) = 0 := by
  refine cut_none (free d) ?_ (Nat.succ_pos 0) budget
  induction l generalizing d with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ l ih => match d with
    | 0 => exact (by decide : 0 ≤ 2 ∧ 0 ≤ 0)
    | d + 1 => exact ⟨(by decide : 2 ≤ 2 ∧ 0 ≤ 0), ih d (Nat.lt_of_succ_lt_succ h)⟩

/-- A text that uses both fuels, written by hand: the match on the draw has the caller's fuel. `callingDeep` has no such match. -/
def both : Ask 1 := ⟨⟨.var 0, .test (.var 0) (.leave (.test .free (.lit true) (.lit false))) (.lit false)⟩, 2, fun _ => .inr 1⟩

/-- **The caller's fuel short, or that of the joined match.** The number is 1. -/
theorem caller_short : both.text.step.costs = (1, 1) ∧ [(0, 0), (0, 1), (1, 0), (1, 1)].map (fun p => counts both.plain (ask both (fun _ => p) 2 1) [1] 400) =
    [(0, 0, 0, 4, 0), (0, 0, 0, 4, 0), (0, 2, 0, 2, 0), (1, 3, 0, 0, 0)] := by decide +kernel

/-! ## Draws that meet -/

/-- `swap` with one draw for both bits, and with two. -/
def same : Ask 2 := ⟨fuels% swap, 2, fun _ => .inr 1⟩
def apart : Ask 2 := ⟨fuels% swap, 3, fun i => if i = 0 then .inr 1 else .inr 2⟩

theorem same_call (n : Nat) : (sameTwice.L n Supply.root).toRef = same.ask unknown n Supply.root :=
  query_ask (m := 2) (q := fun n s x e => swap.L n s (e 0) x (e 1)) (fuels_agreement% swap)
    (isTest sameTwice.M1.G : IsTest sameTwice.M1.L) 2 _ (e := fun _ => .hole (.prog [1])) (fun _ => rfl) n

theorem apart_call (n : Nat) : (twoDraws.L n Supply.root).toRef = apart.ask unknown n Supply.root :=
  query_ask (m := 2) (q := fun n s x e => swap.L n s (e 0) x (e 1)) (fuels_agreement% swap)
    (isTest twoDraws.M1.G : IsTest twoDraws.M1.L) 3 _ (e := fun i => if i = 0 then .hole (.prog [1]) else .hole (.prog [2]))
    (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) n

/-- **One draw for two bits is counted once.** `Free` is enough for that. With two draws there are twice as many assignments. -/
theorem shared : (∀ d, Free same.plain d) ∧ same.plain.draws 1 = [[1], [0, 2], [1, 2]] ∧ apart.plain.draws 1 = [[1], [2], [0, 3], [1, 3]] ∧
    counts same.plain (sameTwice.L 3 Supply.root).toRef [0, 1] 400 = (3, 3, 4, 0, 0) ∧
    (same.plain.total [0, 1] true, same.plain.total [0, 1] false) = (3, 3) ∧
    counts apart.plain (twoDraws.L 3 Supply.root).toRef [0, 1] 400 = (5, 7, 8, 0, 0) ∧
    (apart.plain.total [0, 1] true, apart.plain.total [0, 1] false) = (5, 7) :=
  ⟨fun d => (free_iff _ d).mpr fun _ _ h => by cases h; decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- **The number's own unknown as the bit.** `Free` fails, and the counts are wrong although nothing is open. -/
def clash : Ask 1 := ⟨fuels% callingDeep, 2, fun _ => .inr 0⟩

theorem clash_wrong : (∀ d, ¬ Free clash.plain d) ∧ counts clash.plain (clash.ask unknown 5 Supply.root) [0, 1] 400 = (0, 3, 2, 0, 0) ∧
    (clash.plain.total [0, 1] true, clash.plain.total [0, 1] false) = (2, 2) :=
  ⟨fun d h => (free_iff _ d).mp h 0 (0 : Fin 2) rfl rfl, by decide +kernel, by decide +kernel⟩

/-! ## Numbers that stand twice -/

/-- **Positions are counted, not valuations.** `total_exact` needs no more than `Free` for that. That each path has one tag at most needs a list
without repetition (`one_tag`), and here it fails. -/
theorem repeated : call.plain.massAll [1, 1, 2] (says (query 5) 400 true) = 3 ∧ call.plain.total [1, 1, 2] true = 3 ∧
    call.plain.massAll [1, 2] (says (query 5) 400 true) = 2 ∧
    (says (query 5) 400 true).map (fun D => (call.plain.tags [1, 1, 2] D).length) = [0, 1, 2, 0] ∧
    (says (query 5) 400 true).map (fun D => (call.plain.tags [1, 2] D).length) = [0, 1, 1, 0] := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP210.query_ask' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.query_ask
/-- info: 'Cleap.REP210.spread_run' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.spread_run
/-- info: 'Cleap.REP210.spread_along' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.spread_along
/-- info: 'Cleap.REP210.spread_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.spread_says
/-- info: 'Cleap.REP210.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.reads
/-- info: 'Cleap.REP210.cut_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.cut_none
/-- info: 'Cleap.REP210.enough_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.enough_found
/-- info: 'Cleap.REP210.fits_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.fits_one
/-- info: 'Cleap.REP210.one_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP210.one_tag
/-- info: 'Cleap.Tests.REP210Client.query_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms query_call
/-- info: 'Cleap.Tests.REP210Client.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exact
/-- info: 'Cleap.Tests.REP210Client.bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounds
/-- info: 'Cleap.Tests.REP210Client.short' depends on axioms: [propext] -/
#guard_msgs in #print axioms short
/-- info: 'Cleap.Tests.REP210Client.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms enough
/-- info: 'Cleap.Tests.REP210Client.caller_short' depends on axioms: [propext] -/
#guard_msgs in #print axioms caller_short
/-- info: 'Cleap.Tests.REP210Client.shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shared
/-- info: 'Cleap.Tests.REP210Client.clash_wrong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms clash_wrong
/-- info: 'Cleap.Tests.REP210Client.repeated' depends on axioms: [propext] -/
#guard_msgs in #print axioms repeated

end Cleap.Tests.REP210Client
