import Cleap.Bridge.M21Client
import Cleap.Bridge.M64Order

/-!
# Cleap.Bridge.M64Tests: orders for several hidden unknowns, with rows cleaned between the links (step M64)

doc/TASK-LEAN-AFTER-692.md M64; doc/reports/REPORT-M64.md. In each system `a` is the first unknown, whose values are asked for. A guard is its coefficients,
in the order of the unknowns, and its constant. An order names places among all unknowns.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (value)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M42Thin (pointwise)
open Cleap.Bridge.M43Order (Reach)
open Cleap.Bridge.M52Norm (Cleaner ofRule around)
open Cleap.Bridge.M53Mixed (End)
open Cleap.Bridge.M64Order

namespace Cleap.Bridge.M64Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- What is left: rows, or the magnitude with rows and conditions on remainders. -/
def atEnd {m : Nat} {rows : List Row} : End m rows → Nat × List Need
  | .residual _ _ l _ _ => (l.magnitude, l.needs)
  | _ => (1, rows.map .row)

def left {C : Cleaner} : {n : Nat} → {rows : List Row} → Path C n rows → Nat × List Need
  | _, _, .stop o => atEnd o.fin
  | _, _, .next _ _ rest => left rest

/-- Whether an order comes to the end, what is kept, and what is left. -/
def shown (C : Cleaner) (n : Nat) (order : List Nat) (s : Guards) : Bool × List Nat × Nat × List Need :=
  let p := run C 100 n order (rows n s)
  (p.complete, p.kept, left p)

/-- What the search says, the links that it computed, the order and whether it comes to the end. -/
def chosen (C : Cleaner) (p : Policy) (t : Reach) (n : Nat) (s : Guards) (links : Nat := 100) : Found × Nat × List Nat × Bool :=
  let a := find C p t 100 links n ((List.range n).drop 1) (rows n s)
  (a.found, a.used, a.order, a.path.complete)

/-- The point with the hidden numbers put back, if what is left holds at `y`. -/
def lifted (C : Cleaner) (n : Nat) (order : List Nat) (s : Guards) (y : List Nat) : Option (List Nat) :=
  let p := run C 100 n order (rows n s)
  if p.Holds y then some (p.lift y) else none

def compared : Cleaner := ofRule pointwise

/-! ## Two mixed columns, from step M53 -/

/-- `1 ≤ s`, `s ≤ 2t`, `2t + 3s ≤ a`, with `t` at 1 and `s` at 2. -/
def five : Guards := [([0, 0, -1], 1), ([0, -2, 1], 0), ([-1, 2, 3], 0)]

/-- **The same six rows as in step M53, then divided, then compared**: only `5 ≤ a` is left. -/
theorem five_out : shown asIs 3 [2, 1] five = (true, [0], 1, [([-3], 0), ([-3], 9), ([-3], 0), ([-3], 9), ([-3], 6), ([-3], 15)].map .row) ∧
    shown divided 3 [2, 1] five = (true, [0], 1, [([-1], 0), ([-1], 3), ([-1], 0), ([-1], 3), ([-1], 2), ([-1], 5)].map .row) ∧
    shown (around pointwise) 3 [2, 1] five = (true, [0], 1, [.row ([-1], 5)]) := ⟨by rfl, by rfl, by rfl⟩

/-- **The written order meets a condition on remainders and keeps it**, with every way to clean. The unknown `s` is still there. -/
theorem five_stops : shown asIs 3 [1, 2] five = (false, [0, 2], 2, [.row ([0, -1], 1), .row ([-1, 3], 0), .parity ([0, 1], 0) ([-1, 3], 0)]) ∧
    shown (around pointwise) 3 [1, 2] five = shown asIs 3 [1, 2] five := ⟨by rfl, by rfl⟩

/-- **Each policy finds the other order.** The written one computes three links, since the first of them leads nowhere. -/
theorem five_found : chosen (around pointwise) .written .one 3 five = (.all [2, 1], 3, [2, 1], true) ∧
    chosen (around pointwise) .rows .one 3 five = (.all [2, 1], 3, [2, 1], true) ∧ chosen (around pointwise) .bits .one 3 five = (.all [2, 1], 3, [2, 1], true) :=
  ⟨by rfl, by rfl, by rfl⟩

/-- **The hidden numbers are put back through both links**: 5 has `t = 1` and `s = 1`, and 4 has no point. -/
theorem five_points : lifted (around pointwise) 3 [2, 1] five [5] = some [5, 1, 1] ∧ lifted (around pointwise) 3 [2, 1] five [4] = none ∧
    lifted (around pointwise) 3 [1, 2] five [9, 2] = some [9, 1, 2] := by decide +kernel

/-- **All values of the term, from the order that was found**: the numbers from 5 on. -/
theorem five_values (m : Nat) : Derives .nil (query 3 five) (.ofNat m) ↔ 5 ≤ m := by
  have hn : (system (numIx .nil) 0 (query 3 five)).1 = 3 := by decide +kernel
  rw [derives_iff_visible (by decide +kernel) (find (around pointwise) .bits .one 100 100 (system (numIx .nil) 0 (query 3 five)).1 [1, 2] (rows 3 five)).path
    (by decide +kernel) (Total.ofNat m) (PairSound.num?_ofNat m), hn]
  have hs : (find (around pointwise) .bits .one 100 100 3 [1, 2] (rows 3 five)).path.size = 1 := by rfl
  show (∃ ys : List Nat, ys.length + 1 = (find (around pointwise) .bits .one 100 100 3 [1, 2] (rows 3 five)).path.size ∧ Holds [([-1], 5)] (m :: ys)) ↔ _
  rw [hs]
  constructor
  · rintro ⟨ys, hl, h⟩
    match ys, hl with
    | [], _ => have : (-1 : Int) * m + 0 + 5 ≤ 0 := h _ (.head _); omega
  · exact fun hm => ⟨[], rfl, List.forall_mem_cons.mpr ⟨by show (-1 : Int) * m + 0 + 5 ≤ 0; omega, nofun⟩⟩

/-! ## A cheaper first step that leads nowhere -/

/-- `s + 1 ≤ 2t`, `0 ≤ 3s + t`, `2a + 2s + 2t ≤ 3`, with `s` at 1 and `t` at 2. -/
def cheap : Guards := [([0, 1, -2], 1), ([0, -3, -1], 0), ([2, 2, 2], -3)]

/-- **Without `t` three rows are left, and without `s` four.** The three have fewer digits too. -/
theorem cheap_first : (ahead 100 [0, 1, 2] (rows 3 cheap) 2).map (fun r => (r.length, Policy.bits.score r)) = some (3, 18) ∧
    (ahead 100 [0, 1, 2] (rows 3 cheap) 1).map (fun r => (r.length, Policy.bits.score r)) = some (4, 33) := ⟨by rfl, by rfl⟩

/-- **But after `t` a condition on remainders comes, and after `s` only rows.** So both scores choose wrong, and the written order is right. With the reach
`all` the search comes back and finds it, for one more link. -/
theorem cheap_wrong : chosen asIs .written .one 3 cheap = (.all [1, 2], 2, [1, 2], true) ∧ chosen asIs .rows .one 3 cheap = (.dead [2], 3, [2, 1], false) ∧
    chosen asIs .bits .one 3 cheap = (.dead [2], 3, [2, 1], false) ∧ chosen asIs .rows .all 3 cheap = (.all [1, 2], 4, [1, 2], true) ∧
    chosen asIs .bits .all 3 cheap = (.all [1, 2], 4, [1, 2], true) := ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- **The wrong choice costs completeness and no solution**: what is left after it says of `a` what the other order says. -/
theorem cheap_agree {y : List Nat} (hy : y.length = 1) : (run asIs 100 3 [1, 2] (rows 3 cheap)).Holds y ↔ (run asIs 100 3 [2, 1] (rows 3 cheap)).Holds y :=
  path_same _ _ (by rfl) hy

/-- The same with cleaned rows, for three hidden unknowns. -/
def cheaper : Guards := [([-2, 1, 1, 2], 2), ([-3, 1, 3, -2], 3), ([-2, 2, 1, 3], 0), ([3, -3, 0, -3], 1)]

theorem cheaper_wrong : chosen (around pointwise) .written .one 4 cheaper = (.all [1, 2, 3], 3, [1, 2, 3], true) ∧
    chosen (around pointwise) .rows .one 4 cheaper = (.dead [2, 1], 6, [2, 1, 3], false) ∧
    chosen (around pointwise) .bits .one 4 cheaper = (.dead [2, 1], 6, [2, 1, 3], false) ∧
    chosen (around pointwise) .bits .all 4 cheaper = (.all [1, 2, 3], 9, [1, 2, 3], true) := by decide +kernel

/-! ## Which cleaning gains or loses an order -/

/-- `0 ≤ a + 2s` and `2s + 2 ≤ u`, with `s` at 1, `t` at 2 and `u` at 3. The first row says nothing about natural numbers. -/
def idle : Guards := [([-1, -2, 0, 0], 0), ([0, 2, 0, -1], 2)]

/-- **To leave a row out gains an order**, and to divide it doesn't: this is `divide_same`. -/
theorem idle_gained : (shown asIs 4 [1, 2, 3] idle).1 = false ∧ (shown divided 4 [1, 2, 3] idle).1 = false ∧
    shown compared 4 [1, 2, 3] idle = (true, [0], 1, []) := ⟨by rfl, by rfl, by rfl⟩

/-- `3s + 1 ≤ 0`, `3s + 2t ≤ a + 3`, `a + 3 ≤ 3s`, with `s` at 1 and `t` at 2. -/
def spoiled : Guards := [([0, 3, 0], 1), ([-1, 3, 2], -3), ([1, -3, 0], 3)]

/-- **A division between can lose what a comparison gained.** `3s + 1 ≤ 0` covers `3s ≤ a + 3`. Divided, it is `s + 1 ≤ 0` and doesn't, and then `s` meets a
condition on remainders. -/
theorem spoiled_lost : shown compared 3 [2, 1] spoiled = (true, [0], 1, [.row ([1], 6)]) ∧
    shown (around pointwise) 3 [2, 1] spoiled = (false, [0], 3, [.row ([0], 3), .row ([-1], -3), .row ([1], 6), .parity ([1], 3) ([-1], -3)]) := ⟨by rfl, by rfl⟩

/-- **No search finds one there**: a full one says so, and then `find_dead` holds of every order. -/
theorem spoiled_dead {order : List Nat} (h : order.Perm [1, 2]) : (run (around pointwise) 100 3 order (rows 3 spoiled)).complete = false :=
  find_dead (p := .written) (links := 100) (b := [2]) (by rfl) h

/-! ## Controls -/

/-- `2 ≤ t`, with `s` at 1 and `t` at 2. -/
def two : Guards := [([0, 0, -1], 2)]

/-- **Different unknowns are out, and nothing may be compared**: both leave two numbers, but the second is `t` in one and `s` in the other. -/
theorem other_unknowns : (run asIs 100 3 [1] (rows 3 two)).kept = [0, 2] ∧ (run asIs 100 3 [2] (rows 3 two)).kept = [0, 1] ∧
    ¬ (run asIs 100 3 [1] (rows 3 two)).Holds [0, 0] ∧ (run asIs 100 3 [2] (rows 3 two)).Holds [0, 0] := by decide +kernel

/-- **With too few links the search says so**, and the path goes on in the given order as far as it can. -/
theorem few_links : chosen (around pointwise) .rows .all 3 five 1 = (.spent [], 0, [1, 2], false) ∧
    chosen (around pointwise) .written .all 3 five 2 = (.spent [2], 2, [2, 1], true) := ⟨by rfl, by rfl⟩

/-- A place twice, and one that no unknown has: the path ends there and keeps what it did before. -/
theorem places : shown asIs 3 [2, 2] two = (false, [0, 1], 1, []) ∧ shown asIs 3 [7, 2] two = (false, [0, 1, 2], 1, [.row ([0, 0, -1], 2)]) := ⟨by rfl, by rfl⟩

/-- The limit on rows: two rows are needed after `t`, and one is allowed. -/
theorem limited : (run asIs 1 3 [1, 2] (rows 3 cheap)).complete = false ∧ (find asIs .rows .all 1 100 3 [1, 2] (rows 3 cheap)).found = .dead [] := ⟨by rfl, by rfl⟩
/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M64Order.path_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.path_iff
/--
info: 'Cleap.Bridge.M64Order.path_solution' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.path_solution
/--
info: 'Cleap.Bridge.M64Order.path_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.path_same
/--
info: 'Cleap.Bridge.M64Order.run_kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.run_kept
/--
info: 'Cleap.Bridge.M64Order.run_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.run_same
/--
info: 'Cleap.Bridge.M64Order.none_lost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.none_lost
/--
info: 'Cleap.Bridge.M64Order.divide_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.divide_same
/--
info: 'Cleap.Bridge.M64Order.as_is_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.as_is_same
/--
info: 'Cleap.Bridge.M64Order.find_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.find_all
/--
info: 'Cleap.Bridge.M64Order.find_dead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.find_dead
/--
info: 'Cleap.Bridge.M64Order.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.find_same
/--
info: 'Cleap.Bridge.M64Order.derives_iff_visible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M64Order.derives_iff_visible
/--
info: 'Cleap.Bridge.M64Tests.five_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms five_values
/--
info: 'Cleap.Bridge.M64Tests.cheap_wrong' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms cheap_wrong
/--
info: 'Cleap.Bridge.M64Tests.cheaper_wrong' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms cheaper_wrong
/--
info: 'Cleap.Bridge.M64Tests.spoiled_dead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms spoiled_dead
/--
info: 'Cleap.Bridge.M64Tests.other_unknowns' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms other_unknowns

end Cleap.Bridge.M64Tests
