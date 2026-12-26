import Cleap.Bridge.M21Client
import Cleap.Bridge.M71Client

/-!
# Cleap.Bridge.M71Tests: a client of the hidden numbers that are put back (step M71)

doc/TASK-LEAN-AFTER-726.md M71; doc/reports/REPORT-M71.md. A guard is its coefficients, in the order of the unknowns, and its constant. The unknowns are `a, s, t`.
The first one, `a`, is the result. An order has the places of the unknowns that go, the first one first.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M53Mixed
open Cleap.Bridge.M71Client

namespace Cleap.Bridge.M71Tests

def rows (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query 3 s)).2

/-! ## Two whole orders -/

/-- `a ≤ 3s + 2t`. -/
def either : Guards := [([1, -3, -2], 0)]

/-- First `s` and then `t`, so `t` is put back first. -/
def viaT : Outcome 3 (rows either) := run 100 3 [1, 2] (rows either)
/-- First `t` and then `s`. -/
def viaS : Outcome 3 (rows either) := run 100 3 [2, 1] (rows either)

theorem both_whole : viaT.fin.isComplete = true ∧ viaS.fin.isComplete = true ∧ viaT.kept = [0] ∧ viaS.kept = [0] := ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- The two solutions for `a = 6`, as `a, s, t`. -/
theorem both_give : viaT.lift [6] = [6, 2, 0] ∧ viaS.lift [6] = [6, 0, 3] := ⟨by decide +kernel, by decide +kernel⟩

/-- **A reader of a hidden number tells the orders apart**: `s` is 2 in one and 0 in the other. So it isn't settled. -/
theorem hidden_differs : use (at0 · 1) viaT [6] = some 2 ∧ use (at0 · 1) viaS [6] = some 0 ∧ ¬ Settled 3 (rows either) [0] (at0 · 1) := by
  have h1 : use (at0 · 1) viaT [6] = some 2 := by decide +kernel
  have h2 : use (at0 · 1) viaS [6] = some 0 := by decide +kernel
  refine ⟨h1, h2, fun h => ?_⟩
  have := use_same (o := viaT) (o' := viaS) rfl h [6]
  rw [h1, h2] at this; exact absurd this (by decide)

/-- **A reader of the visible number can't**, for each number. -/
theorem visible_same (a : Nat) : use (at0 · 0) viaT [a] = use (at0 · 0) viaS [a] :=
  use_same rfl (ReadsOnly.settled fun _ _ h => at_mem.mp h 0 (.head _)) [a]

/-- **A reader may look at hidden numbers and still be settled**: whether `3s + 2t` is at least `a` is true in every solution. -/
def enough (z : List Nat) : Bool := at0 z 0 ≤ 3 * at0 z 1 + 2 * at0 z 2

theorem enough_same (a : Nat) : use enough viaT [a] = use enough viaS [a] := by
  have key : ∀ z, z.length = 3 → Holds (rows either) z → enough z = true := fun z hl h => by
    match z, hl with
    | [a, s, t], _ =>
      have h : (1 : Int) * a + (-3 * s + (-2 * t + 0)) + 0 ≤ 0 := h _ (.head _)
      exact decide_eq_true (show a ≤ 3 * s + 2 * t by omega)
  exact use_same (o := viaT) (o' := viaS) rfl (fun _ z z' hz hz' => (key z hz.1 hz.2.1).trans (key z' hz'.1 hz'.2.1).symm) [a]

/-- **Two orders that agree aren't enough** for a third way to give a solution back. Both have a 0 among `s` and `t` for `a = 6`, and `s = 1`, `t = 2` is a solution too. -/
theorem agree_by_luck : let zero (z : List Nat) : Bool := at0 z 1 * at0 z 2 == 0
    use zero viaT [6] = use zero viaS [6] ∧ Over 3 (rows either) [0] [6] [6, 1, 2] ∧ ¬ Settled 3 (rows either) [0] zero := by
  have h1 : Over 3 (rows either) [0] [6] [6, 1, 2] := ⟨by rfl, by unfold Holds; decide +kernel, by rfl⟩
  have h2 : Over 3 (rows either) [0] [6] [6, 2, 0] := ⟨by rfl, by unfold Holds; decide +kernel, by rfl⟩
  exact ⟨by decide +kernel, h1, fun h => absurd (h _ _ _ h1 h2) (by decide)⟩

/-! ## The least number at each link, and the least numbers of all -/

/-- **Each order gives back its own first solution**, and neither is below the other at every place. The least `s` and the least `t` together are no solution. -/
theorem no_least : hidden viaT (viaT.lift [6]) = [0, 2] ∧ hidden viaS (viaS.lift [6]) = [0, 3] ∧ ¬ Holds (rows either) [6, 0, 0] ∧
    ¬ ∃ z, LeastOver 3 (rows either) [0] [6] z := by
  refine ⟨by decide +kernel, by decide +kernel, by unfold Holds; decide +kernel, fun ⟨z, h⟩ => ?_⟩
  have e := (lift_least viaT h).trans (lift_least viaS h).symm
  exact absurd e (by decide +kernel)

/-- `1 ≤ s ≤ 2t` and `2t + 3s ≤ a`. -/
def five : Guards := [([0, -1, 0], 1), ([0, 1, -2], 0), ([-1, 3, 2], 0)]

/-- The whole order takes `s` first. The other one stops at once with a condition on a remainder. -/
def whole : Outcome 3 (rows five) := run 100 3 [1, 2] (rows five)
def stopped : Outcome 3 (rows five) := run 100 3 [2, 1] (rows five)

/-- **Here one solution is least at each place**, for each `a` that has one: `s = 1`, `t = 1`. Every outcome that keeps only `a` has to give it back. -/
theorem five_least (a : Nat) (h : 5 ≤ a) : LeastOver 3 (rows five) [0] [a] [a, 1, 1] ∧ whole.lift [a] = [a, 1, 1] := by
  have key : LeastOver 3 (rows five) [0] [a] [a, 1, 1] := by
    refine ⟨⟨rfl, fun r hr => ?_, rfl⟩, fun z hz j => ?_⟩
    · have hr : r ∈ [([0, -1, 0], 1), ([0, 1, -2], 0), (([-1, 3, 2] : List Int), (0 : Int))] := hr
      rcases List.mem_cons.mp hr with rfl | hr
      · show (0 : Int) * a + (-1 * (1 : Nat) + (0 * (1 : Nat) + 0)) + 1 ≤ 0; omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · show (0 : Int) * a + (1 * (1 : Nat) + (-2 * (1 : Nat) + 0)) + 0 ≤ 0; omega
        · cases List.mem_singleton.mp hr
          show (-1 : Int) * a + (3 * (1 : Nat) + (2 * (1 : Nat) + 0)) + 0 ≤ 0; omega
    · obtain ⟨hl, hh, hk⟩ := hz
      match z, hl with
      | [b, s, t], _ =>
        have hb : b = a := (List.cons.inj hk).1
        have h1 : (0 : Int) * b + (-1 * s + (0 * t + 0)) + 1 ≤ 0 := hh ([0, -1, 0], 1) (.head _)
        have h2 : (0 : Int) * b + (1 * s + (-2 * t + 0)) + 0 ≤ 0 := hh ([0, 1, -2], 0) (.tail _ (.head _))
        match j with
        | 0 => exact Nat.le_of_eq hb.symm
        | 1 => show 1 ≤ s; omega
        | 2 => show 1 ≤ t; omega
        | _ + 3 => exact Nat.le_refl 0
  exact ⟨key, lift_least whole key⟩

/-! ## A chain that stopped -/

/-- The stopped chain still has `s`. So it is asked for two numbers, and it refuses one. -/
theorem stopped_keeps : whole.kept = [0] ∧ stopped.kept = [0, 1] ∧ stopped.taken = [2] ∧ stopped.todo = [1] ∧ use (at0 · 0) stopped [7] = none ∧
    use (at0 · 0) whole [7] = some 7 := ⟨by rfl, by rfl, by rfl, by rfl, by decide +kernel, by decide +kernel⟩

/-- **From the whole chain to the stopped one**: the solution of the first has the number for `s`, and the second goes on from there, for each `a` with a solution. -/
theorem carried (a : Nat) (h : whole.Holds [a]) : stopped.Holds (at_ [0, 1] (whole.lift [a])) := (carry whole stopped (y := [a]) rfl h).2

/-- **A reader of `a` alone says the same of both**, whatever number `s` has in the stopped one. -/
theorem stopped_same (a s : Nat) {z z' : List Nat} (hz : Over 3 (rows five) [0] [a] z) (hz' : Over 3 (rows five) [0, 1] [a, s] z') : at0 z 0 = at0 z' 0 :=
  reads_same (ks := [0]) (P := (at0 · 0)) (fun _ _ h => at_mem.mp h 0 (.head _)) (o := whole) (o' := stopped) hz hz' fun x x' h h' => by
    have h1 : at0 x 0 = a := (List.cons.inj h).1
    have h2 : at0 x' 0 = a := (List.cons.inj h').1
    show [at0 x 0] = [at0 x' 0]
    rw [h1, h2]

/-- **A reader of `s` isn't the same.** With 11 for `a` the whole chain has `s = 1`, and the stopped one takes `s = 2` just as well. -/
theorem stopped_differs : use (at0 · 1) whole [11] = some 1 ∧ use (at0 · 1) stopped [11, 2] = some 2 := ⟨by decide +kernel, by decide +kernel⟩

/-! ## The wrong place -/

/-- **The numbers in the wrong order.** The stopped chain keeps `a, s`. The pair `11, 2` is accepted, and `2, 11` isn't. -/
theorem swapped : use id stopped [11, 2] = some [11, 2, 1] ∧ use id stopped [2, 11] = none := ⟨by decide +kernel, by decide +kernel⟩

/-- `s ≤ a + 4` and `t = a`, where both orders of the pair are accepted. -/
def loose : Guards := [([-1, 1, 0], -4), ([1, 0, -1], 0), ([-1, 0, 1], 0)]

/-- **A wrong order can go unnoticed**: with `2, 3` for `a, s` and with `3, 2` there is a solution, and the reader of `a` gets 2 or 3. The kept places are what tells. -/
theorem swapped_silent : let o := run 100 3 [2] (rows loose)
    o.kept = [0, 1] ∧ use (at0 · 0) o [2, 3] = some 2 ∧ use (at0 · 0) o [3, 2] = some 3 := ⟨by rfl, by decide +kernel, by decide +kernel⟩

/-- **Outcomes that keep different places can't be exchanged**, even with as many numbers: `t = a`, and one keeps `a, s`, the other `a, t`. -/
theorem other_places : let o := run 100 3 [2] (rows loose); let o' := run 100 3 [1] (rows loose)
    o.kept = [0, 1] ∧ o'.kept = [0, 2] ∧ use (at0 · 0) o [2, 3] = some 2 ∧ use (at0 · 0) o' [2, 3] = none :=
  ⟨by rfl, by rfl, by decide +kernel, by decide +kernel⟩

/-- **Settled by the rows**: here a reader of the hidden `t` is settled, since `t` can only be `a`. -/
theorem tied_same (a s : Nat) {z z' : List Nat} (hz : Over 3 (rows loose) [0, 1] [a, s] z) (hz' : Over 3 (rows loose) [0, 1] [a, s] z') : at0 z 2 = at0 z' 2 := by
  have key : ∀ z, Over 3 (rows loose) [0, 1] [a, s] z → at0 z 2 = a := fun z ⟨hl, hh, hk⟩ => by
    match z, hl with
    | [b, r, t], _ =>
      have hb : b = a := (List.cons.inj hk).1
      have h1 : (1 : Int) * b + (0 * r + (-1 * t + 0)) + 0 ≤ 0 := hh ([1, 0, -1], 0) (.tail _ (.head _))
      have h2 : (-1 : Int) * b + (0 * r + (1 * t + 0)) + 0 ≤ 0 := hh ([-1, 0, 1], 0) (.tail _ (.tail _ (.head _)))
      show t = a; omega
  exact (key z hz).trans (key z' hz').symm

/-! ## The original term -/

/-- What the client reads is a run of the term: with 6 it gets a solution, and 6 is a value. -/
theorem either_value : Derives .nil (query 3 either) (.ofNat 6) :=
  let ⟨_, h1, _, h⟩ := use_derives (e := query 3 either) (by decide +kernel) (P := (at0 · 0)) (o := run 100 (system (numIx .nil) 0 (query 3 either)).1 [1, 2] (rows either))
    (y := [6]) (b := 6) (by decide +kernel)
  h _ (h1 ▸ PairSound.num?_ofNat 6)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M71Client.use_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M71Client.use_same
/--
info: 'Cleap.Bridge.M71Client.use_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M71Client.use_none
/--
info: 'Cleap.Bridge.M71Client.replace_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms M71Client.replace_iff
/--
info: 'Cleap.Bridge.M71Client.settled_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M71Client.settled_iff
/--
info: 'Cleap.Bridge.M71Client.reads_same' does not depend on any axioms
-/
#guard_msgs in
#print axioms M71Client.reads_same
/--
info: 'Cleap.Bridge.M71Client.carry' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M71Client.carry
/--
info: 'Cleap.Bridge.M71Client.lift_first' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M71Client.lift_first
/--
info: 'Cleap.Bridge.M71Client.lift_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M71Client.lift_least
/--
info: 'Cleap.Bridge.M71Client.least_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M71Client.least_same
/--
info: 'Cleap.Bridge.M71Client.use_derives' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M71Client.use_derives
/--
info: 'Cleap.Bridge.M71Tests.hidden_differs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms hidden_differs
/--
info: 'Cleap.Bridge.M71Tests.enough_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms enough_same
/--
info: 'Cleap.Bridge.M71Tests.agree_by_luck' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms agree_by_luck
/--
info: 'Cleap.Bridge.M71Tests.no_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms no_least
/--
info: 'Cleap.Bridge.M71Tests.five_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms five_least
/--
info: 'Cleap.Bridge.M71Tests.stopped_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms stopped_same
/--
info: 'Cleap.Bridge.M71Tests.swapped_silent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms swapped_silent
/--
info: 'Cleap.Bridge.M71Tests.tied_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms tied_same
/--
info: 'Cleap.Bridge.M71Tests.either_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms either_value

end Cleap.Bridge.M71Tests
