import Cleap.Tests.REP195Count
import Cleap.Tests.REP198Three
import Cleap.Tests.REP209Narrow

/-!
# Cleap.Tests.REP209Weak: each class with three common fields allows a weak arrangement (step REP209)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP209"; results in doc/reports/REPORT-REP209.md. Step REP196's 117 classes of patterns are those with three
fields in all four lists. Step REP198 has lower bounds for the arrangements of three tight faces.

* **`each_weak`**: each class allows one of four arrangements, with tables for all the other faces that agree, and with orders that fit the rules of
  step REP195. By step REP198's program none of the four needs more than 1,960 tails. So no class is excluded, whatever weights one finds for the others.
* **`not_excluded`**: so the check of `Cleap.Tests.REP209Narrow` can't exclude the four arrangements from any class.
* **`least_of_kind`**: if a pattern had only step REP198's strong arrangement, its tables would have 1,966 tails. The pattern
  `456 | 456 | 456 | 456` allows it (`strong_too`), but also a weak one (`strong_weak`).
* `no_cycle`: the pairs of a table never form a cycle, so step REP198's arrangements with a cycle play no part.
-/

namespace Cleap.Tests.REP209

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Orders
open Rest.Lists (pattern miss Extras)
open Open.Several.Bare (every of_every)
open REP186 (agree faces)
open REP197 (Chosen)
open REP195 (rules)
open REP198 (kind)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## One way through the check -/

theorem to_every {β : Type} {f : β → Bool} : ∀ {l : List β}, l.all f = true → every f l = true
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    show (Bool.rec false (every f l) (f x) : Bool) = true
    rw [h₁]
    exact to_every h₂

/-- **One choice for each name**: the field, as the lists that have it, and the number of its table. `none` if it doesn't go together. -/
noncomputable def way (ms : List (List Bool)) : List (Nat × List Bool × Nat) → List (List Bool) → Chosen → Option Chosen
  | [], _, C => some C
  | (a, m, i) :: s, bag, C => bif bag.elem m && C.takes a m then match miss m [0, 1, 2, 3] with
    | [] => match (faces a)[i]? with
      | some x => bif x.lack.isEmpty && C.faces.all (agree x) then way ms s (bag.erase m) ⟨(a, m) :: C.masks, x :: C.faces, C.lists⟩ else none
      | none => none
    | [j] => match (faces a)[i]? with
      | some x => bif C.gives ms j x && C.faces.all (agree x) then
          way ms s (bag.erase m) ⟨(a, m) :: C.masks, x :: C.faces, (j, x.lack) :: C.lists⟩ else none
      | none => none
    | _ => way ms s (bag.erase m) ⟨(a, m) :: C.masks, C.faces, C.lists⟩ else none

/-- **The check looks at each such way.** So if it says yes, `ok` holds for the tight faces of this one, or its orders don't fit. -/
theorem way_seen {T : List Rule} {ok : List (Nat × Nat) → Bool} {ms : List (List Bool)} : ∀ (s : List (Nat × List Bool × Nat)) (bag : List (List Bool))
    (C : Chosen) {D : Chosen}, way ms s bag C = some D → narrow T ok ms (s.map (·.1)) bag C = true → (ok (tights D.faces) || D.unfit T) = true
  | [], _, _, _, e, h => Option.some.inj e ▸ h
  | (a, m, i) :: s, bag, C, D, e, h => by
    unfold way at e
    cases c : bag.elem m && C.takes a m with
    | false => rw [c] at e; cases e
    | true =>
    rw [c] at e
    obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp c
    have h := of_every h m (List.mem_eraseDups.mpr (List.elem_iff.mp c₁))
    have h : (!C.takes a m || _) = true := h
    rw [c₂] at h
    revert e h
    show (match miss m [0, 1, 2, 3] with | [] => _ | [j] => _ | _ => _) = _ → (false || match miss m [0, 1, 2, 3] with | [] => _ | [j] => _ | _ => _) = _ → _
    rcases miss m [0, 1, 2, 3] with _ | ⟨j, _ | ⟨k, l⟩⟩
    · intro e h
      cases f : (faces a)[i]? with
      | none => rw [f] at e; cases e
      | some x =>
      rw [f] at e
      cases c : x.lack.isEmpty && C.faces.all (agree x) with
      | false => simp only [c] at e; cases e
      | true =>
      simp only [c] at e
      obtain ⟨d₁, d₂⟩ := Bool.and_eq_true_iff.mp c
      have h := of_every ((Bool.false_or _).symm.trans h) x (List.mem_of_getElem? f)
      rw [d₁, to_every d₂] at h
      exact way_seen s _ _ e h
    · intro e h
      cases f : (faces a)[i]? with
      | none => rw [f] at e; cases e
      | some x =>
      rw [f] at e
      cases c : C.gives ms j x && C.faces.all (agree x) with
      | false => simp only [c] at e; cases e
      | true =>
      simp only [c] at e
      obtain ⟨d₁, d₂⟩ := Bool.and_eq_true_iff.mp c
      have h := of_every ((Bool.false_or _).symm.trans h) x (List.mem_of_getElem? f)
      rw [d₁, to_every d₂] at h
      exact way_seen s _ _ e h
    · intro e h
      exact way_seen s _ _ e h

/-! ## The classes -/

/-- The lists that have a field, as a number: bit `j` is list `j`. -/
def bits (n : Nat) : List Bool := [0, 1, 2, 3].map n.testBit

/-- The four arrangements. Their bounds are 1,957, 1,958, 1,959 and 1,960 tails, by `scripts/rep198/bounds.py all`. -/
def weak : List Absent.Kind := [[(4, 1), (5, 1), (6, 1)], [(2, 0), (3, 0), (4, 0)], [(1, 2), (3, 0), (4, 0)], [(2, 4), (3, 4), (4, 4)]]

/-- For each class, and each of the names 0 to 6, the lists that have the field and the table of its face (0 if the face doesn't count). By
`scripts/rep209/match.py lean`. -/
def classes : List (List (Nat × Nat)) := [
  [(0, 0), (0, 0), (0, 0), (0, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (0, 0), (0, 0), (8, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (0, 0), (8, 0), (4, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (0, 0), (8, 0), (8, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (0, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (0, 0), (13, 61), (14, 61), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (8, 0), (4, 0), (2, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (8, 0), (8, 0), (4, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (8, 0), (8, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (8, 0), (8, 0), (8, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (8, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (8, 0), (13, 61), (14, 61), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (12, 0), (10, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(0, 0), (12, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(1, 0), (15, 2), (14, 32), (15, 0), (15, 0), (3, 0), (13, 77)],
  [(8, 0), (4, 0), (2, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (4, 0), (10, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (4, 0), (10, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (4, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (4, 0), (13, 61), (14, 61), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (6, 0), (5, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (4, 0), (2, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (4, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (4, 0), (4, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (4, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (6, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (6, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (8, 0), (4, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (8, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (8, 0), (8, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (8, 0), (13, 61), (14, 61), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (12, 0), (3, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (12, 0), (6, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (12, 0), (6, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (12, 0), (10, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(8, 0), (12, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(9, 0), (15, 2), (14, 32), (15, 0), (15, 0), (3, 0), (13, 77)],
  [(12, 0), (10, 0), (5, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(12, 0), (10, 0), (6, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(12, 0), (12, 0), (3, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(12, 0), (12, 0), (10, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(12, 0), (12, 0), (10, 0), (6, 0), (15, 1), (15, 1), (15, 1)],
  [(12, 0), (12, 0), (10, 0), (10, 0), (15, 1), (15, 1), (15, 1)],
  [(12, 0), (12, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(13, 12), (15, 2), (14, 32), (15, 0), (15, 0), (1, 0), (1, 0)],
  [(13, 12), (15, 2), (14, 32), (15, 0), (15, 0), (1, 0), (9, 0)],
  [(13, 12), (15, 2), (14, 32), (15, 0), (15, 0), (9, 0), (5, 0)],
  [(13, 12), (15, 2), (14, 32), (15, 0), (15, 0), (9, 0), (9, 0)],
  [(13, 23), (14, 6), (15, 0), (15, 0), (15, 0), (2, 0), (0, 0)],
  [(13, 23), (14, 6), (15, 0), (15, 0), (15, 0), (2, 0), (8, 0)],
  [(13, 23), (14, 6), (15, 0), (15, 0), (15, 0), (2, 0), (12, 0)],
  [(13, 23), (14, 6), (15, 0), (15, 0), (15, 0), (10, 0), (0, 0)],
  [(13, 23), (14, 6), (15, 0), (15, 0), (15, 0), (10, 0), (4, 0)],
  [(13, 23), (14, 6), (15, 0), (15, 0), (15, 0), (10, 0), (8, 0)],
  [(13, 23), (14, 6), (15, 0), (15, 0), (15, 0), (10, 0), (12, 0)],
  [(13, 23), (14, 23), (15, 4), (15, 4), (15, 4), (3, 0), (0, 0)],
  [(13, 23), (14, 23), (15, 4), (15, 4), (15, 4), (3, 0), (8, 0)],
  [(13, 23), (14, 23), (15, 4), (15, 4), (15, 4), (3, 0), (12, 0)],
  [(13, 45), (14, 45), (3, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (1, 0), (0, 0)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (1, 0), (8, 0)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (1, 0), (12, 0)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (1, 0), (14, 77)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (9, 0), (0, 0)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (9, 0), (4, 0)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (9, 0), (6, 0)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (9, 0), (8, 0)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (9, 0), (12, 0)],
  [(14, 23), (1, 0), (15, 0), (15, 0), (15, 0), (9, 0), (14, 77)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (5, 0), (0, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (5, 0), (2, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (5, 0), (8, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (5, 0), (10, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (5, 0), (12, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (5, 0), (14, 77)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (9, 0), (0, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (9, 0), (4, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (9, 0), (6, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (9, 0), (8, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (9, 0), (12, 0)],
  [(14, 23), (9, 0), (15, 0), (15, 0), (15, 0), (9, 0), (14, 77)],
  [(14, 45), (1, 0), (1, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 45), (1, 0), (1, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 45), (1, 0), (9, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 45), (1, 0), (9, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 45), (9, 0), (5, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 45), (9, 0), (9, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 45), (9, 0), (9, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (0, 0), (0, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (0, 0), (0, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (0, 0), (8, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (0, 0), (8, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (0, 0), (8, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (0, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (4, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (4, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (4, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (6, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (6, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (6, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (8, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (8, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (8, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (8, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (12, 0), (10, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (12, 0), (10, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (12, 0), (10, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (12, 0), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (14, 62), (0, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (14, 62), (0, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (14, 62), (8, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (14, 62), (8, 0), (5, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (14, 62), (8, 0), (9, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (14, 62), (12, 0), (1, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (14, 62), (12, 0), (3, 0), (15, 1), (15, 1), (15, 1)],
  [(14, 62), (14, 62), (12, 0), (9, 0), (15, 1), (15, 1), (15, 1)]]

#guard classes.length = 117
-- each has three fields in all lists
#guard classes.all fun c => (c.filter (·.1 == 15)).length == 3

/-- The pattern of a class. -/
def masks (c : List (Nat × Nat)) : List (List Bool) := c.map fun x => bits x.1

/-- Its way through the check. -/
noncomputable def chosen (c : List (Nat × Nat)) : Option Chosen :=
  way (masks c) ((List.range 7).zip (c.map fun x => (bits x.1, x.2))) (masks c) ⟨[], [], []⟩

/-- Is this way there, with a weak arrangement and orders that fit? -/
noncomputable def isWeak (T : List Rule) (c : List (Nat × Nat)) : Bool := match chosen c with
  | some C => (weak.any fun k => sameFaces (tights C.faces) (numbered k)) && !C.unfit T
  | none => false

/-- **Each of the 117 classes allows a weak arrangement.** -/
theorem each_weak : classes.all (isWeak rules) = true := by decide +kernel

theorem all_named : (classes.all fun c => Nat.beq c.length 7) = true := by decide

/-- **The check can't exclude the four arrangements from any class**: what it accepts for a class holds for the faces of one of them. -/
theorem not_excluded {c : List (Nat × Nat)} (hc : c ∈ classes) {ok : List (Nat × Nat) → Bool} (h : allows rules ok (masks c) = true) :
    ∃ k ∈ weak, ok (numbered k) = true := by
  have w := List.all_eq_true.mp each_weak c hc
  unfold isWeak at w
  cases e : chosen c with
  | none => rw [e] at w; cases w
  | some C =>
  rw [e] at w
  obtain ⟨w, f⟩ := Bool.and_eq_true_iff.mp w
  obtain ⟨k, hk, s⟩ := List.any_eq_true.mp w
  have n : ((List.range 7).zip (c.map fun x => (bits x.1, x.2))).map (·.1) = List.range 7 :=
    List.map_fst_zip (by rw [List.length_map, Nat.eq_of_beq_eq_true (List.all_eq_true.mp all_named c hc), List.length_range]; exact Nat.le_refl 7)
  have h := way_seen (T := rules) (ok := ok) _ _ _ e (n.symm ▸ (Bool.and_eq_true_iff.mp h).2 :
    narrow rules ok (masks c) (((List.range 7).zip (c.map fun x => (bits x.1, x.2))).map (·.1)) (masks c) ⟨[], [], []⟩ = true)
  have f : C.unfit rules = false := by cases u : C.unfit rules with
    | false => rfl
    | true => rw [u] at f; cases f
  rw [f, Bool.or_false, sameFaces_eq s] at h
  exact ⟨k, hk, h⟩

/-! ## The strong arrangement -/

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **If step REP198's arrangement were the only one of a pattern, all its tables would have 1,966 tails.** Here `kind_least` is used for a table of
which just the pattern is known. By `not_excluded` none of the 117 classes has this premise. -/
theorem least_of_kind {T : List Rule} (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs)
    (P : Passes ws (wanted xs) xs) (hn : ∀ w ∈ ws, w.Nodup) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs)
    (h : allows T (fun l => [kind].any fun k => sameFaces l (numbered k)) (pattern ys rs) = true) : 1966 ≤ ws.length := by
  obtain ⟨g, i, _, k, hk, t⟩ := has_kind known E hx h₇ h₄ ne hy (by decide +kernel) h
  exact REP198.kind_least hx h₇ all P hn i (List.mem_singleton.mp hk ▸ t)

/-- The pairs of a table never form a cycle. So its tight faces are in one order, and step REP198's arrangements with a cycle don't occur. -/
theorem no_cycle (E : Extras ws xs rs) (hx : xs.Nodup) (long : ∀ r ∈ rs, 4 ≤ r.length) {x y z : α} (h₁ : [x, y] ∈ ws) (h₂ : [y, z] ∈ ws) :
    [z, x] ∉ ws := fun h₃ => by
  have L := E.surplus.line hx E.empty fun r hr => ⟨(E.clean r hr).1, long r hr⟩
  have hx' := E.surplus.over _ h₁ x List.mem_cons_self
  have hy := E.surplus.over _ h₂ y List.mem_cons_self
  have hz := E.surplus.over _ h₃ z List.mem_cons_self
  exact (L.one z hz x hx' (E.surplus.pair_ne h₃)).2 ⟨h₃, L.trans x hx' y hy z hz h₁ h₂⟩

end

/-- A class that allows step REP198's strong arrangement: four lists with just the three common fields between the others. -/
def strong : List (Nat × Nat) := [(0, 0), (0, 0), (15, 5), (15, 0), (15, 3), (0, 0), (0, 0)]

/-- **A matched case**: the pattern `456 | 456 | 456 | 456` allows the strong arrangement. -/
theorem strong_too : ((chosen strong).any fun C => sameFaces (tights C.faces) (numbered kind) && !C.unfit rules) = true := by decide +kernel

/-- **But this class is one of the 117**, so it allows a weak one too. -/
theorem strong_weak : ((classes.filter (isWeak rules)).any fun c =>
    Nat.beq (c.filter (·.1 == 0)).length 4 && Nat.beq (c.filter (·.1 == 15)).length 3) = true := by decide +kernel

/-- **Tables that don't agree are refused**: the same way with the table 1 in place of 5 for the field 2. -/
theorem wrong_way : chosen [(0, 0), (0, 0), (15, 1), (15, 0), (15, 3), (0, 0), (0, 0)] = none := by decide +kernel

end Cleap.Tests.REP209
