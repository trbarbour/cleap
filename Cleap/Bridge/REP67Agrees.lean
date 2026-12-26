import Cleap.Bridge.REP55Read

/-!
# Cleap.Bridge.REP67Agrees: the count of a program that agrees with a source (step REP67, an experiment)

doc/TASK-LEAN-AFTER-811.md, "REP67"; doc/DESIGN.md D12, D23, D24, D42, Q22; doc/reports/REPORT-REP67.md. The counts of steps
REP35 to REP55 are about the translation of a source text. A query that the generator made has its own type and its own code.
Here is the last step between the two, for any lifted type `α` with the reference's bits behind it.

* `Agrees I q r`: the generated program `q` is the translation of `r`, at every fuel and supply. The client proves it once for
  its query. It says nothing about a run.
* **`searchAt_ref`**: the search of a lifted program is that of its reference program: the same maps, flags and nodes, and the
  values carried back. For every program and lifted type.
* **`Agrees.count`**: if `q` agrees with `r.read`, a program whose last step reads the result, then the shares of its answers `v`
  are the number of ways in which `r` gives `v`. Fuel is positive and the budget at least `r.nodes`, which is computed from the
  text. `Agrees.count_settled` is for a program that reads its result by itself.
* **`Agrees.closed`**: each answer that is counted is the value `true` or `false` itself.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP67

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35

variable {α : Type}

/-! ## The search of a lifted program -/

section Search

variable {ρ : Type} [Normalize ρ] (I : RefMaps α ρ)

/-- An answer of the reference, carried back. -/
def back (a : Answer ρ) : Answer α := ⟨I.ofRef a.value, a.map⟩

/-- A result of the reference, carried back. The flags and the number of nodes stay. -/
def carried (r : Result ρ) : Result α := ⟨r.answers.map (back I), r.flags, r.nodes⟩

theorem visit_ref (t : α) (D : DecisionMap) (r : Result ρ) :
    @visit α (Transport.normalize I) t D (carried I r) =
      ((visit (I.toRef t) D r).1, carried I (visit (I.toRef t) D r).2) := by
  refine Prod.ext (Transport.children_map D I.ofRef _) ?_
  show record D (carried I r) ((Normalize.probe D (I.toRef t)).map I.ofRef) = carried I (record D r _)
  cases Normalize.probe D (I.toRef t) <;> rfl

theorem bfs_ref (t : α) : ∀ (b : Nat) (front rest : List DecisionMap) (r : Result ρ),
    @bfs α (Transport.normalize I) t b front rest (carried I r) = carried I (bfs (I.toRef t) b front rest r)
  | 0, [], [], _ | 0, _ :: _, _, _ | 0, [], _ :: _, _ => rfl
  | b + 1, D :: front, rest, r => by
    show @bfs α (Transport.normalize I) t b front ((@visit α (Transport.normalize I) t D (carried I r)).1.reverse ++ rest)
      (@visit α (Transport.normalize I) t D (carried I r)).2 = _
    rw [visit_ref]; exact bfs_ref t b _ _ _
  | b + 1, [], rest, r => by
    unfold bfs
    split
    · rfl
    · rw [visit_ref]; exact bfs_ref t b _ _ _

/-- **The search of a lifted program is that of its reference program**, for every program, fuel and budget: the same maps in the
same order, the same flags and nodes, and the values carried back. -/
theorem searchAt_ref (q : Program α) (n budget : Nat) :
    @searchAt α (Transport.normalize I) q n budget = carried I (searchAt (fun n s => I.toRef (q n s)) n budget) := by
  have h := bfs_ref I (q n Supply.root) budget [[]] [] ⟨[], Flags.none, 0⟩
  unfold searchAt
  rw [show (⟨[], Flags.none, 0⟩ : Result α) = carried I ⟨[], Flags.none, 0⟩ from rfl, h]
  exact congrArg (fun l => Result.mk l _ _) List.map_reverse.symm

end Search

/-! ## Agreement of a generated program with a source -/

variable (I : RefIso α Bool.L)

/-- **The program `q` is the translation of the source `r`**, at every fuel and at every place in the supply. -/
def Agrees (q : Program α) (r : Raw 0) : Prop :=
  ∀ (n : Nat) (s : Supply), I.toRef (q n s) = (r.trans (.at s) n nobody 0).1

/-- The program `q` started at the place `s`. A round starts at the root, so this is how the count speaks of every place. -/
def started (q : Program α) (s : Supply) : Program α := fun n _ => q n s

/-- The bit of an answer. `Agrees.closed` says when it is the answer itself. -/
def bitOf (a : Answer α) : Bool := bit ⟨I.toRef a.value, a.map⟩

/-- The number of assignments of `W` that the answers `v` of a round stand for. -/
def total [Normalize α] (W : World) (q : Program α) (n budget : Nat) (v : Bool) : Nat :=
  shares W (occurrences (bitOf I) v (searchAt q n budget).answers)

theorem shares_back (W : World) (v : Bool) (l : List (Answer Bool.L)) :
    shares W (occurrences (bitOf I) v (l.map (back I.toRefMaps))) = shares W (occurrences bit v l) := by
  have e : ∀ a, bitOf I (back I.toRefMaps a) = bit a := fun a => congrArg (fun x => bit ⟨x, a.map⟩) (I.to_of a.value)
  unfold shares occurrences
  rw [List.filter_map, List.map_map]
  refine congrArg (fun p => ((l.filter p).map fun a => share W a.map).sum) (funext fun a => ?_)
  show decide (bitOf I (back I.toRefMaps a) = v) = _
  rw [e]

namespace Agrees

variable {I} {q : Program α} {r : Raw 0}

/-- The count of the lifted program is that of the translation, whatever it is. -/
theorem total_eq (h : Agrees I q r) (W : World) (s : Supply) (n budget : Nat) (v : Bool) :
    @total α I (Transport.normalize I.toRefMaps) W (started q s) n budget v =
      shares W (occurrences bit v (searchAt (r.runFrom (.at s) 0) n budget).answers) := by
  unfold total
  rw [searchAt_ref]
  refine (shares_back I W v _).trans ?_
  rw [show (fun n s' => I.toRef (started q s n s')) = r.runFrom (.at s) 0 from funext fun n => funext fun _ => h n s]

/-- **The count of a generated program whose last step reads the result.** `r` is the program before that step. No premise is
about the run. -/
theorem count (h : Agrees I q r.read) (s : Supply) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) (v : Bool) :
    @total α I (Transport.normalize I.toRefMaps) (r.world (.at s)) (started q s) (n + 1) budget v = r.ways v :=
  (h.total_eq _ s _ _ v).trans (r.count_read_from (.at s) 0 n hb v).symm

/-- The same for a program that reads its result by itself. The check `settled` is computed from the text. -/
theorem count_settled (h : Agrees I q r) (hS : r.settled = true) (s : Supply) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget)
    (v : Bool) : @total α I (Transport.normalize I.toRefMaps) (r.world (.at s)) (started q s) (n + 1) budget v = r.ways v :=
  (h.total_eq _ s _ _ v).trans (Raw.count_from (.at s) 0 hS n hb v).symm

/-- **The round visits all**: the flag for the node budget is clear, at every fuel. -/
theorem enough (h : Agrees I q r.read) (s : Supply) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) :
    (@searchAt α (Transport.normalize I.toRefMaps) (started q s) n budget).flags.budgetCut = false := by
  rw [searchAt_ref, show (fun n s' => I.toRef (started q s n s')) = r.read.runFrom (.at s) 0 from
    funext fun n => funext fun _ => h n s]
  exact Raw.enough_read (.at s) 0 r n hb

/-- **Each answer is the value `true` or `false` itself**, never an open bit, so `bitOf` invents nothing. -/
theorem closed (h : Agrees I q r) (hS : r.settled = true) (s : Supply) (n budget : Nat) :
    ∀ a ∈ (@searchAt α (Transport.normalize I.toRefMaps) (started q s) n budget).answers,
      a.value = I.ofRef (.ofBool (bitOf I a)) := by
  rw [searchAt_ref, show (fun n s' => I.toRef (started q s n s')) = r.runFrom (.at s) 0 from
    funext fun n => funext fun _ => h n s]
  intro a ha
  obtain ⟨⟨x, D⟩, hx, rfl⟩ := List.mem_map.mp ha
  rw [(searchAt_round _ n budget).1] at hx
  have hs : Settled (r.runFrom (.at s) 0 n Supply.root) := by
    rw [Raw.runFrom_eq]; exact Src.lift_settled (by rw [← settled_erase, r.erase_alloc]; exact hS) n
  show I.ofRef x = I.ofRef (.ofBool (bit ⟨I.toRef (I.ofRef x), D⟩))
  rw [I.to_of]
  rcases probe_settled hs ((round_honest _ budget).answers _ (List.mem_reverse.mp hx)) with rfl | rfl <;> rfl

end Agrees

end Cleap.REP67
