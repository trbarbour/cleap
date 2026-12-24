import Cleap.Bridge.REP4Store

/-!
# Cleap.Tests.REP4Store: clients and controls of the store model (step REP4)

doc/TASK-REP4.md, part 2 and "Controls and decision". Keys here are `x` and `y`, and values are numbers.
-/

namespace Cleap.Tests.REP4Store

open Cleap.REP4

inductive Key where
  | x
  | y
  deriving DecidableEq, Repr

open Key

/-- The two enumerations, in opposite orders. -/
def xy : Enumeration Key := ⟨[x, y], by decide, fun k => by cases k <;> decide⟩
def yx : Enumeration Key := ⟨[y, x], by decide, fun k => by cases k <;> decide⟩

abbrev L : Store Key Nat := lists Key Nat
abbrev T : Store Key Nat := tables Key Nat

/-! ## Two clients, on every related pair of states -/

section Clients

variable {K : Type} [DecidableEq K]

/-- Read, change, read again: count the key up, or start it at 1 if it is absent. -/
def bump (k : K) : Client K Nat (Option Nat) := .ask k fun
  | none => .put k 1 (.ask k .done)
  | some v => .put k (v + 1) (.ask k .done)

/-- Two updates and a read. The keys may coincide. -/
def twice {V : Type} (j k i : K) (v w : V) : Client K V (Option V) := .put j v (.put k w (.ask i .done))

/-- Two writes to one key, and a read that decides the rest: which key is written, and what. -/
def adaptive (j k : K) : Client K Nat (Option Nat) := .put j 2 <| .put j 3 <| .ask j fun
  | some 3 => .put k 5 (.ask j .done)
  | _ => .ask k .done

/-- **Both are instances of the client theorem**, for any lawful stores and any states that agree. -/
theorem bump_same {S S' : Store K Nat} (h : Lawful S) (h' : Lawful S') (k : K) {s s'} (a : Agree S S' s s') :
    SameRun S S' (run S (bump k) s) (run S' (bump k) s') := run_agree (h.closed h') _ _ _ a

theorem twice_same {V : Type} {S S' : Store K V} (h : Lawful S) (h' : Lawful S') (j k i : K) (v w : V) {s s'}
    (a : Agree S S' s s') : SameRun S S' (run S (twice j k i v w) s) (run S' (twice j k i v w) s') :=
  run_agree (h.closed h') _ _ _ a

/-- What they return, by the laws alone: the last write to the key counts, for coincident keys too. -/
theorem twice_value {V : Type} {S : Store K V} (h : Lawful S) (j k i : K) (v w : V) (s : S.State) :
    (run S (twice j k i v w) s).value = if i = k then some w else if i = j then some v else S.lookup s i := by
  show S.lookup (S.update k w (S.update j v s)) i = _
  split
  · rename_i e; subst e; exact h.same i w _
  · rename_i e
    refine (h.others k w _ i e).trans ?_
    split
    · rename_i e; subst e; exact h.same i v s
    · rename_i e; exact h.others j v s i e

omit [DecidableEq K] in
theorem bump_value {S : Store K Nat} (h : Lawful S) (k : K) (s : S.State) :
    (run S (bump k) s).value = some ((S.lookup s k).getD 0 + 1) := by
  unfold bump run
  cases S.lookup s k with
  | none => exact h.same k 1 s
  | some v => exact h.same k (v + 1) s

end Clients

/-- Both branches of `bump`, with the reads in order. -/
example : (run L (bump x) []).reads = [(x, none), (x, some 1)] := by decide
example : (run L (bump x) (hidden x 1 7)).reads = [(x, some 1), (x, some 2)] := by decide

/-- **An adaptive read after two writes to a key that has a shadow already.** The answers don't show it. -/
example : (run L (adaptive x y) (hidden x 1 7)).reads = [(x, some 3), (x, some 3)] := by decide
example : (run T (adaptive x y) (toTable (hidden x 1 7))).reads = [(x, some 3), (x, some 3)] := by decide
example : (run L (adaptive x x) (hidden x 1 7)).reads = [(x, some 3), (x, some 5)] := by decide
/-- The last list keeps the five bindings of `x`; the store that deletes keeps one. -/
example : (run L (adaptive x x) (hidden x 1 7)).final = [(x, 5), (x, 3), (x, 2), (x, 1), (x, 7)] := rfl
example : (run (tidy Key Nat) (adaptive x x) (hidden x 1 7)).final = [(x, 5)] := rfl

/-! ## Edge cases, on every store, against answers written by hand -/

/-- Each client with the value that it returns from the empty store. -/
def cases : List (Client Key Nat (Option Nat) × Option Nat) := [
  (.ask x .done, none),                                          -- empty
  (twice x x x 4 4, some 4),                                     -- the same write twice
  (twice x x x 1 2, some 2),                                     -- overwritten
  (.put x 1 (twice x x x 2 3), some 3),                          -- overwritten twice
  (twice x x y 1 2, none),                                       -- an unrelated key, and a missing answer
  (twice x y x 1 2, some 1),
  (twice y x x 1 2, some 2),
  (bump x, some 1),
  (.put y 8 (bump x), some 1),
  (.put x 8 (bump x), some 9),
  (adaptive x y, some 3),
  (adaptive x x, some 5)]

def passes (S : Store Key Nat) : List Bool := cases.map fun (c, a) => decide ((run S c S.empty).value = a)

#guard (passes L).all id
#guard (passes T).all id
#guard (passes (tidy Key Nat)).all id
#guard (passes (normals xy Nat)).all id
#guard (passes (normals yx Nat)).all id

/-! ## Control: a shadow -/

example : Agree L L (bare x 1) (hidden x 1 7) := hidden_agree x 1 7
/-- So no client separates the two lists, by value, reads or final state. -/
theorem shadow_unseen {A : Type} (c : Client Key Nat A) :
    SameRun L L (run L c (bare x 1)) (run L c (hidden x 1 7)) :=
  run_agree (lists_lawful.closed lists_lawful) c _ _ (hidden_agree x 1 7)
example : (bare x 1).length ≠ (hidden x 1 7).length := by decide
example : ¬ ∃ g : (Key → Option Nat) → List (Key × Nat), ∀ s, g (toTable s) = s := no_raw_inverse x 1

/-- **An observer of the raw history**: all values of a key, the newest first. Lookup is its head. -/
def history (s : List (Key × Nat)) (k : Key) : List Nat := (s.filter (·.1 = k)).map Prod.snd

theorem find_head : ∀ (s : List (Key × Nat)) (k : Key), find s k = (history s k).head?
  | [], _ => rfl
  | (j, v) :: s, k => by
    by_cases e : k = j
    · subst e; rw [find_here]; simp [history]
    · rw [find_there e, find_head s k]; simp [history, Ne.symm e]

/-- It separates the two lists, though they agree. -/
example : history (bare x 1) x = [1] ∧ history (hidden x 1 7) x = [1, 7] := by decide

/-! ## Control: an update that appends -/

/-- The faulty update puts the new binding behind the old ones. -/
def appending : Store Key Nat := ⟨List (Key × Nat), [], find, fun k v s => s ++ [(k, v)]⟩

theorem find_append (s : List (Key × Nat)) (k : Key) (v : Nat) (j : Key) :
    find (s ++ [(k, v)]) j = (find s j).or (if j = k then some v else none) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨i, w⟩ := b
    simp only [List.cons_append, find]
    split
    · rfl
    · exact ih

/-- The law `same` fails at a live binding. -/
theorem appending_wrong : ¬ Lawful appending := fun h => absurd (h.same x 2 [(x, 1)]) (by decide)
/-- At an absent key it holds, so a test there passes. -/
theorem appending_absent (k : Key) (v : Nat) (s : List (Key × Nat)) (h : find s k = none) :
    appending.lookup (appending.update k v s) k = some v := by
  show find (s ++ [(k, v)]) k = _
  rw [find_append, h, ite_eq_left rfl]; rfl

/-- Lists and the faulty store part at the first overwriting, and `closed_iff` gives a client that sees it. -/
theorem appending_open : ¬ Closed L appending := fun h =>
  absurd (h x 2 [(x, 1)] [(x, 1)] (fun _ => rfl) x) (by decide)
example : (run L (twice x x x 1 2) []).value = some 2 ∧ (run appending (twice x x x 1 2) []).value = some 1 := by
  decide
/-- The five cases that overwrite fail; the others pass. -/
example : passes appending = [true, true, false, false, true, true, true, true, true, false, false, false] := by
  decide

/-- **Agreement isn't correctness.** Two copies of the faulty store simulate each other, though a law fails. -/
theorem appending_closed : Closed appending appending := fun k v s t a j => by
  refine (find_append s k v j).trans (.trans ?_ (find_append t k v j).symm)
  exact congrArg (Option.or · _) (a j)

/-! ## Control: `pop` -/

/-- Removing the first binding exposes 7 on one side and nothing on the other. -/
example : find (bare x 1).tail x = none ∧ find (hidden x 1 7).tail x = some 7 := by decide
example : ¬ ∃ p : (Key → Option Nat) → Key → Option Nat, ∀ s j, p (toTable s) j = toTable s.tail j :=
  no_table_pop x 1
/-- Removing every binding of `x` leaves nothing on both sides, and `y` alone. -/
example : deleteAll x (bare x 1) = [] ∧ deleteAll x (hidden x 1 7) = [] := by decide
example : deleteAll x [(x, 1), (y, 2), (x, 7)] = [(y, 2)] := by decide

/-! ## Control: the order of the enumeration -/

/-- The raw lists differ. -/
theorem orders_differ : normal xy [(y, 2), (x, 1)] = [(x, 1), (y, 2)] ∧
    normal yx [(y, 2), (x, 1)] = [(y, 2), (x, 1)] := by decide
/-- The lookups don't, and no client sees the difference. -/
theorem orders_unseen {A : Type} (c : Client Key Nat A) (s : List (Key × Nat)) :
    SameRun L L (run L c (normal xy s)) (run L c (normal yx s)) :=
  run_agree (lists_lawful.closed lists_lawful) c _ _ (normal_order xy yx s).1
/-- The number of bindings is the same too, since one list rearranges the other. -/
theorem orders_length (s : List (Key × Nat)) : (normal xy s).length = (normal yx s).length :=
  (normal_order xy yx s).2.length_eq
/-- An observer of the raw order tells them apart. -/
example : (normal xy [(y, 2), (x, 1)]).head? ≠ (normal yx [(y, 2), (x, 1)]).head? := by decide

/-! ## Control: two branches of a search

A client is one history. A search extends one state in two ways, and the second must not see what the first wrote. -/

/-- Both clients from one state. -/
def fork {V A : Type} (S : Store Key V) (c d : Client Key V A) (s : S.State) : A × A :=
  ((run S c s).value, (run S d s).value)
/-- The fault: the second client runs on the state that the first left. -/
def leaky {V A : Type} (S : Store Key V) (c d : Client Key V A) (s : S.State) : A × A :=
  ((run S c s).value, (run S d (run S c s).final).value)

theorem fork_agree {V A : Type} {S S' : Store Key V} (h : Closed S S') (c d : Client Key V A) {s s'}
    (a : Agree S S' s s') : fork S c d s = fork S' c d s' :=
  Prod.ext (run_agree h c s s' a).value (run_agree h d s s' a).value
example : fork L (twice x x x 1 1) (.ask x .done) [] = (some 1, none) ∧
    leaky L (twice x x x 1 1) (.ask x .done) [] = (some 1, some 1) := by decide

/-! ## Axioms -/

/-- info: 'Cleap.REP4.run_agree' does not depend on any axioms -/
#guard_msgs in #print axioms run_agree
/-- info: 'Cleap.REP4.closed_iff' does not depend on any axioms -/
#guard_msgs in #print axioms closed_iff
/-- info: 'Cleap.REP4.replay_unique' does not depend on any axioms -/
#guard_msgs in #print axioms replay_unique
/-- info: 'Cleap.REP4.client_direct' does not depend on any axioms -/
#guard_msgs in #print axioms client_direct
/-- info: 'Cleap.REP4.client_by_table' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms client_by_table
/-- info: 'Cleap.REP4.no_raw_inverse_pointwise' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_raw_inverse_pointwise
/-- info: 'Cleap.REP4.no_raw_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_raw_inverse
/-- info: 'Cleap.REP4.no_table_pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_table_pop
/-- info: 'Cleap.REP4.perm_of_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms perm_of_agree
/-- info: 'Cleap.REP4.normal_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normal_order

end Cleap.Tests.REP4Store
