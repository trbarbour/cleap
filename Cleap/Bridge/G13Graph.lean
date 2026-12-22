import Cleap.Bridge.GraphDecide
import Cleap.Bridge.G12Bindings

/-!
# Cleap.Bridge.G13Graph: a choice in the body after `free` bindings (step G13.3)

Tests of doc/TASK-G13.md: Y8 to Y10, H3, T5, T6, T7. The body's alternatives are read below the quantifiers
of the numbers before them, by the one reader of step G12. Within an alternative the guard and the result
read one number; a mutant that quantifies the guard's read apart states a larger relation (T5).
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)
open Cleap.Bridge.Graph

set_option guard_msgs.diff false
set_option linter.unusedVariables false

namespace Cleap.Bridge.G13Graph

/-! ## H3: after one and after two `free` bindings -/

/-- One number, read by both alternatives: up to 1, or two more than any. -/
@[logic] def oneF : N :=
  let y : N := free; (atom!(y ≤ 1) &> y) <|> N.succ (N.succ (N.succ y))

/--
info: #logic_graph Cleap.Bridge.G13Graph.oneF: no public input; private bindings: free y
observation: the result, of type N
oneF.graph: the graph, the results the query admits
oneF.graph_iff: the result v is in the graph exactly when ∃ y, y ≤ 1 ∧ v = Val.ofNat y ∨ v = Val.ofNat (y + 3) (nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph oneF

/-- **H3, one binding**, both halves: 2 is no result. -/
theorem oneF_iff (n : Nat) : selGraph oneF.sel oneF.body () (Val.ofNat n) ↔ n ≠ 2 := by
  rw [oneF.graph_iff]
  constructor
  · rintro ⟨y, h | h⟩ hn
    · have e := Fixed.num_of_eq h.2 (Fixed.numV?_ofNat n)
      have h := h.1
      omega
    · have e := Fixed.num_of_eq h (Fixed.numV?_ofNat n)
      omega
  · intro h
    by_cases hn : n ≤ 1
    · exact ⟨n, .inl ⟨hn, rfl⟩⟩
    · exact ⟨n - 3, .inr (congrArg Val.ofNat (by omega))⟩

/-- Two numbers. -/
@[logic] def twoF : N :=
  let y : N := free; let w : N := free; atom!(y ≤ 3) &> ((atom!(w ≤ y) &> y) <|> N.succ w)

/--
info: #logic_graph Cleap.Bridge.G13Graph.twoF: no public input; private bindings: free y, w
observation: the result, of type N
twoF.graph: the graph, the results the query admits
twoF.graph_iff: the result v is in the graph exactly when ∃ y w, y ≤ 3 ∧ (w ≤ y ∧ v = Val.ofNat y ∨ v = Val.ofNat (w + 1)) (nested existentials in binding order, one per private binder: y, w; step G9.1)
-/
#guard_msgs in
#logic_graph twoF

/-- A choice below a public input, beside a `free` binding: on numbers. -/
@[logic] def pubF : N :=
  let x : N := free; let y : N := free; (atom!(x ≤ y) &> y) <|> x

/--
info: #logic_graph Cleap.Bridge.G13Graph.pubF: public input x : N; private bindings: free y
observation: the result, of type N
pubF.graph: the graph, relating each public input to the results it admits
pubF.graph_iff: at the input x, the number v is in the graph exactly when ∃ y, x ≤ y ∧ v = y ∨ v = x (on numbers: nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph pubF public x

/-- A case on a private number is a choice by its value. -/
@[logic] def caseF : N :=
  let y : N := free
  match y with
  | .zero => N.succ N.zero
  | .succ p => N.succ (N.succ (N.succ p))

/--
info: #logic_graph Cleap.Bridge.G13Graph.caseF: no public input; private bindings: free y
observation: the result, of type N
caseF.graph: the graph, the results the query admits
caseF.graph_iff: the result v is in the graph exactly when ∃ y, y = 0 ∧ v = Val.ofNat 1 ∨ 1 ≤ y ∧ v = Val.ofNat (y - 1 + 3) (nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph caseF

/-- No private binding: the same reader, without a quantifier. -/
@[logic] def noneF : N :=
  let x : N := free; (atom!(x ≤ 1) &> x) <|> N.succ x

/--
info: #logic_graph Cleap.Bridge.G13Graph.noneF: public input x : N; private bindings: none
observation: the result, of type N
noneF.graph: the graph, relating each public input to the results it admits
noneF.graph_iff: at the input x, the result v is in the graph exactly when x ≤ 1 ∧ v = Val.ofNat x ∨ v = Val.ofNat (x + 1)
-/
#guard_msgs in
#logic_graph noneF public x

/-! ## T7: the maximum of two unknowns -/

@[logic] def maxF : N :=
  let a : N := free; let b : N := free; (atom!(b ≤ a) &> a) <|> (atom!(a ≤ b) &> b)

/--
info: #logic_graph Cleap.Bridge.G13Graph.maxF: no public input; private bindings: free a, b
observation: the result, of type N
maxF.graph: the graph, the results the query admits
maxF.graph_iff: the result v is in the graph exactly when ∃ a b, b ≤ a ∧ v = Val.ofNat a ∨ a ≤ b ∧ v = Val.ofNat b (nested existentials in binding order, one per private binder: a, b; step G9.1)
-/
#guard_msgs in
#logic_graph maxF

/-- **T7**: the statement that step M7.4 starts from. -/
example : type_of% @maxF.graph_iff = ∀ v : Val .nat,
    (selGraph maxF.sel maxF.body () v ↔
      ∃ a : Nat, ∃ b : Nat, (b ≤ a ∧ v = Val.ofNat a) ∨ (a ≤ b ∧ v = Val.ofNat b)) := rfl

/-- The numbers it gives: with the unknowns shown, the maximum of the two. -/
theorem maxF_iff (n : Nat) : selGraph maxF.sel maxF.body () (Val.ofNat n) ↔ ∃ a b, n = max a b := by
  rw [maxF.graph_iff]
  constructor
  · rintro ⟨a, b, h | h⟩ <;> have e := Fixed.num_of_eq h.2 (Fixed.numV?_ofNat n)
    · exact ⟨a, b, by rw [e, Nat.max_eq_left h.1]⟩
    · exact ⟨a, b, by rw [e, Nat.max_eq_right h.1]⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, b, ?_⟩
    rcases Nat.le_total b a with h | h
    · exact .inl ⟨h, by rw [Nat.max_eq_left h]⟩
    · exact .inr ⟨h, by rw [Nat.max_eq_right h]⟩

/-! ## T5: a guard's read quantified apart -/

/-- The brief's shape: up to 1 through the guard, or 7. -/
@[logic] def splitF : N :=
  let y : N := free; (atom!(y ≤ 1) &> y) <|> N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ N.zero))))))

/--
error: #logic_graph: the reader's mutant `split` states
  ∀ (v : Cleap.Source.Val✝ ?m✝),
    Cleap.Bridge.Graph.selGraph✝ Cleap.Bridge.G13Graph.splitF.sel✝ Cleap.Bridge.G13Graph.splitF.body✝ () v ↔
      ∃ y : Nat✝, (∃ y : Nat✝, (y : Nat✝) ≤ 1) ∧ v = Cleap.Source.Val.ofNat✝ y ∨ v = Cleap.Source.Val.ofNat✝ 7
and its proof is refused
-/
#guard_msgs in
set_option logic.graph.mutantSplitRead true in
#logic_graph splitF

/--
info: #logic_graph Cleap.Bridge.G13Graph.splitF: no public input; private bindings: free y
observation: the result, of type N
splitF.graph: the graph, the results the query admits
splitF.graph_iff: the result v is in the graph exactly when ∃ y, y ≤ 1 ∧ v = Val.ofNat y ∨ v = Val.ofNat 7 (nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph splitF

/-- What the mutant states of 5: it holds. -/
example : ∃ y : Nat, (∃ y : Nat, y ≤ 1) ∧ Val.ofNat 5 = Val.ofNat y ∨ Val.ofNat 5 = Val.ofNat 7 :=
  ⟨5, .inl ⟨⟨0, Nat.zero_le 1⟩, rfl⟩⟩

/-- The graph excludes it. -/
example : ¬ selGraph splitF.sel splitF.body () (Val.ofNat 5) := fun h => by
  obtain ⟨y, h | h⟩ := (splitF.graph_iff _).mp h
  · exact absurd (Fixed.num_of_eq (n := 5) h.2 rfl ▸ h.1) (by decide)
  · exact absurd h (by decide)

/-! ## T6, Y10: recognised through the environment, and proved empty -/

/-- `w` always fails through `z`, and `u` through both. -/
@[logic] def aliasF : N :=
  let z : N := failed; let w : N := z <|> z; let u : N := w <|> z; u

/--
info: #logic_graph Cleap.Bridge.G13Graph.aliasF: no public input; private bindings: choices w, u (2 roots); always failing z
observation: the result, of type N
aliasF.graph: the graph, the results the query admits
aliasF.graph_iff: no result is in the graph: every one would need the value of a binding that always fails
-/
#guard_msgs in
#logic_graph aliasF

theorem aliasF_empty (v : Val .nat) : ¬ selGraph aliasF.sel aliasF.body () v :=
  (aliasF.graph_iff v).mp

/-- The same bindings, unread: nothing is lost. -/
@[logic] def aliasU : N :=
  let y : N := free; let z : N := failed; let w : N := z <|> z; y

/--
info: #logic_graph Cleap.Bridge.G13Graph.aliasU: no public input; private bindings: free y; choice w (1 root); always failing z
observation: the result, of type N
aliasU.graph: the graph, the results the query admits
aliasU.graph_iff: the result v is in the graph exactly when ∃ y, v = Val.ofNat y (nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph aliasU

/-- An alternative that is a successor of a failing binding is not the undefined value: not read, and said
so (Y10: a refusal, not "empty"). -/
@[logic] def sucAlias : N :=
  let z : N := failed; let w : N := N.succ z <|> N.succ z; w

/--
info: #logic_graph Cleap.Bridge.G13Graph.sucAlias: no public input; private bindings: choice w (1 root); always failing z
observation: the result, of type N
sucAlias.graph: the graph, the results the query admits
Cleap.Bridge.G13Graph.sucAlias.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a shared choice whose alternatives are not numbers of the inputs (step G10.2)); the claims stay over the source term
-/
#guard_msgs in
#logic_graph sucAlias

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G13Graph.oneF_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms oneF_iff

/--
info: 'Cleap.Bridge.G13Graph.maxF.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms maxF.graph_iff

/--
info: 'Cleap.Bridge.G13Graph.aliasF_empty' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms aliasF_empty

end Cleap.Bridge.G13Graph
