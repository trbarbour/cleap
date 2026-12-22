import Cleap.Bridge.GraphDecide

/-!
# Cleap.Bridge.G12Undef: a binding that always fails, in the readable graph (steps G12.1, G12.2, G12.5)

Tests of doc/TASK-G12.md: H1, T1, T2, T3, Y3, Y4, Y7. A binding whose every alternative fails is read as
the undefined value, with no quantifier. A result that doesn't read it stays, a result that reads it is
no result, and a branch that reads it loses its results and no others.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)
open Cleap.Bridge.Graph (selGraph)

set_option guard_msgs.diff false
set_option linter.unusedVariables false

namespace Cleap.Bridge.G12Undef

/-! ## T1: `(y, y)` beside a binding that always fails, and `(y, z)` that reads it -/

@[logic] def failAll : N × N :=
  let y : N := N.zero <|> N.succ N.zero; let _z : N := (failed : N) <|> (failed : N); (y, y)

/--
info: #logic_graph Cleap.Bridge.G12Undef.failAll: no public input; private bindings: choice y (1 root); always failing _z (1 root)
observation: the result, of type N × N
failAll.graph: the graph, the results the query admits
failAll.graph_iff: the result v is in the graph exactly when ∃ y, (y = 0 ∨ y = 1) ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph failAll

/--
info: failAll.graph_iff : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  selGraph failAll.sel failAll.body () v ↔ ∃ y, (y = 0 ∨ y = 1) ∧ v = (Val.ofNat y).pair (Val.ofNat y)
-/
#guard_msgs in
#check @failAll.graph_iff

/--
info: 'Cleap.Bridge.G12Undef.failAll.graph_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms failAll.graph_iff

/-- **T1**: the results are `(0, 0)` and `(1, 1)`. -/
theorem failAll_results (v : Val (.pair .nat .nat)) : selGraph failAll.sel failAll.body () v ↔
    v = .pair (.ofNat 0) (.ofNat 0) ∨ v = .pair (.ofNat 1) (.ofNat 1) := by
  rw [failAll.graph_iff]
  simp only [Cleap.Bridge.GraphRead.exists_choice_iff, Cleap.Bridge.GraphRead.exists_alt_iff]

/--
info: #logic_graph_decide Cleap.Bridge.G12Undef.failAll: Cleap.Bridge.G12Undef.failAll.no01: the result is not in the graph: excluded in each of the 2 case(s) of the shared choice(s) [y] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide failAll [] (.pair (.ofNat 0) (.ofNat 1)) as no01

#guard_msgs (drop info) in
#logic_graph_sound failAll
#guard_msgs (drop info) in
#logic_graph_covers failAll

/--
info: failAll.coversAtRead : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  (∃ y, (y = 0 ∨ y = 1) ∧ v = (Val.ofNat y).pair (Val.ofNat y)) →
    ∃ σ, Graph.Dom failAll.ctx failAll.iface σ ∧ Graph.LateRep failAll.ctx defaultSchedule failAll.L scalarView σ v
-/
#guard_msgs in
#check @failAll.coversAtRead

@[logic] def readsIt : N × N :=
  let y : N := N.zero <|> N.succ N.zero; let z : N := (failed : N) <|> (failed : N); (y, z)

-- Y4: "no result" is a claim, not a refusal.
/--
info: #logic_graph Cleap.Bridge.G12Undef.readsIt: no public input; private bindings: choice y (1 root); always failing z (1 root)
observation: the result, of type N × N
readsIt.graph: the graph, the results the query admits
readsIt.graph_iff: no result is in the graph: every one would need the value of a binding that always fails
-/
#guard_msgs in
#logic_graph readsIt

/--
info: readsIt.graph_iff : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)), selGraph readsIt.sel readsIt.body () v ↔ False
-/
#guard_msgs in
#check @readsIt.graph_iff

/--
info: #logic_graph_decide Cleap.Bridge.G12Undef.readsIt: Cleap.Bridge.G12Undef.readsIt.no00: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide readsIt [] (.pair (.ofNat 0) (.ofNat 0)) as no00

/-! ## T2: a demand in one branch only

`if c is 0 then 7 else z` is written with a guard on each alternative. The same program as a `match` is
paired since step A7 (`matched`, exactly 7). `cased` is a `match` whose successor branch reads its predecessor. -/

@[logic] def branch : N :=
  let c : N := N.zero <|> N.succ N.zero; let z : N := failed
  (atom!(c ≤ 0) &> N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ N.zero))))))) <|> (atom!(1 ≤ c) &> z)

-- The two mutants of T2: a reader that drops `z`, and one that quantifies over its numbers.
/--
error: #logic_graph: the reader's mutant `drop` states
  ∀ (v : Cleap.Source.Val✝ ?m✝),
    Cleap.Bridge.Graph.selGraph✝ Cleap.Bridge.G12Undef.branch.sel✝ Cleap.Bridge.G12Undef.branch.body✝ () v ↔
      ∃ c : Nat✝,
        (c = 0 ∨ c = 1) ∧
          ((c : Nat✝) ≤ 0 ∧ v = Cleap.Source.Val.ofNat✝ 7 ∨ (1 : Nat✝) ≤ c ∧ v = Cleap.Source.Val.ofNat✝ 0)
and its proof is refused
-/
#guard_msgs in
set_option logic.graph.mutantUndefined "drop" in
#logic_graph branch

/--
error: #logic_graph: the reader's mutant `quantify` states
  ∀ (v : Cleap.Source.Val✝ ?m✝),
    Cleap.Bridge.Graph.selGraph✝ Cleap.Bridge.G12Undef.branch.sel✝ Cleap.Bridge.G12Undef.branch.body✝ () v ↔
      ∃ c : Nat✝,
        (c = 0 ∨ c = 1) ∧
          ∃ z : Nat✝,
            False✝ ∧ ((c : Nat✝) ≤ 0 ∧ v = Cleap.Source.Val.ofNat✝ 7 ∨ (1 : Nat✝) ≤ c ∧ v = Cleap.Source.Val.ofNat✝ z)
and its proof is refused
-/
#guard_msgs in
set_option logic.graph.mutantUndefined "quantify" in
#logic_graph branch

-- The retry without a mutant.
/--
info: #logic_graph Cleap.Bridge.G12Undef.branch: no public input; private bindings: choice c (1 root); always failing z
observation: the result, of type N
branch.graph: the graph, the results the query admits
branch.graph_iff: the result v is in the graph exactly when ∃ c, (c = 0 ∨ c = 1) ∧ c ≤ 0 ∧ v = Val.ofNat 7 (nested existentials in binding order, one per private binder: c; step G9.1)
-/
#guard_msgs in
#logic_graph branch

/-- **T2**: exactly 7. -/
theorem branch_seven (v : Val .nat) : selGraph branch.sel branch.body () v ↔ v = .ofNat 7 := by
  rw [branch.graph_iff]
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · exact fun h => ⟨0, .inl rfl, Nat.le_refl _, h⟩

/-- The statement of the reader that drops `z` is false: it adds the result `0`. -/
theorem drop_false : ¬ ∀ v : Val .nat, selGraph branch.sel branch.body () v ↔
    ∃ c, (c = 0 ∨ c = 1) ∧ (c ≤ 0 ∧ v = .ofNat 7 ∨ 1 ≤ c ∧ v = .ofNat 0) := fun h =>
  absurd ((branch_seven (.ofNat 0)).mp ((h (.ofNat 0)).mpr
    ⟨1, .inr rfl, .inr ⟨Nat.le_refl _, rfl⟩⟩)) (by decide)

/-- The statement of the reader that quantifies over the numbers of `z` is false: it denies `7`. -/
theorem quantify_false : ¬ ∀ v : Val .nat, selGraph branch.sel branch.body () v ↔
    ∃ c, (c = 0 ∨ c = 1) ∧ ∃ z, False ∧ (c ≤ 0 ∧ v = .ofNat 7 ∨ 1 ≤ c ∧ v = .ofNat z) := fun h =>
  have ⟨_, _, _, h, _⟩ := (h (.ofNat 7)).mp ((branch_seven _).mpr rfl)
  h

#guard_msgs (drop info) in
#logic_graph_sound branch
#guard_msgs (drop info) in
#logic_graph_covers branch
/--
info: #logic_derive_claims Cleap.Bridge.G12Undef.branch:
  certified: branch.certified
  sound: branch.sound
  covered: branch.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: branch.correct
-/
#guard_msgs in
#logic_derive_claims branch

/-- **T2** as a `match` whose successor branch ignores the predecessor. Refused by the pairing when step
G12 was written; paired since step A7. -/
@[logic] def matched : N :=
  let c : N := N.zero <|> N.succ N.zero; let z : N := failed
  match c with | .zero => N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ N.zero)))))) | .succ _ => z

/--
info: #logic_graph Cleap.Bridge.G12Undef.matched: no public input; private bindings: choice c (1 root); always failing z
observation: the result, of type N
matched.graph: the graph, the results the query admits
matched.graph_iff: the result v is in the graph exactly when ∃ c, (c = 0 ∨ c = 1) ∧ c = 0 ∧ v = Val.ofNat 7 (nested existentials in binding order, one per private binder: c; step G9.1)
-/
#guard_msgs in
#logic_graph matched

/-- Exactly 7: at `c = 1` the selected branch has no result. -/
theorem matched_seven (v : Val .nat) : selGraph matched.sel matched.body () v ↔ v = .ofNat 7 := by
  rw [matched.graph_iff]
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · exact fun h => ⟨0, .inl rfl, rfl, h⟩
#guard_msgs (drop info) in
#logic_graph_sound matched
#guard_msgs (drop info) in
#logic_graph_covers matched

@[logic] def cased : N :=
  let c : N := N.zero <|> N.succ N.zero; let z : N := (failed : N) <|> failed
  match c with | .zero => N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ N.zero)))))) | .succ n => atom!(n ≤ 0) &> z

/--
info: #logic_graph Cleap.Bridge.G12Undef.cased: no public input; private bindings: choice c (1 root); always failing z (1 root)
observation: the result, of type N
cased.graph: the graph, the results the query admits
cased.graph_iff: the result v is in the graph exactly when ∃ c, (c = 0 ∨ c = 1) ∧ c = 0 ∧ v = Val.ofNat 7 (nested existentials in binding order, one per private binder: c; step G9.1)
-/
#guard_msgs in
#logic_graph cased

/--
info: #logic_graph_decide Cleap.Bridge.G12Undef.cased: Cleap.Bridge.G12Undef.cased.has7: the result is in the graph (a witness among the 2 case(s) of the shared choice(s) [c], by `decide`)
-/
#guard_msgs in
#logic_graph_decide cased [] (.ofNat 7) as has7

/--
info: #logic_graph_decide Cleap.Bridge.G12Undef.cased: Cleap.Bridge.G12Undef.cased.no0: the result is not in the graph: excluded in each of the 2 case(s) of the shared choice(s) [c] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide cased [] (.ofNat 0) as no0

/-- Both branches have results, and the successor branch reads the predecessor. -/
@[logic] def casedBoth : N :=
  let c : N := N.zero <|> N.succ (N.succ N.zero)
  match c with | .zero => N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ N.zero)))))) | .succ n => N.succ (N.succ n)

/--
info: #logic_graph Cleap.Bridge.G12Undef.casedBoth: no public input; private bindings: choice c (1 root)
observation: the result, of type N
casedBoth.graph: the graph, the results the query admits
casedBoth.graph_iff: the result v is in the graph exactly when ∃ c, (c = 0 ∨ c = 2) ∧ (c = 0 ∧ v = Val.ofNat 7 ∨ 1 ≤ c ∧ v = Val.ofNat (c - 1 + 2)) (nested existentials in binding order, one per private binder: c; step G9.1)
-/
#guard_msgs in
#logic_graph casedBoth

/--
info: #logic_graph_decide Cleap.Bridge.G12Undef.casedBoth: Cleap.Bridge.G12Undef.casedBoth.has3: the result is in the graph (a witness among the 2 case(s) of the shared choice(s) [c], by `decide`)
-/
#guard_msgs in
#logic_graph_decide casedBoth [] (.ofNat 3) as has3

/-- **Laziness**: the successor of the undefined value is a successor, so the case goes on and the branch
that doesn't read the predecessor has its result. -/
@[logic] def lazySucc : N :=
  let c : N := N.zero <|> N.succ N.zero; let z : N := failed; let d : N := N.succ z
  match d with | .zero => c | .succ n => (atom!(c ≤ 0) &> c) <|> (atom!(1 ≤ c) &> n)

/--
info: #logic_graph Cleap.Bridge.G12Undef.lazySucc: no public input; private bindings: deterministic d; choice c (1 root); always failing z
observation: the result, of type N
lazySucc.graph: the graph, the results the query admits
lazySucc.graph_iff: the result v is in the graph exactly when ∃ c, (c = 0 ∨ c = 1) ∧ c ≤ 0 ∧ v = Val.ofNat c (nested existentials in binding order, one per private binder: c; step G9.1)
-/
#guard_msgs in
#logic_graph lazySucc

/-! ## T3: a failing alternative beside one that doesn't fail: a choice, as in step G11 -/

@[logic] def failOne : N :=
  let z : N := (failed : N) <|> N.succ N.zero; z

/--
info: #logic_graph Cleap.Bridge.G12Undef.failOne: no public input; private bindings: choice z (1 root)
observation: the result, of type N
failOne.graph: the graph, the results the query admits
failOne.graph_iff: the result v is in the graph exactly when ∃ z, z = 1 ∧ v = Val.ofNat z (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph failOne

/-! ## A public input, and an atom over the binding -/

@[logic] def guarded : N :=
  let x : N := free; let z : N := failed; atom!(x ≤ z) &> x

/--
info: #logic_graph Cleap.Bridge.G12Undef.guarded: public input x : N; private bindings: always failing z
observation: the result, of type N
guarded.graph: the graph, relating each public input to the results it admits
guarded.graph_iff: at the input x, no result is in the graph: every one would need the value of a binding that always fails
-/
#guard_msgs in
#logic_graph guarded public x

@[logic] def besideFree : N :=
  let x : N := free; let y : N := free; let _z : N := (failed : N) <|> failed; atom!(x ≤ y) &> y

/--
info: #logic_graph Cleap.Bridge.G12Undef.besideFree: public input x : N; private bindings: free y; always failing _z (1 root)
observation: the result, of type N
besideFree.graph: the graph, relating each public input to the results it admits
besideFree.graph_iff: at the input x, the number v is in the graph exactly when ∃ y, x ≤ y ∧ v = y (on numbers: nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph besideFree public x

/-! ## Y7: a deterministic binding between an unknown and a choice, on the number route -/

@[logic] def nestDetN : N :=
  let x : N := free; let y : N := free; let d : N := N.succ y
  let z : N := y <|> d <|> N.succ d
  atom!(x ≤ z) &> z

/--
info: #logic_graph Cleap.Bridge.G12Undef.nestDetN: public input x : N; private bindings: free y; deterministic d; choice z (2 roots)
observation: the result, of type N
nestDetN.graph: the graph, relating each public input to the results it admits
nestDetN.graph_iff: at the input x, the result v is in the graph exactly when ∃ y z, (z = y ∨ z = y + 1 ∨ z = y + 2) ∧ x ≤ z ∧ v = Val.ofNat z (nested existentials in binding order, one per private binder: y, z; step G9.1)
-/
#guard_msgs in
#logic_graph nestDetN public x

/-! ## What stays refused, with its reason (Y2) -/

/-- Each alternative of `w` always fails, through the variable `z`: not recognised by syntax. -/
@[logic] def throughVar : N :=
  let y : N := N.zero <|> N.succ N.zero; let z : N := failed; let _w : N := z <|> z; y

/--
info: #logic_graph Cleap.Bridge.G12Undef.throughVar: no public input; private bindings: choices y, _w (2 roots); always failing z
observation: the result, of type N
throughVar.graph: the graph, the results the query admits
Cleap.Bridge.G12Undef.throughVar.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a shared choice whose alternatives are not numbers of the inputs (step G10.2)); the claims stay over the source term
-/
#guard_msgs in
#logic_graph throughVar

/-- A choice in the body after free bindings alone: no demand depends on an earlier choice. -/
@[logic] def freeOnly : N :=
  let y : N := free; let w : N := free; y <|> w

/--
info: #logic_graph Cleap.Bridge.G12Undef.freeOnly: no public input; private bindings: free y, w
observation: the result, of type N
freeOnly.graph: the graph, the results the query admits
Cleap.Bridge.G12Undef.freeOnly.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a result that is not built from the inputs (`choice`)); the claims stay over the source term
-/
#guard_msgs in
#logic_graph freeOnly

end Cleap.Bridge.G12Undef
