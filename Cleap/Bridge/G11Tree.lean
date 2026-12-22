import Cleap.Bridge.GraphDecide

/-!
# Cleap.Bridge.G11Tree: a shared choice among more than two (step G11.4)

doc/TASK-G11.md Y6, Y7, Y9, H3, T3. `a <|> b <|> c` keeps its binary tree
(`Cleap.Bridge.ChoicePick.Alts`): one root for each binary decision, all of them reserved, and a path
demands only those it meets.

* **T3, Y7** (`triR`, `triL`): both associations of three have the same readable graph, proved from the
  two generated equivalences (`tri_same`). Nothing is claimed of the roots, the order of answers or
  the fuel.
* **T3** (`dup`): a duplicate alternative adds a decision and no result.
* **T3** (`failIn`, `failAll`): an alternative that fails contributes no number; a choice with no
  other alternative is read as the undefined value (step G12.1).
* **T3** (`nest`): a nested choice whose alternatives read an earlier shared choice.
* **H3** (`tree_one_value`, `tree_off`, `tree_fresh`, `tree_path`): one value for all reads, agreement
  off the decisions a path demands, and freshness.
* The number route (`numT`), the guarded pair (`nary`, refused at step G10.1).
* **Y9**: the shape readers on expressions they refuse, tested directly.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val Total Obs Derives Env)
open Cleap.Bridge.Graph (selGraph)
open Cleap.Bridge.ChoicePick (Alts)

namespace Cleap.Bridge.G11Tree

/-! ## T3, Y7: both associations of three -/

/-- `<|>` associates to the right. -/
@[logic] def triR : N × N :=
  let z : N := N.zero <|> N.succ N.zero <|> N.succ (N.succ N.zero); (z, z)

@[logic] def triL : N × N :=
  let z : N := (N.zero <|> N.succ N.zero) <|> N.succ (N.succ N.zero); (z, z)

/--
info: triR.source: the answers of `Cleap.Bridge.G11Tree.triR` are exactly the observations of its source term, registered as `source`:
  let z := 0 <|> (1 <|> 2); (z, z)
-/
#guard_msgs in
#logic_pair_source triR

/--
info: #logic_graph Cleap.Bridge.G11Tree.triR: no public input; private bindings: choice z (2 roots)
observation: the result, of type N × N
triR.graph: the graph, the results the query admits
triR.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1 ∨ z = 2) ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph triR

/--
info: #logic_graph Cleap.Bridge.G11Tree.triL: no public input; private bindings: choice z (2 roots)
observation: the result, of type N × N
triL.graph: the graph, the results the query admits
triL.graph_iff: the result v is in the graph exactly when ∃ z, ((z = 0 ∨ z = 1) ∨ z = 2) ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph triL

/--
info: triR.graph_iff : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  selGraph triR.sel triR.body () v ↔ ∃ z, (z = 0 ∨ z = 1 ∨ z = 2) ∧ v = (Val.ofNat z).pair (Val.ofNat z)
-/
#guard_msgs in
#check @triR.graph_iff

/--
info: triL.graph_iff : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  selGraph triL.sel triL.body () v ↔ ∃ z, ((z = 0 ∨ z = 1) ∨ z = 2) ∧ v = (Val.ofNat z).pair (Val.ofNat z)
-/
#guard_msgs in
#check @triL.graph_iff

/-- **Y7, reassociation**: the two graphs have the same results, by the two generated equivalences
and the associativity of `∨`. -/
theorem tri_same (v : Val (.pair .nat .nat)) :
    selGraph triR.sel triR.body () v ↔ selGraph triL.sel triL.body () v := by
  rw [triR.graph_iff, triL.graph_iff]
  exact exists_congr fun _ => and_congr_left' or_assoc.symm

-- The first decisions differ: `triR` decides `0` or the rest, `triL` the first two or `2`. Only the
-- readable graphs are claimed equal.
/--
info: triL.source: the answers of `Cleap.Bridge.G11Tree.triL` are exactly the observations of its source term, registered as `source`:
  let z := (0 <|> 1) <|> 2; (z, z)
-/
#guard_msgs in
#logic_pair_source triL

#guard_msgs (drop info) in
#logic_graph_sound triR
#guard_msgs (drop info) in
#logic_graph_covers triR
#guard_msgs (drop info) in
#logic_graph_sound triL
#guard_msgs (drop info) in
#logic_graph_covers triL

/--
info: #logic_derive_claims Cleap.Bridge.G11Tree.triR (from its source theorem triR.sourceA):
  certified: triR.certified
  sound: triR.sound
  covered: triR.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: triR.correct
-/
#guard_msgs in
#logic_derive_claims triR

/--
info: triR.coversAtRead : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  (∃ z, (z = 0 ∨ z = 1 ∨ z = 2) ∧ v = (Val.ofNat z).pair (Val.ofNat z)) →
    ∃ σ, Graph.Dom triR.ctx triR.iface σ ∧ Graph.LateRep triR.ctx defaultSchedule triR.L scalarView σ v
-/
#guard_msgs in
#check @triR.coversAtRead

/--
info: #logic_graph_decide Cleap.Bridge.G11Tree.triR: Cleap.Bridge.G11Tree.triR.has22: the result is in the graph (a witness among the 3 case(s) of the shared choice(s) [z], by `decide`)
-/
#guard_msgs in
#logic_graph_decide triR [] (.pair (.ofNat 2) (.ofNat 2)) as has22

/--
info: #logic_graph_decide Cleap.Bridge.G11Tree.triR: Cleap.Bridge.G11Tree.triR.no12: the result is not in the graph: excluded in each of the 3 case(s) of the shared choice(s) [z] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide triR [] (.pair (.ofNat 1) (.ofNat 2)) as no12

/--
info: #logic_graph_decide Cleap.Bridge.G11Tree.triL: Cleap.Bridge.G11Tree.triL.no02: the result is not in the graph: excluded in each of the 3 case(s) of the shared choice(s) [z] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide triL [] (.pair (.ofNat 0) (.ofNat 2)) as no02

/-! ## The mutant: a second read of the tree on a root of its own -/

@[logic] def triM : N × N :=
  let z : N := N.zero <|> N.succ N.zero <|> N.succ (N.succ N.zero); (z, z)

/--
error: #logic_pair_source: the shared binding 1 is realised on two roots ([1] and [1, 0])
-/
#guard_msgs in
set_option logic.pairSource.mutantSplitChoiceRoot true in
#logic_pair_source triM

-- The retry without the mutant; the long report names the tree and its roots.
/--
info: Cleap.Bridge.G11Tree.triM.source: one application of `Cleap.Bridge.SourceLevel.env_result_rule` (binding); realisation: binding 1: a shared choice of 3 alternatives, a tree of 2 binary decisions on [[1], [0]] for every read (`Real.tree`; step G11.4)
guard: none (nothing is posted or evaluated for it; step G11.1)
result: keeps the realisation
registered as `source`
Cleap.Bridge.G11Tree.triM.sourceA: the same, stated jointly (the program posts no atom), for `#logic_derive_claims`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source triM

/-! ## T3: a duplicate alternative -/

@[logic] def dup : N × N :=
  let z : N := N.zero <|> N.zero <|> N.succ N.zero; (z, z)

/--
info: #logic_graph Cleap.Bridge.G11Tree.dup: no public input; private bindings: choice z (2 roots)
observation: the result, of type N × N
dup.graph: the graph, the results the query admits
dup.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 0 ∨ z = 1) ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph dup

/-- The duplicate adds no result: the graph is the one of two alternatives. -/
theorem dup_two (v : Val (.pair .nat .nat)) : selGraph dup.sel dup.body () v ↔
    ∃ z, (z = 0 ∨ z = 1) ∧ v = (Val.ofNat z).pair (Val.ofNat z) := by
  rw [dup.graph_iff]
  exact exists_congr fun _ => and_congr_left' or_self_left

/--
info: #logic_graph_decide Cleap.Bridge.G11Tree.dup: Cleap.Bridge.G11Tree.dup.has00: the result is in the graph (a witness among the 3 case(s) of the shared choice(s) [z], by `decide`)
-/
#guard_msgs in
#logic_graph_decide dup [] (.pair (.ofNat 0) (.ofNat 0)) as has00

/-! ## T3: an alternative that fails -/

/-- The failing alternative is in the middle of the tree: it contributes no disjunct. -/
@[logic] def failIn : N × N :=
  let z : N := N.zero <|> (failed : N) <|> N.succ N.zero; (z, z)

/--
info: failIn.source: the answers of `Cleap.Bridge.G11Tree.failIn` are exactly the observations of its source term, registered as `source`:
  let z := 0 <|> (failed <|> 1); (z, z)
-/
#guard_msgs in
#logic_pair_source failIn

/--
info: #logic_graph Cleap.Bridge.G11Tree.failIn: no public input; private bindings: choice z (2 roots)
observation: the result, of type N × N
failIn.graph: the graph, the results the query admits
failIn.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph failIn

#guard_msgs (drop info) in
#logic_graph_sound failIn
#guard_msgs (drop info) in
#logic_graph_covers failIn

/--
info: #logic_graph_decide Cleap.Bridge.G11Tree.failIn: Cleap.Bridge.G11Tree.failIn.has11: the result is in the graph (a witness among the 2 case(s) of the shared choice(s) [z], by `decide`)
-/
#guard_msgs in
#logic_graph_decide failIn [] (.pair (.ofNat 1) (.ofNat 1)) as has11

/-- The failing alternative beside a result that doesn't read the choice: laziness keeps every
result. -/
@[logic] def failUnused : N × N :=
  let y : N := N.zero <|> N.succ N.zero; let _z : N := (failed : N) <|> y; (y, y)

/--
info: #logic_graph Cleap.Bridge.G11Tree.failUnused: no public input; private bindings: choices y, _z (2 roots)
observation: the result, of type N × N
failUnused.graph: the graph, the results the query admits
failUnused.graph_iff: the result v is in the graph exactly when ∃ y, (y = 0 ∨ y = 1) ∧ ∃ _z, _z = y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (nested existentials in binding order, one per private binder: y, _z; step G9.1)
-/
#guard_msgs in
#logic_graph failUnused

/-- Every alternative fails, and the result doesn't read the choice: it still has the results `(0, 0)`
and `(1, 1)`, so `∃ z` over no numbers would be wrong. The readable graph leaves `_z` out: it is the undefined value,
and nothing reads it (step G12.1; the converse case is in `Cleap.Bridge.G12Undef`). -/
@[logic] def failAll : N × N :=
  let y : N := N.zero <|> N.succ N.zero; let _z : N := (failed : N) <|> (failed : N); (y, y)

/--
info: #logic_graph Cleap.Bridge.G11Tree.failAll: no public input; private bindings: choice y (1 root); always failing _z (1 root)
observation: the result, of type N × N
failAll.graph: the graph, the results the query admits
failAll.graph_iff: the result v is in the graph exactly when ∃ y, (y = 0 ∨ y = 1) ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph failAll

/-! ## T3: a nested choice that reads an earlier binding -/

@[logic] def nest : N × N :=
  let a : N := N.zero <|> N.succ N.zero
  let z : N := a <|> N.succ a <|> N.zero
  (z, a)

/--
info: nest.source: the answers of `Cleap.Bridge.G11Tree.nest` are exactly the observations of its source term, registered as `source`:
  let a := 0 <|> 1; let z := a <|> ((a + 1) <|> 0); (z, a)
-/
#guard_msgs in
#logic_pair_source nest

/--
info: #logic_graph Cleap.Bridge.G11Tree.nest: no public input; private bindings: choices a, z (3 roots)
observation: the result, of type N × N
nest.graph: the graph, the results the query admits
nest.graph_iff: the result v is in the graph exactly when ∃ a, (a = 0 ∨ a = 1) ∧ ∃ z, (z = a ∨ z = a + 1 ∨ z = 0) ∧ v = Val.pair (Val.ofNat z) (Val.ofNat a) (nested existentials in binding order, one per private binder: a, z; step G9.1)
-/
#guard_msgs in
#logic_graph nest

#guard_msgs (drop info) in
#logic_graph_sound nest
#guard_msgs (drop info) in
#logic_graph_covers nest

/--
info: #logic_graph_decide Cleap.Bridge.G11Tree.nest: Cleap.Bridge.G11Tree.nest.has21: the result is in the graph (a witness among the 6 case(s) of the shared choice(s) [a,
 z], by `decide`)
-/
#guard_msgs in
#logic_graph_decide nest [] (.pair (.ofNat 2) (.ofNat 1)) as has21

-- `z = succ a` and the pair's `a` are one decision of `a`: `(2, 0)` is excluded.
/--
info: #logic_graph_decide Cleap.Bridge.G11Tree.nest: Cleap.Bridge.G11Tree.nest.no20: the result is not in the graph: excluded in each of the 6 case(s) of the shared choice(s) [a,
 z] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide nest [] (.pair (.ofNat 2) (.ofNat 0)) as no20

/-- A nested choice over a deterministic binding of a `free` one (a readable graph since step G12.5). -/
@[logic] def nestDet : N × N :=
  let y : N := free; let d : N := N.succ y
  let z : N := y <|> d <|> N.succ d
  (z, y)

/--
info: #logic_graph Cleap.Bridge.G11Tree.nestDet: no public input; private bindings: free y; deterministic d; choice z (2 roots)
observation: the result, of type N × N
nestDet.graph: the graph, the results the query admits
nestDet.graph_iff: the result v is in the graph exactly when ∃ y z, (z = y ∨ z = y + 1 ∨ z = y + 2) ∧ v = Val.pair (Val.ofNat z) (Val.ofNat y) (nested existentials in binding order, one per private binder: y, z; step G9.1)
-/
#guard_msgs in
#logic_graph nestDet

/-! ## The number route, and the guarded pair -/

@[logic] def numT : N :=
  let x : N := free; let z : N := x <|> N.succ x <|> N.zero; atom!(x ≤ 3) &> z

/--
info: #logic_graph Cleap.Bridge.G11Tree.numT: public input x : N; private bindings: choice z (2 roots)
observation: the result, of type N
numT.graph: the graph, relating each public input to the results it admits
numT.graph_iff: at the input x, the result v is in the graph exactly when ∃ z, (z = x ∨ z = x + 1 ∨ z = 0) ∧ x ≤ 3 ∧ v = Val.ofNat z (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph numT public x

#guard_msgs (drop info) in
#logic_graph_sound numT
#guard_msgs (drop info) in
#logic_graph_covers numT

/--
info: #logic_graph_decide Cleap.Bridge.G11Tree.numT: Cleap.Bridge.G11Tree.numT.has3: the result is in the graph at the input (a witness among the 3 case(s) of the shared choice(s) [z], by `decide`)
-/
#guard_msgs in
#logic_graph_decide numT [2] (.ofNat 3) as has3

/-- Three alternatives under a guard on a public pair, refused at step G10.1. -/
@[logic] def nary : N × N :=
  let p : N × N := free; let z : N := N.zero <|> N.succ N.zero <|> N.succ (N.succ N.zero)
  atom!(p.1 ≤ p.2) &> (z, z)

/--
info: nary.sourceA: the answers of `Cleap.Bridge.G11Tree.nary` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let z := 0 <|> (1 <|> 2); atom!(p.1 ≤ p.2) &> (z, z)
-/
#guard_msgs in
#logic_pair_source nary

/--
info: #logic_graph Cleap.Bridge.G11Tree.nary: public input p : N × N; private bindings: choice z (2 roots)
observation: the result, of type N × N
nary.graph: the graph, relating each public input to the results it admits
nary.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1 ∨ z = 2) ∧ p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph nary public p

#guard_msgs (drop info) in
#logic_graph_sound nary
#guard_msgs (drop info) in
#logic_graph_covers nary

/-! ## H3: the tree's laws, on `z := 0 ? (1 ? 2)` -/

/-- The tree of `triR`'s choice, on the roots `[0]` and `[1]`. -/
def triTree : Alts (Γ := []) (.choice .nzero (.choice (.succ .nzero) (.succ (.succ .nzero)))) :=
  .node [0] (.leaf .nzero) (.node [1] (.leaf (.succ .nzero)) (.leaf (.succ (.succ .nzero))))

/-- A valuation that decides `a` at `[0]` and `b` everywhere else. -/
def two (a b : Nat) : KicsLean.Valuation := fun i =>
  if i = .prog [0] then .app a [] else .app b []

/-- **Y6, reserved and demanded**: both roots are reserved; the path to `0` demands the first only. -/
theorem tree_path : triTree.roots = [[0], [1]] ∧ triTree.demanded (two 0 1) = [[0]] ∧
    triTree.demanded (two 1 0) = [[0], [1]] := ⟨rfl, rfl, rfl⟩

/-- **H3, agreement off the footprint**: on the path to `0`, the root `[1]` (reserved, not demanded)
may hold anything. -/
theorem tree_off (b : Nat) : triTree.val (two 0 b) .nil = triTree.val (two 0 1) .nil := rfl

/-- **H3, one value for all reads**: a results pair `(z, z)` over the tree has equal fields, in any
environment the telescope derives. -/
theorem tree_one_value {u w : Val .nat}
    (d : Derives .nil (.let_ (.choice .nzero (.choice (.succ .nzero) (.succ (.succ .nzero))))
      (.pair (.var .here) (.var .here))) (.pair u w)) (hu : Total u) (hw : Total w) : u = w := by
  obtain ⟨ρ, -, hd⟩ := ((Cleap.Bridge.Graph.Tele.nil.tree triTree).derives_wrap_iff
    (.pair (.var .here) (.var .here)) .nil _).mp d
  match ρ, hd with
  | .cons _ _, hd =>
    rcases Derives.pair_iff.mp hd with h | ⟨v₁, v₂, e, h₁, h₂⟩
    · cases h
    · cases e
      rw [hu.le_eq (Derives.var_iff.mp h₁), hw.le_eq (Derives.var_iff.mp h₂)]

/-- **H3, freshness**: realising a value on the tree changes no root but its two. -/
theorem tree_fresh (w : Val .nat) (f : List Nat → KicsLean.GTerm) :
    triTree.asg .nil w f [2] = f [2] := triTree.asg_off .nil w f (by decide)

/--
info: 'Cleap.Bridge.G11Tree.tree_one_value' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms tree_one_value

/-! ## Y9: the shape readers, on expressions they refuse -/

section Readers

open Lean Meta Elab Cleap.Meta.PairEnvEmit

/-- `jnodeRead` on the term `t`, for the choice `0 ? (1 ? failed)` as binding 1. -/
def readAs (t : Term.TermElabM Expr) : Term.TermElabM Unit := do
  let sh ← IO.mkRef #[none]
  let ch : JChoice := ⟨.det none 0, .choice (.det none 1) .failed⟩
  let (p, rs, _, _) ← jnodeRead sh #[none] #[some ch] 0 ch (← t)
  logInfo m!"root {p}, reserved {rs}"

/-- A runtime term of `N.L`, elaborated. -/
def tm (s : Term.TermElabM (TSyntax `term)) : Term.TermElabM Expr := do
  let e ← Term.elabTermEnsuringType (← s) (mkConst ``N.L)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

-- The expected tree.
/--
info: root [0], reserved [[0], [1]]
-/
#guard_msgs in
#eval readAs (tm `(Cleap.choice2 (.prog [0]) (fun _ => N.L.zero)
  (fun _ => Cleap.choice2 (.prog [1]) (fun _ => N.L.succ N.L.zero) (fun _ => KicsLean.NonDet.fail))))

-- Not a choice.
/--
error: #logic_pair_source: a read of the shared choice 1 whose shared term is not a binary choice:
  L.zero
-/
#guard_msgs in
#eval readAs (tm `(N.L.zero))

-- A choice off a root.
/--
error: #logic_pair_source: a read of the shared choice 1 whose choice is not on a root:
  choice2 (KicsLean.ID.arg 1 (KicsLean.ID.prog [0])) (fun x => L.zero) fun x => L.zero
-/
#guard_msgs in
#eval readAs (tm `(Cleap.choice2 (.arg 1 (.prog [0])) (fun _ => N.L.zero) (fun _ => N.L.zero)))

-- An alternative where the source has a nested choice.
/--
error: #logic_pair_source: a read of the shared choice 1 whose shared term is not a binary choice:
  L.zero
-/
#guard_msgs in
#eval readAs (tm `(Cleap.choice2 (.prog [0]) (fun _ => N.L.zero) (fun _ => N.L.zero)))

-- A number where the source fails.
/--
error: #logic_pair_source: a failing alternative of the shared choice 1 whose shared term is not a failure:
  L.zero
-/
#guard_msgs in
#eval readAs (tm `(Cleap.choice2 (.prog [0]) (fun _ => N.L.zero)
  (fun _ => Cleap.choice2 (.prog [1]) (fun _ => N.L.succ N.L.zero) (fun _ => N.L.zero))))

-- The wrong numeral.
/--
error: #logic_pair_source: an alternative of the shared choice 1 whose shared term is not the numeral it reads:
  L.zero.succ
-/
#guard_msgs in
#eval readAs (tm `(Cleap.choice2 (.prog [0]) (fun _ => N.L.succ N.L.zero)
  (fun _ => Cleap.choice2 (.prog [1]) (fun _ => N.L.succ N.L.zero) (fun _ => KicsLean.NonDet.fail))))

end Readers

end Cleap.Bridge.G11Tree
