import Cleap.Bridge.G12Bindings

/-!
# Cleap.Bridge.G12Same: one description, and the two routes compared (step G12.3)

Tests of doc/TASK-G12.md: Y5, H2. For each class of private binding, a pair program (read by the joint
route) and the number program with the same bindings (read by the number route): both realise one
description, and their graphs, projected to the observation `v ↦ (v, v)`, are equal by one theorem.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)
open Cleap.Bridge.Graph

set_option guard_msgs.diff false
set_option linter.unusedVariables false

namespace Cleap.Bridge.G12Same

/-! ## All four classes in one program -/

@[logic] def allP : N × N :=
  let y : N := free; let d : N := N.succ y
  let z : N := y <|> (failed : N) <|> N.succ d; let _w : N := (failed : N) <|> failed
  (z, z)

@[logic] def allN : N :=
  let y : N := free; let d : N := N.succ y
  let z : N := y <|> (failed : N) <|> N.succ d; let _w : N := (failed : N) <|> failed
  z

#guard_msgs (drop info) in
#logic_graph allP
#guard_msgs (drop info) in
#logic_graph allN

/--
info: #logic_graph_bindings Cleap.Bridge.G12Same.allP: allP.bindings, 4 private binding(s)
  y: free, held at the root [0]
  d: deterministic
  z: a shared choice, decided at [[2], [1]]
  _w: always fails, read as the undefined value (its decisions keep their roots [[3]])
allP.bindingsRead: the graph's route reads them so, proved from the telescope of its joint readers
-/
#guard_msgs in
#logic_graph_bindings allP

/--
info: #logic_graph_bindings Cleap.Bridge.G12Same.allN: allN.bindings, 4 private binding(s)
  y: free, held at the root [0]
  d: deterministic
  z: a shared choice, decided at [[2], [1]]
  _w: always fails, read as the undefined value (its decisions keep their roots [[3]])
allN.bindingsRead: the graph's route reads them so, proved from its source term
-/
#guard_msgs in
#logic_graph_bindings allN

/--
info: allP.bindingsRead : Bindings.Realises allP.ctx (Bindings.kinds allP.bindings) allP.body ∧
  (Bindings.roots (Bindings.kinds allP.bindings)).Nodup
-/
#guard_msgs in
#check @allP.bindingsRead

/--
info: 'Cleap.Bridge.G12Same.allP.bindingsRead' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms allP.bindingsRead

/--
info: 'Cleap.Bridge.G12Same.allN.bindingsRead' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms allN.bindingsRead

/-- **Y5**: the two routes realise the same description. -/
example : allP.bindings = allN.bindings := rfl

/-- **H2** on the four classes: one application of the general theorem. -/
theorem all_same (v : Val .nat) : selGraph allP.sel allP.body () (.pair v v) ↔
    selGraph allN.sel allN.body () v :=
  graph_diag (t := allP.body) (r := allN.body) (.let_ (.let_ (.let_ (.let_ (.pair _))))) () v

/-- The same through the two generated readings, which the two routes prove apart. -/
example (v : Val .nat) : (∃ y z, (z = y ∨ z = y + 2) ∧
      Val.pair v v = Val.pair (.ofNat z) (.ofNat z)) ↔
    ∃ y z, (z = y ∨ z = y + 2) ∧ v = .ofNat z :=
  (allP.graph_iff _).symm.trans ((all_same v).trans (allN.graph_iff v))

/--
info: 'Cleap.Bridge.G12Same.all_same' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms all_same

/-! ## A public input, and a guard -/

@[logic] def pubP : N × N :=
  let x : N := free; let z : N := x <|> N.succ x; (z, z)

@[logic] def pubN : N :=
  let x : N := free; let z : N := x <|> N.succ x; z

#guard_msgs (drop info) in
#logic_graph pubP public x
#guard_msgs (drop info) in
#logic_graph pubN public x

theorem pub_same (x : Nat) (v : Val .nat) :
    selGraph pubP.sel pubP.body (.ofNat x, ()) (.pair v v) ↔
      selGraph pubN.sel pubN.body (.ofNat x, ()) v :=
  graph_diag (s := pubN.sel) (t := pubP.body) (r := pubN.body) (.let_ (.pair _)) _ v

/-- Where a public root holds a number, the joint route and the number route decode it alike. -/
theorem numAt_pval {σ : KicsLean.Valuation} {p : List Nat} {x : Nat} (h : numAt σ p = Val.ofNat x) :
    Cleap.Bridge.PVal.pval σ (.hole (.prog p)) = Val.ofNat x := by
  have e : KicsLean.Semantics.sem (β := N) σ (KicsLean.NonDet.hole (.prog p) : Cleap.Std.N.L) =
      (KicsLean.N.L.sem σ (.hole (.prog p))).map Cleap.Std.N.L.ofVal := rfl
  unfold numAt Cleap.Bridge.PairEnv.valOf at h
  rw [e] at h
  have hs : KicsLean.N.L.semA σ (.hole (.prog p)) = KicsLean.N.L.sem σ (.hole (.prog p)) := rfl
  cases hd : KicsLean.N.L.sem σ (.hole (.prog p)) with
  | value b =>
    rw [hd] at h
    rw [(Cleap.Bridge.PVal.pval_iff σ _ b).mp (hs.trans hd), ← h]
    show Val.ofNat b = Cleap.Bridge.encN (Cleap.Std.N.L.ofVal b)
    clear hd h
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg Val.succ ih
  | fail => rw [hd] at h; cases x <;> exact nomatch h
  | cut => rw [hd] at h; cases x <;> exact nomatch h

/-- **H2 on one open term**: the number route's query and the joint route's (with the environment
generated for the pair program with the same input) are one relation, at every number `x`. -/
theorem routes_same (σ : KicsLean.Valuation) (x : Nat) (hx : numAt σ [0] = Val.ofNat x)
    (v : Val .nat) : pubN.graph.graph σ v ↔
      (envQuery (ifaceN pubN.pubs) pubP.env pubP.envReads pubN.body).graph σ v :=
  graph_routes_same pubN.pubs pubN.body pubP.env pubP.envReads
    (show Cleap.Source.Env.cons (numAt σ [0]) .nil =
        .cons (Cleap.Bridge.PVal.pval σ (.hole (.prog [0]))) .nil by rw [hx, numAt_pval hx]) v

/--
info: 'Cleap.Bridge.G12Same.routes_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms routes_same

/-! ## A query without a graph has no description -/

@[logic] def noGraph : N := let y : N := free; y

/--
error: #logic_graph_bindings: `Cleap.Bridge.G12Same.noGraph` has no graph: run `#logic_graph Cleap.Bridge.G12Same.noGraph` first
-/
#guard_msgs in
#logic_graph_bindings noGraph

/-! ## A binding outside the classes is described as such -/

@[logic] def other : N :=
  let y : N := free; let d : N := atom!(y ≤ 3) &> y; d

#guard_msgs (drop info) in
#logic_graph other

/--
info: #logic_graph_bindings Cleap.Bridge.G12Same.other: other.bindings, 2 private binding(s)
  y: free, held at the root [0]
  d: not described (it allocates in another way)
other.bindingsRead: the graph's route reads them so, proved from its source term
-/
#guard_msgs in
#logic_graph_bindings other

end Cleap.Bridge.G12Same
