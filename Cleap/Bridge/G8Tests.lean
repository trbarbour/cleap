import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.TargetCompare
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G8Tests: a projection in a result (step G8.1)

doc/TASK-G8.md G8.1, H1–H3, C1, T1, T2; Fable's ruling on G8 (option A: the owner's open
projection). `(p.1, y)` with `p` bound directly to `free` lifts the projection in the result to
`Prod.L.fstO` (`Cleap/Std/ProdProj.lean`), which narrows the pair's sole constructor and returns the
field hole under the decision; in an `atom!` operand the projection stays the structural `fstP`.

* **C1**: `pqProj := let p := free; let y := free; atom!(p.1 ≤ y) &> (p.1, y)`, `p` public: the
  four deliveries of H2 (lift, source extraction, goodness, legality) with typing and keys, the
  source theorem, the graph, soundness and coverage, all generated.
* **Why `fstO`**: the structural projection in a result is not good (`fstP_result_not_good`).
* **T1**: both fields on unequal data (`(p.1, y)` and `(p.2, y)` differ at `p = (2, 7)`); a repeated
  field `(p.1, p.1)`; both fields `(p.1, p.2)` (two choices on one ID, Fable's ruling (2)).
* **T2, H3**: the lifted result demands no field (`pqProj_L`), and the source body derives an answer
  at a pair whose second field is undefined (`t2_partial`).
* **A projection with no atom on its pair** (`pqNoAt`): the evidence is generated; the joint route
  refuses the atom (it reads an atom on a field of a pair), as before step G8.
* **All public** (`pqAllPub`, `(p.2, p.1)`): G4's route, with its readable `graph_iff`.
-/

open Cleap.Std (N)
open Cleap.Std.N
open KicsLean (Valuation GoodS InScope Scope)
open Cleap.Source (Val Total Derives Le Env linVal)
open Cleap.Bridge.Graph (selGraph Dom pairAt LateRep CandRep)
open Cleap.Bridge (defaultSchedule scalarView)

namespace Cleap.Bridge.G8Tests

/-! ## Why the open projection: the structural one in a result is not good -/

/-- `mk (fstP p) y` at the empty scope: the field hole `.arg 0 [0]` is in scope only under a
decision on `[0]`, which nothing makes (P11's ruling 1). -/
theorem fstP_result_not_good :
    ¬ GoodS [] (Prod.L.mk (Prod.L.fstP (KicsLean.NonDet.hole (.prog [0]) : Prod.L Cleap.Std.N.L Cleap.Std.N.L))
      (KicsLean.NonDet.hole (.prog [1])) : Prod.L Cleap.Std.N.L Cleap.Std.N.L) := by
  intro h
  cases h with
  | mk ha _ =>
    rw [Prod.L.fstP_hole] at ha
    cases ha with
    | hole hi => exact absurd hi.2 (by simp)

/-! ## C1: `(p.1, y)` -/

/-- **The query of C1.** -/
@[logic] def pqProj : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (p.1, y)

/-- **H3 at run time**: the result narrows the pair's sole constructor and returns the field hole;
no field is demanded (the second field is never read). -/
theorem pqProj_L (n : Nat) : pqProj.L n KicsLean.Supply.root =
    Prod.L.guard (.prog [2])
      (.atom ⟨[(.arg 0 (.prog [0]), 1), (.prog [1], -1)], 0, .le⟩)
      (Prod.L.mk (Cleap.Std.N.L.choice (.prog [0]) [2] fun _ => Cleap.Std.N.L.hole (.arg 0 (.prog [0])))
        (Cleap.Std.N.L.hole (.prog [1]))) := by
  cases n <;> rfl

/--
info: pqProj: keys: pqProj.L.keys; key consistency: pqProj.keyCons
-/
#guard_msgs in
#logic_keys pqProj
/--
info: Cleap.Bridge.G8Tests.pqProj.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Tests.pqProj.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source pqProj
/--
info: #logic_graph Cleap.Bridge.G8Tests.pqProj: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: one, the number hole on [1] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Tests.pqProj.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G8Tests.pqProj.envReads`)
pqProj.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G8Tests.pqProj.sel,
 Cleap.Bridge.G8Tests.pqProj.body,
 Cleap.Bridge.G8Tests.pqProj.opened,
 Cleap.Bridge.G8Tests.pqProj.iface,
 Cleap.Bridge.G8Tests.pqProj.env,
 Cleap.Bridge.G8Tests.pqProj.envReads,
 Cleap.Bridge.G8Tests.pqProj.graph,
 Cleap.Bridge.G8Tests.pqProj.pubTyped,
 Cleap.Bridge.G8Tests.pqProj.graph_iff]
-/
#guard_msgs in
#logic_graph pqProj public p
/--
info: #logic_graph_sound Cleap.Bridge.G8Tests.pqProj: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_priv` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  pqProj.soundAtRead: the same, read through pqProj.graph_iff
  the closed soundness is `Cleap.Bridge.G8Tests.pqProj.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.pqProj.graphSound,
 Cleap.Bridge.G8Tests.pqProj.soundAt,
 Cleap.Bridge.G8Tests.pqProj.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound pqProj
/--
info: #logic_graph_covers Cleap.Bridge.G8Tests.pqProj at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_ext` to the joint readers, which keep the valuation (`Keeps`), with the extension `realises_priv` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  pqProj.coversAtRead: the same, read through pqProj.graph_iff
  the closed coverage is `Cleap.Bridge.G8Tests.pqProj.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.pqProj.graphCovers,
 Cleap.Bridge.G8Tests.pqProj.coversAt,
 Cleap.Bridge.G8Tests.pqProj.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers pqProj

/-- info: 'Cleap.Bridge.G8Tests.pqProj.coversAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pqProj.coversAt
/-- info: 'Cleap.Bridge.G8Tests.pqProj.soundAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pqProj.soundAt
/-- info: 'Cleap.Bridge.G8Tests.pqProj.sourceA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pqProj.sourceA

/-! ## T1: both fields on unequal data, a repeated field, both fields -/

@[logic] def pqSnd : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (p.2, y)
@[logic] def pqRep : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (p.1, p.1)
@[logic] def pqBoth : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (p.1, p.2)

/--
info: pqSnd: keys: pqSnd.L.keys; key consistency: pqSnd.keyCons
-/
#guard_msgs in
#logic_keys pqSnd
/--
info: Cleap.Bridge.G8Tests.pqSnd.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Tests.pqSnd.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source pqSnd
/--
info: #logic_graph Cleap.Bridge.G8Tests.pqSnd: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: one, the number hole on [1] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Tests.pqSnd.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G8Tests.pqSnd.envReads`)
pqSnd.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat p₂) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G8Tests.pqSnd.sel,
 Cleap.Bridge.G8Tests.pqSnd.body,
 Cleap.Bridge.G8Tests.pqSnd.opened,
 Cleap.Bridge.G8Tests.pqSnd.iface,
 Cleap.Bridge.G8Tests.pqSnd.env,
 Cleap.Bridge.G8Tests.pqSnd.envReads,
 Cleap.Bridge.G8Tests.pqSnd.graph,
 Cleap.Bridge.G8Tests.pqSnd.pubTyped,
 Cleap.Bridge.G8Tests.pqSnd.graph_iff]
-/
#guard_msgs in
#logic_graph pqSnd public p
/--
info: #logic_graph_sound Cleap.Bridge.G8Tests.pqSnd: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_priv` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  pqSnd.soundAtRead: the same, read through pqSnd.graph_iff
  the closed soundness is `Cleap.Bridge.G8Tests.pqSnd.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.pqSnd.graphSound,
 Cleap.Bridge.G8Tests.pqSnd.soundAt,
 Cleap.Bridge.G8Tests.pqSnd.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound pqSnd
/--
info: #logic_graph_covers Cleap.Bridge.G8Tests.pqSnd at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_ext` to the joint readers, which keep the valuation (`Keeps`), with the extension `realises_priv` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  pqSnd.coversAtRead: the same, read through pqSnd.graph_iff
  the closed coverage is `Cleap.Bridge.G8Tests.pqSnd.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.pqSnd.graphCovers,
 Cleap.Bridge.G8Tests.pqSnd.coversAt,
 Cleap.Bridge.G8Tests.pqSnd.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers pqSnd
/--
info: pqRep: keys: pqRep.L.keys; key consistency: pqRep.keyCons
-/
#guard_msgs in
#logic_keys pqRep
/--
info: Cleap.Bridge.G8Tests.pqRep.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Tests.pqRep.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source pqRep
/--
info: #logic_graph Cleap.Bridge.G8Tests.pqRep: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: one, the number hole on [1] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Tests.pqRep.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G8Tests.pqRep.envReads`)
pqRep.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₁) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G8Tests.pqRep.sel,
 Cleap.Bridge.G8Tests.pqRep.body,
 Cleap.Bridge.G8Tests.pqRep.opened,
 Cleap.Bridge.G8Tests.pqRep.iface,
 Cleap.Bridge.G8Tests.pqRep.env,
 Cleap.Bridge.G8Tests.pqRep.envReads,
 Cleap.Bridge.G8Tests.pqRep.graph,
 Cleap.Bridge.G8Tests.pqRep.pubTyped,
 Cleap.Bridge.G8Tests.pqRep.graph_iff]
-/
#guard_msgs in
#logic_graph pqRep public p
/--
info: #logic_graph_sound Cleap.Bridge.G8Tests.pqRep: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_priv` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  pqRep.soundAtRead: the same, read through pqRep.graph_iff
  the closed soundness is `Cleap.Bridge.G8Tests.pqRep.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.pqRep.graphSound,
 Cleap.Bridge.G8Tests.pqRep.soundAt,
 Cleap.Bridge.G8Tests.pqRep.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound pqRep
/--
info: #logic_graph_covers Cleap.Bridge.G8Tests.pqRep at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_ext` to the joint readers, which keep the valuation (`Keeps`), with the extension `realises_priv` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  pqRep.coversAtRead: the same, read through pqRep.graph_iff
  the closed coverage is `Cleap.Bridge.G8Tests.pqRep.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.pqRep.graphCovers,
 Cleap.Bridge.G8Tests.pqRep.coversAt,
 Cleap.Bridge.G8Tests.pqRep.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers pqRep
/--
info: pqBoth: keys: pqBoth.L.keys; key consistency: pqBoth.keyCons
-/
#guard_msgs in
#logic_keys pqBoth
/--
info: Cleap.Bridge.G8Tests.pqBoth.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Tests.pqBoth.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source pqBoth

/-- At `p = (2, 7)` the first field's result `(2, 2)` is in `pqProj`'s graph (`y = 2 ≥ 2`). -/
theorem t1_fst : selGraph pqProj.sel pqProj.body (.pair (Val.ofNat 2) (Val.ofNat 7), ())
    (.pair (Val.ofNat 2) (Val.ofNat 2)) :=
  ⟨Total.pair (Total.ofNat 2) (Total.ofNat 2), Derives.let_ (u := Val.ofNat 2) .free
    (.guard (Derives.let_ (u := Val.ofNat 2) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.pair (.fst (.var (.pair (Le.refl _) .bot))) (.var (Le.refl _))))⟩

/-- The second field's: `(7, 2)` is in `pqSnd`'s graph. -/
theorem t1_snd : selGraph pqSnd.sel pqSnd.body (.pair (Val.ofNat 2) (Val.ofNat 7), ())
    (.pair (Val.ofNat 7) (Val.ofNat 2)) :=
  ⟨Total.pair (Total.ofNat 7) (Total.ofNat 2), Derives.let_ (u := Val.ofNat 2) .free
    (.guard (Derives.let_ (u := Val.ofNat 2) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.pair (.snd (.var (.pair .bot (Le.refl _)))) (.var (Le.refl _))))⟩

/-- Covered: a valuation of the domain agreeing with the input represents `(2, 2)`. -/
theorem t1_covered : ∃ σ, Dom pqProj.ctx pqProj.iface σ ∧
    pairAt σ [0] = .pair (Val.ofNat 2) (Val.ofNat 7) ∧
    LateRep pqProj.ctx defaultSchedule pqProj.L scalarView σ (.pair (Val.ofNat 2) (Val.ofNat 2)) :=
  pqProj.coversAt 2 7 _ t1_fst

/-! ## T2 and H3: the second field is never observed -/

/-- **T2**: the source body derives the answer `(2, 3)` at a public pair whose second field is
undefined (`⊥`): the projection reads only the first field, at the source level (`Derives.fst`). -/
theorem t2_partial : Derives (pqProj.sel.extend (.pair (Val.ofNat 2) .bot, ()) Env.nil) pqProj.body
    (.pair (Val.ofNat 2) (Val.ofNat 3)) :=
  Derives.let_ (u := Val.ofNat 3) .free
    (.guard (Derives.let_ (u := Val.ofNat 2) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.pair (.fst (.var (.pair (Le.refl _) .bot))) (.var (Le.refl _))))

/-! ## A projection in the result, no atom on its pair -/

/-- The atom constrains only `y`; the result projects `p`. -/
@[logic] def pqNoAt : N × N := let p : N × N := free; let y : N := free; atom!(1 ≤ y) &> (p.1, y)

/-- The four deliveries and the keys are generated (Fable's ruling (2)). -/
example : KicsLean.Capability.GoodAtEveryFuel pqNoAt.L ∧
    (∀ n, KicsLean.TermTyping.Typed pqNoAt.ctx (pqNoAt.L n KicsLean.Supply.root)) ∧
    (∀ n, KicsLean.LegalS pqNoAt.ctx [] (pqNoAt.L n KicsLean.Supply.root)) :=
  ⟨pqNoAt.good, pqNoAt.typed, pqNoAt.legal⟩

/--
info: pqNoAt: keys: pqNoAt.L.keys; key consistency: pqNoAt.keyCons
-/
#guard_msgs in
#logic_keys pqNoAt
/--
info: Cleap.Bridge.G8Tests.pqNoAt.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Tests.pqNoAt.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom over the numbers [the number on [1]], no field of a pair (atom_reader_nums; keeps the realisation; step G15.2)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source pqNoAt

/-! ## All public: `(p.2, p.1)` on G4's route -/

/-- The fields swapped by open projections (P11's `gSwap` opened the pair with `match`, which
`source%` refuses). -/
@[logic] def pqSwap : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> (p.2, p.1)

/--
info: pqSwap: keys: pqSwap.L.keys; key consistency: pqSwap.keyCons
-/
#guard_msgs in
#logic_keys pqSwap
/--
info: Cleap.Bridge.G8Tests.pqSwap.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Tests.pqSwap.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source pqSwap
/--
info: #logic_graph Cleap.Bridge.G8Tests.pqSwap: 1 public binder, a pair (step G4; the joint route):
  p: leading unknown 0, root [0], read by the pair hole (`Cleap.Bridge.Graph.pairAt`)
private leading unknowns: []
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Tests.pqSwap.guard_shape`; the environment reads only the public root (`Cleap.Bridge.G8Tests.pqSwap.envReads`)
pqSwap.graph_iff: at the input (k, j), the result v is in the graph exactly when 1 ≤ k ∧ v = Val.pair (Val.ofNat j) (Val.ofNat k)
added: [Cleap.Bridge.G8Tests.pqSwap.sel,
 Cleap.Bridge.G8Tests.pqSwap.body,
 Cleap.Bridge.G8Tests.pqSwap.opened,
 Cleap.Bridge.G8Tests.pqSwap.pub,
 Cleap.Bridge.G8Tests.pqSwap.env,
 Cleap.Bridge.G8Tests.pqSwap.envReads,
 Cleap.Bridge.G8Tests.pqSwap.graph,
 Cleap.Bridge.G8Tests.pqSwap.pubTyped,
 Cleap.Bridge.G8Tests.pqSwap.real,
 Cleap.Bridge.G8Tests.pqSwap.realTyped,
 Cleap.Bridge.G8Tests.pqSwap.realNodup,
 Cleap.Bridge.G8Tests.pqSwap.envReal,
 Cleap.Bridge.G8Tests.pqSwap.graph_iff]
-/
#guard_msgs in
#logic_graph pqSwap public p
/--
info: #logic_graph_covers Cleap.Bridge.G8Tests.pqSwap at Cleap.Bridge.defaultSchedule: a public pair at [0]; one application of `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation (`Keeps`, M1), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`
Cleap.Bridge.G8Tests.pqSwap.coveredOfGraph: the closed coverage, by hiding the input (`covered_of_graphCovers_real`)
added: [Cleap.Bridge.G8Tests.pqSwap.graphCovers,
 Cleap.Bridge.G8Tests.pqSwap.coversAt,
 Cleap.Bridge.G8Tests.pqSwap.coveredOfGraph,
 Cleap.Bridge.G8Tests.pqSwap.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers pqSwap

/-! ## T5: mixed public inputs in both orders, the projected result -/

set_option linter.unusedVariables false in
/-- A number, then a pair, public; `y` private. -/
@[logic] def mxA : N × N :=
  let x : N := free; let p : N × N := free; let y : N := free; atom!(x + p.1 ≤ y) &> (p.1, y)

set_option linter.unusedVariables false in
/-- The pair, then the number. -/
@[logic] def mxB : N × N :=
  let p : N × N := free; let x : N := free; let y : N := free; atom!(x + p.1 ≤ y) &> (p.1, y)

/--
info: mxA: keys: mxA.L.keys; key consistency: mxA.keyCons
-/
#guard_msgs in
#logic_keys mxA
/--
info: Cleap.Bridge.G8Tests.mxA.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Tests.mxA.guard_shape; realisation: binding 1: free, the hole on [0], binding 2: free, the pair hole on [1], binding 3: free, the hole on [2]
guard: an atom of 3 terms (the number on [0], field 0, the number on [2]; fields of the pair on [1]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source mxA
/--
info: #logic_graph Cleap.Bridge.G8Tests.mxA: 2 public binder(s), in source order (step G7; the joint route): x (leading unknown 0, the number hole on [0], read by `numAt`), p (leading unknown 1, the pair hole on [1], read by `pairAt`)
private binder: one, the number hole on [2] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Tests.mxA.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G8Tests.mxA.envReads`)
mxA.graph_iff: at the input x, p₁, p₂, the result v is in the graph exactly when ∃ y, x + p₁ ≤ y ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G8Tests.mxA.sel,
 Cleap.Bridge.G8Tests.mxA.body,
 Cleap.Bridge.G8Tests.mxA.opened,
 Cleap.Bridge.G8Tests.mxA.iface,
 Cleap.Bridge.G8Tests.mxA.env,
 Cleap.Bridge.G8Tests.mxA.envReads,
 Cleap.Bridge.G8Tests.mxA.graph,
 Cleap.Bridge.G8Tests.mxA.pubTyped,
 Cleap.Bridge.G8Tests.mxA.graph_iff]
-/
#guard_msgs in
#logic_graph mxA public x p
/--
info: #logic_graph_sound Cleap.Bridge.G8Tests.mxA: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_priv` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  mxA.soundAtRead: the same, read through mxA.graph_iff
  the closed soundness is `Cleap.Bridge.G8Tests.mxA.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.mxA.graphSound, Cleap.Bridge.G8Tests.mxA.soundAt, Cleap.Bridge.G8Tests.mxA.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound mxA
/--
info: #logic_graph_covers Cleap.Bridge.G8Tests.mxA at Cleap.Bridge.defaultSchedule: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_ext` to the joint readers, which keep the valuation (`Keeps`), with the extension `realises_priv` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  mxA.coversAtRead: the same, read through mxA.graph_iff
  the closed coverage is `Cleap.Bridge.G8Tests.mxA.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.mxA.graphCovers, Cleap.Bridge.G8Tests.mxA.coversAt, Cleap.Bridge.G8Tests.mxA.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers mxA
/--
info: mxB: keys: mxB.L.keys; key consistency: mxB.keyCons
-/
#guard_msgs in
#logic_keys mxB
/--
info: Cleap.Bridge.G8Tests.mxB.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Tests.mxB.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: free, the hole on [2]
guard: an atom of 3 terms (the number on [1], field 0, the number on [2]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source mxB
/--
info: #logic_graph Cleap.Bridge.G8Tests.mxB: 2 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`), x (leading unknown 1, the number hole on [1], read by `numAt`)
private binder: one, the number hole on [2] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Tests.mxB.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G8Tests.mxB.envReads`)
mxB.graph_iff: at the input p₁, p₂, x, the result v is in the graph exactly when ∃ y, x + p₁ ≤ y ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G8Tests.mxB.sel,
 Cleap.Bridge.G8Tests.mxB.body,
 Cleap.Bridge.G8Tests.mxB.opened,
 Cleap.Bridge.G8Tests.mxB.iface,
 Cleap.Bridge.G8Tests.mxB.env,
 Cleap.Bridge.G8Tests.mxB.envReads,
 Cleap.Bridge.G8Tests.mxB.graph,
 Cleap.Bridge.G8Tests.mxB.pubTyped,
 Cleap.Bridge.G8Tests.mxB.graph_iff]
-/
#guard_msgs in
#logic_graph mxB public p x
/--
info: #logic_graph_sound Cleap.Bridge.G8Tests.mxB: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_priv` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  mxB.soundAtRead: the same, read through mxB.graph_iff
  the closed soundness is `Cleap.Bridge.G8Tests.mxB.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.mxB.graphSound, Cleap.Bridge.G8Tests.mxB.soundAt, Cleap.Bridge.G8Tests.mxB.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound mxB
/--
info: #logic_graph_covers Cleap.Bridge.G8Tests.mxB at Cleap.Bridge.defaultSchedule: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_ext` to the joint readers, which keep the valuation (`Keeps`), with the extension `realises_priv` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  mxB.coversAtRead: the same, read through mxB.graph_iff
  the closed coverage is `Cleap.Bridge.G8Tests.mxB.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Tests.mxB.graphCovers, Cleap.Bridge.G8Tests.mxB.coversAt, Cleap.Bridge.G8Tests.mxB.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers mxB

/-- At `x = 1`, `p = (2, 7)`: `(2, 3)` is in `mxA`'s graph (`1 + 2 ≤ 3`), and covered. -/
theorem t5_A : selGraph mxA.sel mxA.body (Val.ofNat 1, .pair (Val.ofNat 2) (Val.ofNat 7), ())
    (.pair (Val.ofNat 2) (Val.ofNat 3)) :=
  ⟨Total.pair (Total.ofNat 2) (Total.ofNat 3), Derives.let_ (u := Val.ofNat 3) .free
    (.guard (Derives.let_ (u := Val.ofNat 2) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.pair (.fst (.var (.pair (Le.refl _) .bot))) (.var (Le.refl _))))⟩

example := mxA.coversAt 1 2 7 _ t5_A

/-- The same point in `mxB`'s order. -/
theorem t5_B : selGraph mxB.sel mxB.body (.pair (Val.ofNat 2) (Val.ofNat 7), Val.ofNat 1, ())
    (.pair (Val.ofNat 2) (Val.ofNat 3)) :=
  ⟨Total.pair (Total.ofNat 2) (Total.ofNat 3), Derives.let_ (u := Val.ofNat 3) .free
    (.guard (Derives.let_ (u := Val.ofNat 2) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.pair (.fst (.var (.pair (Le.refl _) .bot))) (.var (Le.refl _))))⟩

example := mxB.coversAt 2 7 1 _ t5_B

/-! ## T5: `mxB`'s soundness and coverage against a hand target

The hand target is written as G5's (`Cleap/Bridge/G5Pair.lean`): two public bindings (the pair on
`[0]`, the number on `[1]`), the private number on `[2]`, the guard read by `GSAm`/`GCAm` and the
projected result by the open projection's rules `FS.projO`/`FC.projO`. -/

section HandB

open Cleap.Bridge.PairEnvKit (Real extE)
open Cleap.Source (Tm)
open Cleap.Bridge.PairEnvAtom (Proj letProj)
open Cleap.Bridge.Graph (EnvReads envQuery)
open Cleap.Bridge.PairFrame (OK)
open KicsLean (Supply LinAtom)

/-- The realisation of the public bindings: the pair hole on `[0]`, the number hole on `[1]`. -/
def RB : Real ((Cleap.Bridge.PairEnv.Binds.nil.snoc (.free : Tm [] (.pair .nat .nat))).snoc
    (.free : Tm [.pair .nat .nat] .nat)) :=
  Real.free (α := Cleap.Std.N.L) (Real.free (α := Prod.L Cleap.Std.N.L Cleap.Std.N.L) Real.nil [0]) [1]

def pubB : Nat → Valuation → Env [.nat, .pair .nat .nat] := fun _ => RB.env

theorem pubB_reads : EnvReads (⟨[[0], [1]]⟩ : KicsLean.NegProjection.Interface) pubB := Cleap.Bridge.Graph.envReads_real RB (by decide)

/-- The whole environment: `y`, the number hole on `[2]`, over the public one. -/
abbrev envB (n : Nat) : Valuation → Env [.nat, .nat, .pair .nat .nat] := extE Cleap.Std.N.L [2] (pubB n)

/-- The guard `let z := p.1; atom (x + z - y ≤ 0)` and the result `(p.1, y)`. -/
def ecB : Tm [.nat, .nat, .pair .nat .nat] .bit :=
  letProj [.fst] (.there (.there .here))
    (.atom .le [(1, .there (.there .here)), (1, .here), (-1, .there .here)] 0)
def eB : Tm [.nat, .nat, .pair .nat .nat] (.pair .nat .nat) :=
  .pair (.fst (.var (.there (.there .here)))) (.var .here)

def bodyB : Tm [.nat, .pair .nat .nat] (.pair .nat .nat) := .let_ .free (.guard ecB eB)

example : source% mxB = .let_ .free (.let_ .free bodyB) := rfl

def graphB : KicsLean.Graph.Query (Val (.pair .nat .nat)) := envQuery (⟨[[0], [1]]⟩ : KicsLean.NegProjection.Interface) pubB pubB_reads bodyB

/-- The posted atom: the number on `[1]`, plus field 0 of the pair on `[0]`, minus the number on
`[2]`, at most 0. -/
def aB : LinAtom := ⟨[(.prog [1], 1), (.arg 0 (.prog [0]), 1), (.prog [2], -1)], 0, .le⟩

/-- The result's target: the open projection of the pair on `[0]`, and `y`'s hole. -/
def TB : Prod.L Cleap.Std.N.L Cleap.Std.N.L :=
  Prod.L.mk (Cleap.Std.N.L.choice (.prog [0]) [2] fun _ => Cleap.Std.N.L.hole (.arg 0 (.prog [0])))
    (Cleap.Std.N.L.hole (.prog [2]))

def GB (_ : Nat) (σ : Valuation) : Prop := aB.truth σ = true
def RBr (_ : Nat) (σ : Valuation) (w : N × N) : Prop := KicsLean.Instance σ TB w

theorem naTB : KicsLean.BranchTerm.NoAtom TB :=
  Cleap.Std.ProdBranch.NoAtom.mk (Cleap.Bridge.PairEnvAtom.noAtom_sole_choice _ _)
    (KicsLean.BranchTerm.noAtom_hole _)

theorem hPB (n : Nat) (σ : Valuation) (w : N × N) (_ : OK mxB.ctx σ) :
    KicsLean.JointSem.semA σ (mxB.R.run n Supply.root) = .value w ↔ GB n σ ∧ RBr n σ w := by
  show KicsLean.JointSem.semA σ (mxB.L n Supply.root) = _ ↔ _
  rw [mxB.guard_shape n]
  exact Cleap.Bridge.PairEnvAtom.guard_atom_value σ _ aB naTB w

/-- The outer numbers post their roots: `y` on `[2]`, `x` on `[1]`. -/
def outerB : Cleap.Source.Var [.nat, .nat, .pair .nat .nat] .nat → Option KicsLean.ID
  | .here => some (.prog [2])
  | .there .here => some (.prog [1])
  | .there (.there _) => none

theorem outerB_reads (n : Nat) {σ : Valuation} (hσ : OK mxB.ctx σ) :
    ∀ u i, outerB u = some i → ((envB n σ).get u).num? = KicsLean.N.L.decode (σ i) := by
  intro u i h
  match u, h with
  | .here, h => cases h; exact Cleap.Bridge.PairEnvAtomMixed.scalar_read hσ (by decide)
  | .there .here, h => cases h; exact Cleap.Bridge.PairEnvAtomMixed.scalar_read hσ (by decide)
  | .there (.there _), h => cases h

theorem postedB : Cleap.Bridge.PairEnvAtomMixed.postedTermsM [0] outerB [.fst]
    [(1, .there (.there .here)), (1, .here), (-1, .there .here)] = some aB.terms := rfl

theorem sGB (n : Nat) (σ : Valuation) (hσ : OK mxB.ctx σ) (h : GB n σ) : Derives (envB n σ) ecB .one :=
  Cleap.Bridge.PairEnvAtomMixed.GSAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) (E := envB n)
    (x := .there (.there .here)) hσ (by decide) rfl (outerB_reads n hσ) [.fst] _ postedB .le 0 h

theorem cGB (n : Nat) (σ : Valuation) (hσ : OK mxB.ctx σ) (d : Derives (envB n σ) ecB .one) : GB n σ :=
  Cleap.Bridge.PairEnvAtomMixed.GCAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) (E := envB n)
    (x := .there (.there .here)) hσ (by decide) rfl (outerB_reads n hσ) [.fst] _ postedB .le 0 d

theorem sRB (n : Nat) (σ : Valuation) (w : N × N) (hσ : OK mxB.ctx σ) (h : RBr n σ w) :
    Derives (envB n σ) eB (Faithful.enc w) :=
  Cleap.Bridge.PairEnvKit.FS.pair
    (Cleap.Bridge.PairEnvAtom.FS.projO (E := envB n) (x := .there (.there .here)) (by decide)
      (fun _ => rfl) Proj.fst)
    (Cleap.Bridge.PairEnvKit.FS.var fun _ => rfl) σ w hσ h

theorem cRB (n : Nat) (σ : Valuation) (w : N × N) (hσ : OK mxB.ctx σ)
    (d : Derives (envB n σ) eB (Faithful.enc w)) : RBr n σ w :=
  Cleap.Bridge.PairEnvKit.FC.pair
    (Cleap.Bridge.PairEnvAtom.FC.projO (E := envB n) (x := .there (.there .here)) (by decide)
      (fun _ => rfl) Proj.fst)
    (Cleap.Bridge.PairEnvKit.FC.var fun _ => rfl) σ w hσ d

/-- **T5, soundness by hand.** -/
theorem graphSoundB : KicsLean.Graph.GraphSound graphB (CandRep mxB.ctx mxB.L scalarView) :=
  Cleap.Bridge.Graph.graphSound_of_readers_priv pubB_reads mxB.good mxB.typed hPB sGB sRB

/-- **T5, coverage by hand**: the extension `realises_priv` and the readers that keep the valuation. -/
theorem graphCoversB : KicsLean.Graph.GraphCovers (Dom mxB.ctx (⟨[[0], [1]]⟩ : KicsLean.NegProjection.Interface)) graphB
    (LateRep mxB.ctx defaultSchedule mxB.L scalarView) :=
  Cleap.Bridge.Graph.graphCovers_of_readers_ext pubB_reads defaultSchedule
    Cleap.Bridge.defaultSchedule_resource Cleap.Bridge.defaultSchedule_leaf mxB.R mxB.good mxB.typed
    mxB.keyCons mxB.legal mxB.bbranching hPB
    (Cleap.Bridge.Graph.realises_priv (α' := Cleap.Std.N.L) pubB_reads (by decide) (by decide) ecB eB)
    (Cleap.Bridge.PairEnvJoint.Keeps.of cGB cRB)

end HandB

/--
info: #compare_target Cleap.Bridge.G8Tests.mxB.graphSound against Cleap.Bridge.G8Tests.graphSoundB:
  statement: definitionally equal (default transparency)
  library frontier: equal (21 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target mxB.graphSound graphSoundB
/--
info: #compare_target Cleap.Bridge.G8Tests.mxB.graphCovers against Cleap.Bridge.G8Tests.graphCoversB:
  statement: definitionally equal (default transparency)
  library frontier: equal (32 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target mxB.graphCovers graphCoversB

/-! ## G8.4: readable joint claims (H8)

The joint route's requests read through `graph_iff` (U3's read step), its input derived from the
public binders in source order (a pair's two numerals, then a number's). -/

/-- The readable graph of `pqProj`: the projected field is the public pair's first numeral. -/
example : type_of% @pqProj.graph_iff = ∀ (p₁ p₂ : Nat) (v : Val (.pair .nat .nat)),
    selGraph pqProj.sel pqProj.body (.pair (Val.ofNat p₁) (Val.ofNat p₂), ()) v ↔
      ∃ y, p₁ ≤ y ∧ v = .pair (Val.ofNat p₁) (Val.ofNat y) := rfl

/-- Mixed inputs in source order: the pair's numerals, then the number. -/
example : type_of% @mxB.graph_iff = ∀ (p₁ p₂ x : Nat) (v : Val (.pair .nat .nat)),
    selGraph mxB.sel mxB.body (.pair (Val.ofNat p₁) (Val.ofNat p₂), Val.ofNat x, ()) v ↔
      ∃ y, x + p₁ ≤ y ∧ v = .pair (Val.ofNat p₁) (Val.ofNat y) := rfl

/-- T1 read off the readable graphs: at `p = (2, 7)`, `(2, 3)` is a result of `pqProj` and not of
`pqSnd` (whose first component is `7`). -/
theorem t1_read : selGraph pqProj.sel pqProj.body (.pair (Val.ofNat 2) (Val.ofNat 7), ())
      (.pair (Val.ofNat 2) (Val.ofNat 3)) ∧
    ¬ selGraph pqSnd.sel pqSnd.body (.pair (Val.ofNat 2) (Val.ofNat 7), ())
      (.pair (Val.ofNat 2) (Val.ofNat 3)) := by
  refine ⟨(pqProj.graph_iff 2 7 _).mpr ⟨3, by decide, rfl⟩, fun h => ?_⟩
  obtain ⟨y, -, hv⟩ := (pqSnd.graph_iff 2 7 _).mp h
  exact absurd (Cleap.Bridge.Graph.Val.ofNat_injective (Val.pair.inj hv).1) (by decide)

/--
info: 'Cleap.Bridge.G8Tests.pqProj.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms pqProj.graph_iff
/--
info: 'Cleap.Bridge.G8Tests.pqProj.soundAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms pqProj.soundAtRead
/--
info: 'Cleap.Bridge.G8Tests.mxB.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms mxB.coversAtRead
/--
info: 'Cleap.Bridge.G8Tests.t1_read' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t1_read

end Cleap.Bridge.G8Tests
