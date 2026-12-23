import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.GraphPrivs
import Cleap.Bridge.G7Regressions

set_option cleap.messages.long true

/-!
# Cleap.Bridge.G8Privs: two private binders, one simultaneous extension (step G8.3)

doc/TASK-G8.md G8.3, H5, H6, H9, C3, C4, T3, T4; Fable's rulings on G8 (4) and on H6.

* **C3** (`two`): `let p := free; let y := free; let z := free; atom!(p.1 ≤ y + z) &> (y, z)`,
  `p` public, `y`, `z` private numbers constrained against the public field: graph, soundness and
  coverage generated, the coverage by the simultaneous extension (`realises_privs`).
* **H6, the choice from the term** (`Cleap.Bridge.Graph.privChoice`, by `decide`): independent
  `free` bindings are simultaneous; an alias `z := y` or `z := succ y` reads a private binder and is
  sequential; a binding that reads only public binders is not a dependence; three private binders
  are `many`.
* **T4**: `z := succ y`: the sequential extension is chosen. Since step G9.2 the joint readers read
  such a binding in the result (`Cleap.Bridge.G9Dep.c2q`); here the atom reads it, which they refuse
  as "not recognised", pinned.
* **H9**: a third private binder. Refused by name in step G8.3; since step G9.4 read by the telescope
  (`Cleap.Bridge.Graph.realises_tele`), pinned.
* **T3**: G7's regression `t2` (public agreement kept, an observed private number changed) refuses
  the second step of the simultaneous extension's factoring (`simul_factors`), whose earlier
  reader is the public environment extended by the first private binder.
-/

open Cleap.Std (N)
open Cleap.Std.N
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives Le Env Tm Var Rel)
open Cleap.Bridge.Graph (selGraph Dom PubExt iface PrivChoice privChoice)

namespace Cleap.Bridge.G8Privs

/-! ## C3: two private numbers against a public field -/

set_option linter.unusedVariables false in
@[logic] def two : N × N :=
  let p : N × N := free; let y : N := free; let z : N := free; atom!(p.1 ≤ y + z) &> (y, z)

/--
info: Cleap.Bridge.G8Privs.two.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Privs.two.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: free, the hole on [2]
guard: an atom of 3 terms (field 0, the number on [1], the number on [2]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source two
/--
info: #logic_graph Cleap.Bridge.G8Privs.two: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: two, independent (both `free`, distinct roots): the number hole on [1], the number hole on [2] (realised together by the simultaneous extension, `realises_privs`; step G8.3)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Privs.two.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G8Privs.two.envReads`)
two.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y z, p₁ ≤ y + z ∧ v = Val.pair (Val.ofNat y) (Val.ofNat z) (nested existentials in binding order, one per private binder: y, z; step G9.1)
added: [Cleap.Bridge.G8Privs.two.sel,
 Cleap.Bridge.G8Privs.two.body,
 Cleap.Bridge.G8Privs.two.opened,
 Cleap.Bridge.G8Privs.two.iface,
 Cleap.Bridge.G8Privs.two.env,
 Cleap.Bridge.G8Privs.two.envReads,
 Cleap.Bridge.G8Privs.two.graph,
 Cleap.Bridge.G8Privs.two.pubTyped,
 Cleap.Bridge.G8Privs.two.graph_iff]
-/
#guard_msgs in
#logic_graph two public p
/--
info: #logic_graph_sound Cleap.Bridge.G8Privs.two: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_privs` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  two.soundAtRead: the same, read through two.graph_iff
  the closed soundness is `Cleap.Bridge.G8Privs.two.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Privs.two.graphSound, Cleap.Bridge.G8Privs.two.soundAt, Cleap.Bridge.G8Privs.two.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound two
/--
info: #logic_graph_covers Cleap.Bridge.G8Privs.two at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_ext₂` to the joint readers, which keep the valuation (`Keeps`), with the simultaneous extension `realises_privs` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  two.coversAtRead: the same, read through two.graph_iff
  the closed coverage is `Cleap.Bridge.G8Privs.two.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G8Privs.two.graphCovers, Cleap.Bridge.G8Privs.two.coversAt, Cleap.Bridge.G8Privs.two.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers two

/-- At `p = (5, 0)`: `(2, 3)` is in the graph (`5 ≤ 2 + 3`), with both private values chosen
together, and covered. -/
theorem c3_point : selGraph two.sel two.body (.pair (Val.ofNat 5) (Val.ofNat 0), ())
    (.pair (Val.ofNat 2) (Val.ofNat 3)) :=
  ⟨Total.pair (Total.ofNat 2) (Total.ofNat 3), Derives.let_ (u := Val.ofNat 2) .free
    (Derives.let_ (u := Val.ofNat 3) .free
      (.guard (Derives.let_ (u := Val.ofNat 5) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
        (.pair (.var (Le.refl _)) (.var (Le.refl _)))))⟩

example := two.coversAt 5 0 _ c3_point

/--
info: 'Cleap.Bridge.G8Privs.two.graphCovers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms two.graphCovers
/--
info: 'Cleap.Bridge.G8Privs.two.coversAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms two.coversAt
/--
info: 'Cleap.Bridge.G8Privs.two.soundAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms two.soundAt

/-! ## H6: the choice, from the term -/

/-- The source of `two`: independent, simultaneous. -/
example : privChoice 1 (source% two) = .simultaneous := by decide

/-- An alias of the first private binder: sequential. -/
example : privChoice 1 (.let_ (.free : Tm [] (.pair .nat .nat)) (.let_ (.free : Tm _ .nat)
    (.let_ (.var .here : Tm _ .nat) (.var .here : Tm _ .nat)))) = .sequential := by decide

/-- A binding that reads only the public binder: not a dependence (the count decides). -/
example : privChoice 1 (.let_ (.free : Tm [] .nat) (.let_ (.free : Tm _ .nat)
    (.let_ (.var (.there .here) : Tm _ .nat) (.var .here : Tm _ .nat)))) = .one := by decide

/-- One private binder: `one`; none: `none`; three: `many`. -/
example : privChoice 1 (.let_ (.free : Tm [] .nat) (.let_ (.free : Tm _ .nat) (.var .here))) = .one := by decide
example : privChoice 1 (.let_ (.free : Tm [] .nat) (.var .here)) = .none := by decide
example : privChoice 1 (.let_ (.free : Tm [] .nat) (.let_ (.free : Tm _ .nat)
    (.let_ (.free : Tm _ .nat) (.let_ (.free : Tm _ .nat) (.var .here))))) = .many := by decide

/-! ## T4: a dependent second private binding -/

set_option linter.unusedVariables false in
@[logic] def dep : N × N :=
  let p : N × N := free; let y : N := free; let z : N := .succ y; atom!(p.1 ≤ y + z) &> (y, z)

example : privChoice 1 (source% dep) = .sequential := by decide

-- Refused until step G16, which reads an atom's operand that a deterministic binding names.
/--
info: Cleap.Bridge.G8Privs.dep.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G8Privs.dep.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: deterministic, succ of binding 2 (one shared term, `Real.det`; step G9.2)
guard: an atom over the numbers [field 0, the number on [1], the number on [1] and 1], fields of the pair on [0] (atom_reader_nums, num_field; keeps the realisation; step G16)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source dep
/--
info: #logic_graph Cleap.Bridge.G8Privs.dep: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 2 bindings, as one telescope in binding order: the number hole on [1], a deterministic binding (its one value, `Real.det`) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Privs.dep.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G8Privs.dep.envReads`)
dep.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y + (y + 1) ∧ v = Val.pair (Val.ofNat y) (Val.ofNat (y + 1)) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G8Privs.dep.sel,
 Cleap.Bridge.G8Privs.dep.body,
 Cleap.Bridge.G8Privs.dep.opened,
 Cleap.Bridge.G8Privs.dep.iface,
 Cleap.Bridge.G8Privs.dep.env,
 Cleap.Bridge.G8Privs.dep.envReads,
 Cleap.Bridge.G8Privs.dep.graph,
 Cleap.Bridge.G8Privs.dep.pubTyped,
 Cleap.Bridge.G8Privs.dep.graph_iff]
-/
#guard_msgs in
#logic_graph dep public p

/-! ## H9: a third private binder (read since step G9.4) -/

set_option linter.unusedVariables false in
@[logic] def three : N × N :=
  let p : N × N := free; let y : N := free; let z : N := free; let w : N := free
  atom!(p.1 ≤ y + z + w) &> (y, z)

#guard_msgs (drop info) in
#logic_pair_source three

/--
info: #logic_graph Cleap.Bridge.G8Privs.three: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 3 bindings, as one telescope in binding order: the number hole on [1], the number hole on [2], the number hole on [3] (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G8Privs.three.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G8Privs.three.envReads`)
three.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y z w, p₁ ≤ y + (z + w) ∧ v = Val.pair (Val.ofNat y) (Val.ofNat z) (nested existentials in binding order, one per private binder: y, z, w; step G9.1)
added: [Cleap.Bridge.G8Privs.three.sel,
 Cleap.Bridge.G8Privs.three.body,
 Cleap.Bridge.G8Privs.three.opened,
 Cleap.Bridge.G8Privs.three.iface,
 Cleap.Bridge.G8Privs.three.env,
 Cleap.Bridge.G8Privs.three.envReads,
 Cleap.Bridge.G8Privs.three.graph,
 Cleap.Bridge.G8Privs.three.pubTyped,
 Cleap.Bridge.G8Privs.three.graph_iff]
-/
#guard_msgs in
#logic_graph three public p

/-! ## T3: G7's `t2` refuses the second step of the factoring -/

/-- **T3**: the second step of `simul_factors` is an extension over the public environment extended
by the first private binder (`extE N.L [1] pubN`, G5's whole environment `envN`); G7's `t2`
(public input kept, the observed private number changed from 1 to 3) is refused there. -/
theorem t3_second_step : ¬ PubExt (iface [0]) (Dom Cleap.Bridge.G5Query.le.ctx (iface [0]))
    (fun n => Cleap.Bridge.PairEnvKit.extE Cleap.Std.N.L [1] (Cleap.Bridge.G5Query.pubN n)) 0
    (Cleap.Bridge.G7Regressions.σxy 2 1) 0 (Cleap.Bridge.G7Regressions.σxy 2 3) :=
  Cleap.Bridge.G7Regressions.t2.2.2.2

/--
info: 'Cleap.Bridge.G8Privs.t3_second_step' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms t3_second_step

end Cleap.Bridge.G8Privs
