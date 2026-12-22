import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.ChoiceBind
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

set_option cleap.messages.long true

/-!
# Cleap.Bridge.G9Dep: dependent bindings and a telescope of private binders (G9.2, G9.3, G9.4)

doc/TASK-G9.md C2, C3, C4, T1, T2, T4, T5. Fable's ruling on G9 (2), (3).

* **C2** (`c2q`): `let p := free; let y := free; let z := succ y; atom!(p.1 ≤ y) &> (y, z)`, `p`
  public. The deterministic binding `z` is realised by the one runtime term the lifted program
  shares for it (`Real.det`, `Cleap.Bridge.DetTrack.Tracks`), and the claims go through the telescope
  (`Cleap.Bridge.Graph.realises_tele`). The public input is a pair because the joint route needs a
  field operand in the atom (recorded in REPORT-G9).
* **T2** (`t2q`): a `failed` binding that the body never reads: the result is the body's (D5).
* **C4, T4** (`t4q`): three independent private numbers against one public input: one telescope, no
  proof per arity.
* **T5**: a deterministic binding read by the atom is refused as "not recognised"
  (`Cleap.Bridge.G8Privs.dep`, pinned there). `t5q`, a choice beside a guard, was refused here
  until step G10, which serves it (`Real.choice`, `Tele.choice`): its pins moved to the generated
  claims.
* **C3, T1** (`c3q`): `let y := free; let z := (y ? succ y); (z, z)`. Refused by the pair
  reader until step G11, which reads a shared choice with no guard (pinned); the hand instance of the library rule
  (`Cleap.Bridge.ChoiceBind.c3_instance`) for the query's own shared term, and T1 at source level.
* Registration and an injected failure with a retry, on the telescope path.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val Total Derives Le Env Tm Var)
open Cleap.Bridge.Graph (selGraph)

namespace Cleap.Bridge.G9Dep

/-! ## C2: a deterministic dependent binding -/

set_option linter.unusedVariables false in
@[logic] def c2q : N × N :=
  let p : N × N := free; let y : N := free; let z : N := N.succ y; atom!(p.1 ≤ y) &> (y, z)

/--
info: Cleap.Bridge.G9Dep.c2q.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G9Dep.c2q.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: deterministic, succ of binding 2 (one shared term, `Real.det`; step G9.2)
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source c2q

/--
info: #logic_graph Cleap.Bridge.G9Dep.c2q: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 2 bindings, as one telescope in binding order: the number hole on [1], a deterministic binding (its one value, `Real.det`) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G9Dep.c2q.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G9Dep.c2q.envReads`)
c2q.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat (y + 1)) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G9Dep.c2q.sel,
 Cleap.Bridge.G9Dep.c2q.body,
 Cleap.Bridge.G9Dep.c2q.opened,
 Cleap.Bridge.G9Dep.c2q.iface,
 Cleap.Bridge.G9Dep.c2q.env,
 Cleap.Bridge.G9Dep.c2q.envReads,
 Cleap.Bridge.G9Dep.c2q.graph,
 Cleap.Bridge.G9Dep.c2q.pubTyped,
 Cleap.Bridge.G9Dep.c2q.graph_iff]
-/
#guard_msgs in
#logic_graph c2q public p

/--
info: #logic_graph_sound Cleap.Bridge.G9Dep.c2q: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_tele` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  c2q.soundAtRead: the same, read through c2q.graph_iff
  the closed soundness is `Cleap.Bridge.G9Dep.c2q.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G9Dep.c2q.graphSound, Cleap.Bridge.G9Dep.c2q.soundAt, Cleap.Bridge.G9Dep.c2q.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound c2q

/--
info: #logic_graph_covers Cleap.Bridge.G9Dep.c2q at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_tele` to the joint readers, which keep the valuation (`Keeps`), with the telescope extension `realises_tele` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  c2q.coversAtRead: the same, read through c2q.graph_iff
  the closed coverage is `Cleap.Bridge.G9Dep.c2q.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G9Dep.c2q.graphCovers, Cleap.Bridge.G9Dep.c2q.coversAt, Cleap.Bridge.G9Dep.c2q.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers c2q

/-- **C2, the statement**: the deterministic binding is read as `y + 1`, its one value. -/
example : ∀ (p₁ p₂ : Nat) (v : Val (.pair .nat .nat)),
    selGraph c2q.sel c2q.body (Val.pair (Val.ofNat p₁) (Val.ofNat p₂), ()) v ↔
      ∃ y : Nat, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat (y + 1)) :=
  c2q.graph_iff

/-- A point: `(3, 4)` at `p = (2, 0)`; never `(3, 3)`. -/
example : selGraph c2q.sel c2q.body (Val.pair (Val.ofNat 2) (Val.ofNat 0), ())
    (Val.pair (Val.ofNat 3) (Val.ofNat 4)) :=
  (c2q.graph_iff 2 0 _).mpr ⟨3, by decide, rfl⟩

example : ¬ selGraph c2q.sel c2q.body (Val.pair (Val.ofNat 2) (Val.ofNat 0), ())
    (Val.pair (Val.ofNat 3) (Val.ofNat 3)) := fun h => by
  obtain ⟨y, -, he⟩ := (c2q.graph_iff 2 0 _).mp h
  rw [Val.pair.injEq, Cleap.Bridge.GraphRead.ofNat_eq_iff, Cleap.Bridge.GraphRead.ofNat_eq_iff] at he
  omega

/--
info: 'Cleap.Bridge.G9Dep.c2q.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms c2q.graph_iff
/--
info: 'Cleap.Bridge.G9Dep.c2q.soundAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms c2q.soundAtRead
/--
info: 'Cleap.Bridge.G9Dep.c2q.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms c2q.coversAtRead

/-! ## T2: an unread `failed` binding -/

set_option linter.unusedVariables false in
@[logic] def t2q : N × N :=
  let p : N × N := free; let y : N := free; let z : N := failed; atom!(p.1 ≤ y) &> (y, y)

/--
info: Cleap.Bridge.G9Dep.t2q.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G9Dep.t2q.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: `failed`, unread (the value ⊥, `Real.det` with `DetT.failed`; step G9, T2)
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source t2q

/--
info: #logic_graph Cleap.Bridge.G9Dep.t2q: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 2 bindings, as one telescope in binding order: the number hole on [1], a deterministic binding (its one value, `Real.det`) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G9Dep.t2q.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G9Dep.t2q.envReads`)
t2q.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G9Dep.t2q.sel,
 Cleap.Bridge.G9Dep.t2q.body,
 Cleap.Bridge.G9Dep.t2q.opened,
 Cleap.Bridge.G9Dep.t2q.iface,
 Cleap.Bridge.G9Dep.t2q.env,
 Cleap.Bridge.G9Dep.t2q.envReads,
 Cleap.Bridge.G9Dep.t2q.graph,
 Cleap.Bridge.G9Dep.t2q.pubTyped,
 Cleap.Bridge.G9Dep.t2q.graph_iff]
-/
#guard_msgs in
#logic_graph t2q public p

/--
info: #logic_graph_sound Cleap.Bridge.G9Dep.t2q: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_tele` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  t2q.soundAtRead: the same, read through t2q.graph_iff
  the closed soundness is `Cleap.Bridge.G9Dep.t2q.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G9Dep.t2q.graphSound, Cleap.Bridge.G9Dep.t2q.soundAt, Cleap.Bridge.G9Dep.t2q.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound t2q

/--
info: #logic_graph_covers Cleap.Bridge.G9Dep.t2q at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_tele` to the joint readers, which keep the valuation (`Keeps`), with the telescope extension `realises_tele` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  t2q.coversAtRead: the same, read through t2q.graph_iff
  the closed coverage is `Cleap.Bridge.G9Dep.t2q.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G9Dep.t2q.graphCovers, Cleap.Bridge.G9Dep.t2q.coversAt, Cleap.Bridge.G9Dep.t2q.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers t2q

/-- **T2**: the result is the body's; the failing binding adds no strictness (D5). -/
example : ∀ (p₁ p₂ : Nat) (v : Val (.pair .nat .nat)),
    selGraph t2q.sel t2q.body (Val.pair (Val.ofNat p₁) (Val.ofNat p₂), ()) v ↔
      ∃ y : Nat, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) :=
  t2q.graph_iff

/-- T2 at source level (`let z := failed; x`, `z` unread). -/
example (x : Val .nat) :
    Derives (.cons x .nil) (.let_ (.failed : Tm [.nat] .nat) (.var (.there .here))) x :=
  Cleap.Bridge.DetBind.derives_let_failed.mpr (Derives.var_iff.mpr (Le.refl _))

/--
info: 'Cleap.Bridge.G9Dep.t2q.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t2q.coversAtRead

/-! ## C4, T4: three independent private numbers, one public input -/

set_option linter.unusedVariables false in
@[logic] def t4q : N × N :=
  let p : N × N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(p.1 ≤ a + b + c) &> (a, b)

/--
info: Cleap.Bridge.G9Dep.t4q.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G9Dep.t4q.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: free, the hole on [2], binding 4: free, the hole on [3]
guard: an atom of 4 terms (field 0, the number on [1], the number on [2], the number on [3]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source t4q

/--
info: #logic_graph Cleap.Bridge.G9Dep.t4q: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 3 bindings, as one telescope in binding order: the number hole on [1], the number hole on [2], the number hole on [3] (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G9Dep.t4q.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G9Dep.t4q.envReads`)
t4q.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ a b c, p₁ ≤ a + (b + c) ∧ v = Val.pair (Val.ofNat a) (Val.ofNat b) (nested existentials in binding order, one per private binder: a, b, c; step G9.1)
added: [Cleap.Bridge.G9Dep.t4q.sel,
 Cleap.Bridge.G9Dep.t4q.body,
 Cleap.Bridge.G9Dep.t4q.opened,
 Cleap.Bridge.G9Dep.t4q.iface,
 Cleap.Bridge.G9Dep.t4q.env,
 Cleap.Bridge.G9Dep.t4q.envReads,
 Cleap.Bridge.G9Dep.t4q.graph,
 Cleap.Bridge.G9Dep.t4q.pubTyped,
 Cleap.Bridge.G9Dep.t4q.graph_iff]
-/
#guard_msgs in
#logic_graph t4q public p

/--
info: #logic_graph_sound Cleap.Bridge.G9Dep.t4q: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_tele` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  t4q.soundAtRead: the same, read through t4q.graph_iff
  the closed soundness is `Cleap.Bridge.G9Dep.t4q.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G9Dep.t4q.graphSound, Cleap.Bridge.G9Dep.t4q.soundAt, Cleap.Bridge.G9Dep.t4q.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound t4q

/--
info: #logic_graph_covers Cleap.Bridge.G9Dep.t4q at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_tele` to the joint readers, which keep the valuation (`Keeps`), with the telescope extension `realises_tele` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  t4q.coversAtRead: the same, read through t4q.graph_iff
  the closed coverage is `Cleap.Bridge.G9Dep.t4q.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G9Dep.t4q.graphCovers, Cleap.Bridge.G9Dep.t4q.coversAt, Cleap.Bridge.G9Dep.t4q.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers t4q

/-- **T4, the statement**: three existentials in binding order; `c` is read only by the guard. -/
example : ∀ (p₁ p₂ : Nat) (v : Val (.pair .nat .nat)),
    selGraph t4q.sel t4q.body (Val.pair (Val.ofNat p₁) (Val.ofNat p₂), ()) v ↔
      ∃ a b c : Nat, p₁ ≤ a + (b + c) ∧ v = Val.pair (Val.ofNat a) (Val.ofNat b) :=
  t4q.graph_iff

/--
info: 'Cleap.Bridge.G9Dep.t4q.soundAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t4q.soundAt
/--
info: 'Cleap.Bridge.G9Dep.t4q.coversAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t4q.coversAt

/-! ## T5: a choice beside a guard (served since step G10) -/

set_option linter.unusedVariables false in
@[logic] def t5q : N × N :=
  let p : N × N := free; let y : N := free; let z : N := y <|> N.succ y; atom!(p.1 ≤ y) &> (z, z)

/--
info: Cleap.Bridge.G9Dep.t5q.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G9Dep.t5q.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: a shared choice of two alternatives, one decision on [2] for every read (`Real.choice`; step G10.1)
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source t5q

/--
info: #logic_graph Cleap.Bridge.G9Dep.t5q: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 2 bindings, as one telescope in binding order: the number hole on [1], a shared choice (one decision on [2] for every read, `Tele.choice`; step G10.1) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G9Dep.t5q.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G9Dep.t5q.envReads`)
t5q.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y z, (z = y ∨ z = y + 1) ∧ p₁ ≤ y ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: y, z; step G9.1)
added: [Cleap.Bridge.G9Dep.t5q.sel,
 Cleap.Bridge.G9Dep.t5q.body,
 Cleap.Bridge.G9Dep.t5q.opened,
 Cleap.Bridge.G9Dep.t5q.iface,
 Cleap.Bridge.G9Dep.t5q.env,
 Cleap.Bridge.G9Dep.t5q.envReads,
 Cleap.Bridge.G9Dep.t5q.graph,
 Cleap.Bridge.G9Dep.t5q.pubTyped,
 Cleap.Bridge.G9Dep.t5q.graph_iff]
-/
#guard_msgs in
#logic_graph t5q public p

/-! ## C3, T1: a non-deterministic dependent binding -/

set_option linter.unusedVariables false in
@[logic] def c3q : N × N :=
  let y : N := free; let z : N := y <|> N.succ y; (z, z)

/-- The query's source term is the library's `c3src`. -/
example : source% c3q = Cleap.Bridge.ChoiceBind.c3src := rfl

/-- The lifted program shares **one** runtime term for `z` and returns it twice. -/
example (n : Nat) : c3q.L n KicsLean.Supply.root =
    let y : N.L := KicsLean.NonDet.hole (.prog [0])
    let t := Cleap.choice2 (.prog [1]) (fun _ => y) (fun _ => y.succ)
    Prod.L.mk t t := rfl

-- Refused by the pair reader until step G11: a shared choice with no guard is now the joint readers'.
/--
info: Cleap.Bridge.G9Dep.c3q.source: one application of `Cleap.Bridge.SourceLevel.env_result_rule` (binding); realisation: binding 1: free, the hole on [0], binding 2: a shared choice of two alternatives, one decision on [1] for every read (`Real.choice`; step G10.1)
guard: none (nothing is posted or evaluated for it; step G11.1)
result: keeps the realisation
registered as `source`
Cleap.Bridge.G9Dep.c3q.sourceA: the same, stated jointly (the program posts no atom), for `#logic_derive_claims`
-/
#guard_msgs in
#logic_pair_source c3q

/-- **C3, the hand instance** for the query's own shared term, at any typing that types `y`'s root
as a number and leaves the decision root untyped. -/
theorem c3q_instance {S : KicsLean.TypingCtx}
    (hy : S [0] = some (.data (Cleap.Bridge.PairEnvKit.HoleScalar.code N.L))) (hd : S [1] = none) :
    let y : N.L := KicsLean.NonDet.hole (.prog [0])
    let t := Cleap.choice2 (.prog [1]) (fun _ => y) (fun _ => y.succ)
    (∀ σ, Cleap.Bridge.PairFrame.OK S σ →
      Derives (.cons (Cleap.Bridge.PairEnv.valOf (a := .nat) σ y) .nil)
        (.let_ Cleap.Bridge.ChoiceBind.c3bind Cleap.Bridge.ChoiceBind.c3body)
        (.pair (Cleap.Bridge.PairEnv.valOf (a := .nat) σ t) (Cleap.Bridge.PairEnv.valOf (a := .nat) σ t))) ∧
    (∀ σ₀ v, Cleap.Bridge.PairFrame.OK S σ₀ →
      Derives (.cons (Cleap.Bridge.PairEnv.valOf (a := .nat) σ₀ y) .nil)
        (.let_ Cleap.Bridge.ChoiceBind.c3bind Cleap.Bridge.ChoiceBind.c3body) v →
      ∃ σ, Cleap.Bridge.PairFrame.OK S σ ∧ Cleap.Bridge.ChoiceBind.AgreeOff [[1]] σ σ₀ ∧
        v ⊑ .pair (Cleap.Bridge.PairEnv.valOf (a := .nat) σ t)
          (Cleap.Bridge.PairEnv.valOf (a := .nat) σ t)) :=
  Cleap.Bridge.ChoiceBind.c3_instance hd (KicsLean.NonDet.hole (.prog [0]) : N.L)
    (fun σ hσ => by
      obtain ⟨u, hu, -⟩ := Cleap.Bridge.DetTrack.Tracks.hole (Γ := [.nat])
        (E := fun σ => .cons (Cleap.Bridge.PairEnv.valOf (a := .nat) σ
          (KicsLean.NonDet.hole (.prog [0]) : N.L)) .nil) (x := .here) hy (fun _ => rfl) σ hσ
      exact ⟨u, hu⟩)
    (fun σ σ' h => by
      show Cleap.Bridge.PairEnv.valOf σ (Cleap.Bridge.PairEnvKit.HoleScalar.hole (α := N.L) (.prog [0])) =
        Cleap.Bridge.PairEnv.valOf σ' (Cleap.Bridge.PairEnvKit.HoleScalar.hole (α := N.L) (.prog [0]))
      unfold Cleap.Bridge.PairEnv.valOf
      rw [Cleap.Bridge.PairEnvKit.HoleScalar.sem_hole (α := N.L) σ σ' (.prog [0])
        (h (.prog [0]) (by decide))])

/-- **T1** at source level: no total result of C3 is a mixed pair. -/
example (n : Nat) : ¬ Derives .nil (source% c3q) (.pair (Val.ofNat n) (Val.ofNat (n + 1))) :=
  fun d => by
    have := Cleap.Bridge.ChoiceBind.c3_no_mixed d (Total.ofNat n)
      (Total.ofNat (n + 1))
    rw [Cleap.Bridge.GraphRead.ofNat_eq_iff] at this
    omega

/-- The scratch substituting rule admits one; the sequential rule does not. -/
example := Cleap.Bridge.ChoiceBind.subst_mixed
example := Cleap.Bridge.ChoiceBind.seq_not_mixed

/--
info: 'Cleap.Bridge.G9Dep.c3q_instance' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms c3q_instance
/--
info: 'Cleap.Bridge.ChoiceBind.c3_no_mixed' does not depend on any axioms
-/
#guard_msgs in
#print axioms Cleap.Bridge.ChoiceBind.c3_no_mixed
/--
info: 'Cleap.Bridge.ChoiceBind.derives_let_choice' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.ChoiceBind.derives_let_choice

/-! ## Registration and rollback on the telescope path -/

set_option linter.unusedVariables false in
@[logic] def regD : N × N :=
  let p : N × N := free; let y : N := free; let z : N := N.succ (N.succ y); atom!(p.1 ≤ y) &> (z, y)

#guard_msgs (drop info) in
#logic_pair_source regD

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regD public p

/--
info: #logic_graph Cleap.Bridge.G9Dep.regD: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 2 bindings, as one telescope in binding order: the number hole on [1], a deterministic binding (its one value, `Real.det`) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G9Dep.regD.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G9Dep.regD.envReads`)
regD.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat (y + 2)) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G9Dep.regD.sel,
 Cleap.Bridge.G9Dep.regD.body,
 Cleap.Bridge.G9Dep.regD.opened,
 Cleap.Bridge.G9Dep.regD.iface,
 Cleap.Bridge.G9Dep.regD.env,
 Cleap.Bridge.G9Dep.regD.envReads,
 Cleap.Bridge.G9Dep.regD.graph,
 Cleap.Bridge.G9Dep.regD.pubTyped,
 Cleap.Bridge.G9Dep.regD.graph_iff]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.G9Dep.regD.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.G9Dep.regD.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Dep.regD.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Dep.regD.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Dep.regD.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Dep.regD.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.G9Dep.regD.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Dep.regD.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Dep.regD.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regD public p

end Cleap.Bridge.G9Dep
