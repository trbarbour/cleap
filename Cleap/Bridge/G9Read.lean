import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.G8Privs
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

set_option cleap.messages.long true

/-!
# Cleap.Bridge.G9Read: a readable theorem for two private witnesses (step G9.1)

doc/TASK-G9.md G9.1, D1, C1, T3. On the joint route, `#logic_graph` reads a body with two or more
leading private binders as **nested existentials in binding order**
(`Cleap.Bridge.GraphGen.emitGraphIffNested`): each binder is peeled at the source level
(`Cleap.Bridge.GraphRead.sread_free_nat`, `sread_free_pair`) and the deterministic body read once
(`sread_det`). A private number contributes one number binder; a private pair contributes **one**
binder with two numbers, shared by every projection of it. U3's elimination laws are for one private
unknown and are not applied here (D1).

* **C1**: G8's two-binder query `two` (`Cleap/Bridge/G8Privs.lean`): `two.graph_iff`, and the claims
  read through it (`two.soundAtRead`, `two.coversAtRead`, emitted there). Its statement is pinned
  here by `example`.
* **T3**: a private pair read as `p.1` twice and a private number: three existential numbers, two
  of them the pair's (`t3q`).
* Registration and an injected failure with a retry, on the new path.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val Total Derives Le Env Tm Var)
open Cleap.Bridge.Graph (selGraph)

namespace Cleap.Bridge.G9Read

/-! ## C1: G8's two private numbers, nested in binding order -/

/-- **C1, the statement**: `∃ y, ∃ z` in binding order, the guard's arithmetic and the result. -/
example : ∀ (p₁ p₂ : Nat) (v : Val (.pair .nat .nat)),
    selGraph Cleap.Bridge.G8Privs.two.sel Cleap.Bridge.G8Privs.two.body
      (Val.pair (Val.ofNat p₁) (Val.ofNat p₂), ()) v ↔
      ∃ y : Nat, ∃ z : Nat, p₁ ≤ y + z ∧ v = Val.pair (Val.ofNat y) (Val.ofNat z) :=
  Cleap.Bridge.G8Privs.two.graph_iff

/-- **C1, a claim read through it**: soundness at a public input, stated in arithmetic. -/
example := Cleap.Bridge.G8Privs.two.soundAtRead
example := Cleap.Bridge.G8Privs.two.coversAtRead

/-- The readable theorem decides a point: `(2, 3)` at `p = (5, 0)`, and not `(1, 1)`. -/
example : selGraph Cleap.Bridge.G8Privs.two.sel Cleap.Bridge.G8Privs.two.body
    (Val.pair (Val.ofNat 5) (Val.ofNat 0), ()) (Val.pair (Val.ofNat 2) (Val.ofNat 3)) :=
  (Cleap.Bridge.G8Privs.two.graph_iff 5 0 _).mpr ⟨2, 3, by decide, rfl⟩

example : ¬ selGraph Cleap.Bridge.G8Privs.two.sel Cleap.Bridge.G8Privs.two.body
    (Val.pair (Val.ofNat 5) (Val.ofNat 0), ()) (Val.pair (Val.ofNat 1) (Val.ofNat 1)) := fun h => by
  obtain ⟨y, z, hle, he⟩ := (Cleap.Bridge.G8Privs.two.graph_iff 5 0 _).mp h
  rw [Val.pair.injEq, Cleap.Bridge.GraphRead.ofNat_eq_iff, Cleap.Bridge.GraphRead.ofNat_eq_iff] at he
  omega

/--
info: 'Cleap.Bridge.G8Privs.two.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G8Privs.two.graph_iff
/--
info: 'Cleap.Bridge.G8Privs.two.soundAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G8Privs.two.soundAtRead
/--
info: 'Cleap.Bridge.G8Privs.two.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G8Privs.two.coversAtRead

/-! ## T3: a private pair read as `p.1` twice, and a private number -/

set_option linter.unusedVariables false in
@[logic] def t3q : N × N :=
  let x : N := free; let p : N × N := free; let y : N := free; atom!(x ≤ p.1 + y) &> (p.1, p.1)

/--
info: Cleap.Bridge.G9Read.t3q.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G9Read.t3q.guard_shape; realisation: binding 1: free, the hole on [0], binding 2: free, the pair hole on [1], binding 3: free, the hole on [2]
guard: an atom of 3 terms (the number on [0], field 0, the number on [2]; fields of the pair on [1]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source t3q

/--
info: #logic_graph Cleap.Bridge.G9Read.t3q: 1 public binder(s), in source order (step G7; the joint route): x (leading unknown 0, the number hole on [0], read by `numAt`)
private binder: two, independent (both `free`, distinct roots): the pair hole on [1], the number hole on [2] (realised together by the simultaneous extension, `realises_privs`; step G8.3)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G9Read.t3q.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G9Read.t3q.envReads`)
t3q.graph_iff: at the input x, the result v is in the graph exactly when ∃ p₁ p₂ y, x ≤ p₁ + y ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₁) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, y; step G9.1)
added: [Cleap.Bridge.G9Read.t3q.sel,
 Cleap.Bridge.G9Read.t3q.body,
 Cleap.Bridge.G9Read.t3q.opened,
 Cleap.Bridge.G9Read.t3q.iface,
 Cleap.Bridge.G9Read.t3q.env,
 Cleap.Bridge.G9Read.t3q.envReads,
 Cleap.Bridge.G9Read.t3q.graph,
 Cleap.Bridge.G9Read.t3q.pubTyped,
 Cleap.Bridge.G9Read.t3q.graph_iff]
-/
#guard_msgs in
#logic_graph t3q public x

/--
info: #logic_graph_sound Cleap.Bridge.G9Read.t3q: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_privs` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  t3q.soundAtRead: the same, read through t3q.graph_iff
  the closed soundness is `Cleap.Bridge.G9Read.t3q.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G9Read.t3q.graphSound, Cleap.Bridge.G9Read.t3q.soundAt, Cleap.Bridge.G9Read.t3q.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound t3q

/--
info: #logic_graph_covers Cleap.Bridge.G9Read.t3q at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_ext₂` to the joint readers, which keep the valuation (`Keeps`), with the simultaneous extension `realises_privs` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  t3q.coversAtRead: the same, read through t3q.graph_iff
  the closed coverage is `Cleap.Bridge.G9Read.t3q.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G9Read.t3q.graphCovers, Cleap.Bridge.G9Read.t3q.coversAt, Cleap.Bridge.G9Read.t3q.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers t3q

set_option linter.unusedVariables false in
/-- **T3**: three existential numbers in binding order, `p₁ p₂` the pair's (shared by both reads of
`p.1`), then `y`. (`p₂` is bound and unread: the second field is never demanded.) -/
example : ∀ (x : Nat) (v : Val (.pair .nat .nat)),
    selGraph t3q.sel t3q.body (Val.ofNat x, ()) v ↔
      ∃ p₁ p₂ : Nat, ∃ y : Nat, x ≤ p₁ + y ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₁) :=
  t3q.graph_iff

/-- Both fields of the result are the same number: the pair is one binder. -/
example : ¬ selGraph t3q.sel t3q.body (Val.ofNat 0, ()) (Val.pair (Val.ofNat 1) (Val.ofNat 2)) :=
  fun h => by
    obtain ⟨a, b, y, -, he⟩ := (t3q.graph_iff 0 _).mp h
    rw [Val.pair.injEq, Cleap.Bridge.GraphRead.ofNat_eq_iff, Cleap.Bridge.GraphRead.ofNat_eq_iff] at he
    omega

/-! ## Registration and rollback on the nested path -/

set_option linter.unusedVariables false in
@[logic] def regN : N × N :=
  let p : N × N := free; let y : N := free; let z : N := free; atom!(p.1 ≤ y + z) &> (y, z)

#guard_msgs (drop info) in
#logic_pair_source regN

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regN public p

/--
info: #logic_graph Cleap.Bridge.G9Read.regN: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: two, independent (both `free`, distinct roots): the number hole on [1], the number hole on [2] (realised together by the simultaneous extension, `realises_privs`; step G8.3)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G9Read.regN.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G9Read.regN.envReads`)
regN.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y z, p₁ ≤ y + z ∧ v = Val.pair (Val.ofNat y) (Val.ofNat z) (nested existentials in binding order, one per private binder: y, z; step G9.1)
added: [Cleap.Bridge.G9Read.regN.sel,
 Cleap.Bridge.G9Read.regN.body,
 Cleap.Bridge.G9Read.regN.opened,
 Cleap.Bridge.G9Read.regN.iface,
 Cleap.Bridge.G9Read.regN.env,
 Cleap.Bridge.G9Read.regN.envReads,
 Cleap.Bridge.G9Read.regN.graph,
 Cleap.Bridge.G9Read.regN.pubTyped,
 Cleap.Bridge.G9Read.regN.graph_iff]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.G9Read.regN.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.G9Read.regN.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Read.regN.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Read.regN.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Read.regN.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Read.regN.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.G9Read.regN.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Read.regN.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G9Read.regN.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regN public p

end Cleap.Bridge.G9Read
