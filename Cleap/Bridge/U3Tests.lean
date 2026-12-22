import Cleap.Bridge.GraphGenPair
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Cleap.Bridge.U3Tests: two elimination laws, and a private pair (step U3)

doc/TASK-U3.md. Each case is a law of `Cleap.Bridge.GraphRead` that the read step
(`Cleap.Bridge.GraphGen.emitGraphIff`) instantiates; no simplifier of source terms (L6).

* **U3.1 (D1, T1).** A returned `y + k`: `k ≤ v ∧ P (v - k)` (`shift_elim`), the lower bound part of
  the law. Without it, `v = k - 1` would be admitted.
* **U3.2 (D2, T2, T3).** A guard `y + A = B` fixes `y := B - A`, with the definedness premise
  `A ≤ B` kept (`subst_elim`; `y = B` needs none, `subst_elim0`). An equation in `y` with another
  coefficient, or with `y` on both sides, is L3's case: the existential form, labelled.
* **U3.3 (D3, D4, T4).** A private pair of numbers: two numbers bound once (`read_free_pair`), shared
  by every projection. Every private-pair query is on the joint route (step G7); since step G8.4 its
  commands apply the read step themselves (the test command `#u3_read_step` that did it here is
  retired).
* **Registration, rollback.** The new forms of `#logic_graph`, and the joint route's read step.
-/

namespace Cleap.Bridge.U3Tests

open Lean Elab Command
open KicsLean Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Bridge.GraphRead (PD PEnv dev TRead)
open Cleap.Source (Val Total Derives Le Env Tm Var)
open Cleap.Std (N)

/-! ## U3.1, D1: a returned `y + k` -/

/-- D1's query: `y + 1` where `x ≤ y`. -/
@[logic] def shiftQ : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> N.succ y

/--
info: #logic_graph Cleap.Bridge.U3Tests.shiftQ: public input x : N; private bindings: free y
observation: the result, of type N
shiftQ.graph: the graph, relating each public input to the results it admits
shiftQ.graph_iff: at the input x, the number v is in the graph exactly when 1 ≤ v ∧ x ≤ v - 1 (on numbers: the result is the private unknown plus 1, removed by the shift law; the lower bound 1 ≤ v is part of the graph)
shiftQ.exists_iff: at the input x, a result exists at every input (the guards hold at the lower endpoint of the private unknown's interval whatever the input); shiftQ.endpoint_mem: there the result x + 1 is one
-/
#guard_msgs in #logic_graph shiftQ public x

/-- **D1**: the readable graph on numbers, with the lower bound. -/
example : type_of% @shiftQ.graph_iff = ∀ (x v : Nat),
    selGraph shiftQ.sel shiftQ.body (Val.ofNat x, ()) (Val.ofNat v) ↔ 1 ≤ v ∧ x ≤ v - 1 := rfl

/--
info: #logic_graph_sound Cleap.Bridge.U3Tests.shiftQ:
  shiftQ.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  shiftQ.soundAtRead: the same, read through shiftQ.graph_iff
-/
#guard_msgs in #logic_graph_sound shiftQ
/--
info: #logic_graph_covers Cleap.Bridge.U3Tests.shiftQ at `Cleap.Bridge.defaultSchedule`:
  shiftQ.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  shiftQ.coversAtRead: the same, read through shiftQ.graph_iff
-/
#guard_msgs in #logic_graph_covers shiftQ

/-- Soundness read: a represented value is a numeral `n` (L4: the numeral theorem kept), with the
lower bound. -/
example : type_of% @shiftQ.soundAtRead = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog shiftQ.pub)) = Val.ofNat x → CandRep shiftQ.ctx shiftQ.L scalarView σ v →
    ∃ n, v = Val.ofNat n ∧ 1 ≤ n ∧ x ≤ n - 1 := rfl

example : type_of% @shiftQ.coversAtRead = ∀ (x v : Nat), 1 ≤ v ∧ x ≤ v - 1 →
    ∃ σ, Dom shiftQ.ctx (iface shiftQ.pub) σ ∧ σ (.prog shiftQ.pub) = KicsLean.num x ∧
      LateRep shiftQ.ctx defaultSchedule shiftQ.L scalarView σ (Val.ofNat v) := rfl

/-- The underlying claims stay exposed (criterion 3). -/
example : type_of% @shiftQ.soundAt = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog shiftQ.pub)) = Val.ofNat x → CandRep shiftQ.ctx shiftQ.L scalarView σ v →
    numGraph shiftQ.body x v := rfl

/--
info: 'Cleap.Bridge.U3Tests.shiftQ.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms shiftQ.graph_iff
/--
info: 'Cleap.Bridge.U3Tests.shiftQ.soundAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms shiftQ.soundAtRead
/--
info: 'Cleap.Bridge.U3Tests.shiftQ.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms shiftQ.coversAtRead

/-- A shift by two, under a coefficient: `2 * (v - 2)`. -/
@[logic] def shift2 : N :=
  let x : N := free; let y : N := free; atom!(2 * y ≤ x) &> N.succ (N.succ y)

/--
info: #logic_graph Cleap.Bridge.U3Tests.shift2: public input x : N; private bindings: free y
observation: the result, of type N
shift2.graph: the graph, relating each public input to the results it admits
shift2.graph_iff: at the input x, the number v is in the graph exactly when 2 ≤ v ∧ 2 * (v - 2) ≤ x (on numbers: the result is the private unknown plus 2, removed by the shift law; the lower bound 2 ≤ v is part of the graph)
-/
#guard_msgs in #logic_graph shift2 public x

example : type_of% @shift2.graph_iff = ∀ (x v : Nat),
    selGraph shift2.sel shift2.body (Val.ofNat x, ()) (Val.ofNat v) ↔ 2 ≤ v ∧ 2 * (v - 2) ≤ x := rfl

/-! ## T1: the lower bound is part of the law -/

/-- `v = k - 1` for `k = 1` (`v = 0`, at `x = 0`): not a result. -/
theorem t1_not_result : ¬ selGraph shiftQ.sel shiftQ.body (Val.ofNat 0, ()) (Val.ofNat 0) :=
  fun h => absurd ((shiftQ.graph_iff 0 0).mp h).1 (by decide)

/-- A scratch law without the lower bound admits it: `x ≤ v - 1` holds at `x = v = 0`. -/
theorem t1_scratch_admits : (fun x v : Nat => x ≤ v - 1) 0 0 := by decide

/-- So the scratch law is not the graph. -/
theorem t1_scratch_wrong : ¬ ∀ x v : Nat,
    selGraph shiftQ.sel shiftQ.body (Val.ofNat x, ()) (Val.ofNat v) ↔ x ≤ v - 1 :=
  fun h => t1_not_result ((h 0 0).mpr t1_scratch_admits)

/-- The general form checked before the brief: with `P := (· = 0)`, `k = 1`, `v = 0`, `P (v - k)`
holds and no `y` has `P y ∧ 0 = y + 1`. -/
theorem t1_general : ¬ ∀ (P : Nat → Prop) (k v : Nat), (∃ y, P y ∧ v = y + k) ↔ P (v - k) :=
  fun h => by
    obtain ⟨y, -, hy⟩ := (h (· = 0) 1 0).mpr rfl
    exact absurd hy (by omega)

/-! ## U3.2, D2: a private unknown fixed by an equation -/

/-- D2's query: `y = x + 1` and another guard on `y`; the result `x`. -/
@[logic] def substQ : N :=
  let x : N := free; let y : N := free; atom!(y = x + 1) &> atom!(y ≤ 5) &> x

/--
info: #logic_graph Cleap.Bridge.U3Tests.substQ: public input x : N; private bindings: free y
observation: the result, of type N
substQ.graph: the graph, relating each public input to the results it admits
substQ.graph_iff: at the input x, the result v is in the graph exactly when x + 1 ≤ 5 ∧ v = Val.ofNat x (the private unknown is fixed by a guard, solved as y = x + 1, and substituted)
-/
#guard_msgs in #logic_graph substQ public x

/-- **D2**: `y := x + 1` substituted into the other guard; the equation itself is gone. -/
example : type_of% @substQ.graph_iff = ∀ (x : Nat) (v : Val .nat),
    selGraph substQ.sel substQ.body (Val.ofNat x, ()) v ↔ x + 1 ≤ 5 ∧ v = Val.ofNat x := rfl

/--
info: #logic_graph_sound Cleap.Bridge.U3Tests.substQ:
  substQ.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  substQ.soundAtRead: the same, read through substQ.graph_iff
-/
#guard_msgs in #logic_graph_sound substQ
/--
info: #logic_graph_covers Cleap.Bridge.U3Tests.substQ at `Cleap.Bridge.defaultSchedule`:
  substQ.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  substQ.coversAtRead: the same, read through substQ.graph_iff
-/
#guard_msgs in #logic_graph_covers substQ

example : type_of% @substQ.soundAtRead = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog substQ.pub)) = Val.ofNat x → CandRep substQ.ctx substQ.L scalarView σ v →
    x + 1 ≤ 5 ∧ v = Val.ofNat x := rfl

example : type_of% @substQ.coversAtRead = ∀ (x : Nat) (v : Val .nat), x + 1 ≤ 5 ∧ v = Val.ofNat x →
    ∃ σ, Dom substQ.ctx (iface substQ.pub) σ ∧ σ (.prog substQ.pub) = KicsLean.num x ∧
      LateRep substQ.ctx defaultSchedule substQ.L scalarView σ v := rfl

/--
info: 'Cleap.Bridge.U3Tests.substQ.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms substQ.graph_iff
/--
info: 'Cleap.Bridge.U3Tests.substQ.soundAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms substQ.soundAtRead
/--
info: 'Cleap.Bridge.U3Tests.substQ.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms substQ.coversAtRead

/-- The unknown on the right with coefficient `-1`: `x + 3 = y + 1` solved as `y = x + 2`. -/
@[logic] def substNeg : N :=
  let x : N := free; let y : N := free; atom!(x ≤ y) &> atom!(x + 3 = y + 1) &> x

/--
info: #logic_graph Cleap.Bridge.U3Tests.substNeg: public input x : N; private bindings: free y
observation: the result, of type N
substNeg.graph: the graph, relating each public input to the results it admits
substNeg.graph_iff: at the input x, the result v is in the graph exactly when x ≤ x + 2 ∧ v = Val.ofNat x (the private unknown is fixed by a guard, solved as y = x + 2, and substituted)
-/
#guard_msgs in #logic_graph substNeg public x

example : type_of% @substNeg.graph_iff = ∀ (x : Nat) (v : Val .nat),
    selGraph substNeg.sel substNeg.body (Val.ofNat x, ()) v ↔ x ≤ x + 2 ∧ v = Val.ofNat x := rfl

/-! ## T2: `e` mentions `y`; `e` may fail to denote a number -/

/-- `y = y + x`: `y` on both sides, not solved (L3's case), the existential form, labelled. -/
@[logic] def bothSides : N := let x : N := free; let y : N := free; atom!(y = y + x) &> x

/--
info: #logic_graph Cleap.Bridge.U3Tests.bothSides: public input x : N; private bindings: free y
observation: the result, of type N
bothSides.graph: the graph, relating each public input to the results it admits
bothSides.graph_iff: at the input x, the result v is in the graph exactly when ∃ y, y = y + x ∧ v = Val.ofNat x (the existential form: an equation in the private unknown with a coefficient other than one, or with the unknown on both sides, is not solved, since that needs divisibility and sign reasoning; the unknown stays quantified)
-/
#guard_msgs in #logic_graph bothSides public x

example : type_of% @bothSides.graph_iff = ∀ (x : Nat) (v : Val .nat),
    selGraph bothSides.sel bothSides.body (Val.ofNat x, ()) v ↔
      ∃ y : Nat, y = y + x ∧ v = Val.ofNat x := rfl

/-- `y + x = 7`: `e = 7 - x` denotes a number only when `x ≤ 7`; that premise is in the graph. -/
@[logic] def substPrem : N :=
  let x : N := free; let y : N := free; atom!(y + x = 7) &> atom!(y ≤ 2) &> x

/--
info: #logic_graph Cleap.Bridge.U3Tests.substPrem: public input x : N; private bindings: free y
observation: the result, of type N
substPrem.graph: the graph, relating each public input to the results it admits
substPrem.graph_iff: at the input x, the result v is in the graph exactly when x ≤ 7 ∧ 7 - x ≤ 2 ∧ v = Val.ofNat x (the private unknown is fixed by a guard, solved as y + x = 7, and substituted; the premise x ≤ 7 says that the substituted term is a number)
-/
#guard_msgs in #logic_graph substPrem public x

example : type_of% @substPrem.graph_iff = ∀ (x : Nat) (v : Val .nat),
    selGraph substPrem.sel substPrem.body (Val.ofNat x, ()) v ↔
      x ≤ 7 ∧ 7 - x ≤ 2 ∧ v = Val.ofNat x := rfl

/-- At `x = 9` the premise fails: 9 is not a result ... -/
theorem t2_premise : ¬ selGraph substPrem.sel substPrem.body (Val.ofNat 9, ()) (Val.ofNat 9) :=
  fun h => absurd ((substPrem.graph_iff 9 _).mp h).1 (by decide)

/-- ... though the substituted guard alone, over truncated subtraction, holds there. -/
theorem t2_without_premise : 7 - 9 ≤ 2 ∧ (Val.ofNat 9 : Val .nat) = Val.ofNat 9 := ⟨by decide, rfl⟩

/--
info: #logic_graph_sound Cleap.Bridge.U3Tests.substPrem:
  substPrem.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  substPrem.soundAtRead: the same, read through substPrem.graph_iff
-/
#guard_msgs in #logic_graph_sound substPrem
/--
info: 'Cleap.Bridge.U3Tests.substPrem.soundAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms substPrem.soundAtRead

/-! ## T3: L3's case, a coefficient other than one -/

/-- `2 * y = x`: not solved; the existential form, labelled. -/
@[logic] def coefTwo : N := let x : N := free; let y : N := free; atom!(2 * y = x) &> x

/--
info: #logic_graph Cleap.Bridge.U3Tests.coefTwo: public input x : N; private bindings: free y
observation: the result, of type N
coefTwo.graph: the graph, relating each public input to the results it admits
coefTwo.graph_iff: at the input x, the result v is in the graph exactly when ∃ y, 2 * y = x ∧ v = Val.ofNat x (the existential form: an equation in the private unknown with a coefficient other than one, or with the unknown on both sides, is not solved, since that needs divisibility and sign reasoning; the unknown stays quantified)
-/
#guard_msgs in #logic_graph coefTwo public x

example : type_of% @coefTwo.graph_iff = ∀ (x : Nat) (v : Val .nat),
    selGraph coefTwo.sel coefTwo.body (Val.ofNat x, ()) v ↔
      ∃ y : Nat, 2 * y = x ∧ v = Val.ofNat x := rfl

/-! ## U3.3, D3: total extension for a pair of numbers -/

/-- **D3**: componentwise; the converse binds a permitted free value. -/
example {Γ : Cleap.Source.Ctx} {b : Cleap.Source.Ty} (ρ : Env Γ)
    (t : Tm (.pair .nat .nat :: Γ) b) (v : Val b) :
    Derives ρ (.let_ .free t) v ↔
      ∃ n m : Nat, Derives (.cons (.pair (Val.ofNat n) (Val.ofNat m)) ρ) t v :=
  Cleap.Bridge.GraphRead.let_free_iff_pair ρ t v

/-! ## U3.3, D4: a private pair read through `p.1` twice and `p.2` once -/

/-! Step G8.4: the test command `#u3_read_step`, which applied the read step to the joint route
before the commands did, is retired; `#logic_graph`, `#logic_graph_sound` and
`#logic_graph_covers` now emit `graph_iff`, `soundAtRead` and `coversAtRead` on the joint route. -/

/-- D4's query: a public number, a private pair; one guard reading `p.1` twice and `p.2` once. -/
@[logic] def pairQ : N :=
  let x : N := free; let p : N × N := free; atom!(x + p.1 + p.2 ≤ p.1) &> x

#guard_msgs (drop info) in #logic_pair_source pairQ
/--
info: #logic_graph Cleap.Bridge.U3Tests.pairQ: public input x : N; private bindings: free p
observation: the result, of type N
pairQ.graph: the graph, relating each public input to the results it admits
pairQ.graph_iff: at the input x, the result v is in the graph exactly when ∃ p₁ p₂, x + (p₁ + p₂) ≤ p₁ ∧ v = Val.ofNat x (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph pairQ public x
/--
info: #logic_graph_sound Cleap.Bridge.U3Tests.pairQ:
  pairQ.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  pairQ.soundAtRead: the same, read through pairQ.graph_iff
  the closed soundness is `Cleap.Bridge.U3Tests.pairQ.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound pairQ
/--
info: #logic_graph_covers Cleap.Bridge.U3Tests.pairQ at `Cleap.Bridge.defaultSchedule`:
  pairQ.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pairQ.coversAtRead: the same, read through pairQ.graph_iff
  the closed coverage is `Cleap.Bridge.U3Tests.pairQ.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers pairQ

/-- **D4**: two existential numbers, one for each field; `p.1`'s two reads share `p₁`. -/
example : type_of% @pairQ.graph_iff = ∀ (x : Nat) (v : Val .nat),
    selGraph pairQ.sel pairQ.body (Val.ofNat x, ()) v ↔
      ∃ p₁ p₂ : Nat, x + (p₁ + p₂) ≤ p₁ ∧ v = Val.ofNat x := rfl

example : type_of% @pairQ.soundAtRead = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    numAt σ [0] = Val.ofNat x → CandRep pairQ.ctx pairQ.L scalarView σ v →
    ∃ p₁ p₂ : Nat, x + (p₁ + p₂) ≤ p₁ ∧ v = Val.ofNat x := rfl

/--
info: 'Cleap.Bridge.U3Tests.pairQ.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms pairQ.graph_iff
/--
info: 'Cleap.Bridge.U3Tests.pairQ.soundAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms pairQ.soundAtRead
/--
info: 'Cleap.Bridge.U3Tests.pairQ.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms pairQ.coversAtRead

/-! ## T4: a reader that gives `p.1` two witnesses is wrong -/

/-- The scratch reading with independent witnesses `a`, `a'` for the two reads of `p.1`. -/
def scratchTwo (x : Nat) (v : Val .nat) : Prop :=
  ∃ a a' b : Nat, x + a + b ≤ a' ∧ v = Val.ofNat x

/-- At `x = 1` the scratch reading admits the result 1 ... -/
theorem t4_scratch : scratchTwo 1 (Val.ofNat 1) := ⟨0, 1, 0, by decide, rfl⟩

/-- ... which the generated graph excludes: `1 + p₁ + p₂ ≤ p₁` has no solution. -/
theorem t4_graph : ¬ selGraph pairQ.sel pairQ.body (Val.ofNat 1, ()) (Val.ofNat 1) := fun h => by
  obtain ⟨a, b, hab, -⟩ := (pairQ.graph_iff 1 _).mp h
  omega

/-- At `x = 0` both agree that 0 is a result: the difference is the sharing, not the fragment. -/
example : selGraph pairQ.sel pairQ.body (Val.ofNat 0, ()) (Val.ofNat 0) :=
  (pairQ.graph_iff 0 _).mpr ⟨0, 0, by decide, rfl⟩

/-! ## Registration and rollback -/

/-- A query in L1's shape, for the fixtures. -/
@[logic] def regS : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> atom!(y ≤ 4) &> N.succ y

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 17 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regS public x

/--
info: #logic_graph Cleap.Bridge.U3Tests.regS: public input x : N; private bindings: free y
observation: the result, of type N
regS.graph: the graph, relating each public input to the results it admits
regS.graph_iff: at the input x, the number v is in the graph exactly when 1 ≤ v ∧ x ≤ v - 1 ∧ v - 1 ≤ 4 (on numbers: the result is the private unknown plus 1, removed by the shift law; the lower bound 1 ≤ v is part of the graph)
regS.exists_iff: at the input x, a result exists exactly when x ≤ 4 (the selection law: the guards at the lower endpoint of the private unknown's interval); regS.endpoint_mem: there the result x + 1 is one
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 14, types 0, source 0, auxiliaries 3, known 0, remainder 0
  recorded Cleap.Bridge.U3Tests.regS.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regS.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regS.endpoint_mem (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regS.exists_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regS.graph (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regS.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regS.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regS.pub (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regS.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regS.pubs (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regS.pubsNodup (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regS.pubsTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regS.sel (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regS.toRef_eq (Cleap.Meta.generatedProofExt)
  auxiliary private _proof_<n> (tactic lemma of Cleap.Bridge.U3Tests.regS.exists_iff)
  auxiliary private _proof_<n> (tactic lemma of Cleap.Bridge.U3Tests.regS.exists_iff)
  auxiliary private _proof_<n> (tactic lemma of Cleap.Bridge.U3Tests.regS.exists_iff)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regS public x

/-- A query in L2's shape, for the fixtures. -/
@[logic] def regE : N := let x : N := free; let y : N := free; atom!(y + x = 4) &> x

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regE public x

/--
info: #logic_graph Cleap.Bridge.U3Tests.regE: public input x : N; private bindings: free y
observation: the result, of type N
regE.graph: the graph, relating each public input to the results it admits
regE.graph_iff: at the input x, the result v is in the graph exactly when x ≤ 4 ∧ v = Val.ofNat x (the private unknown is fixed by a guard, solved as y + x = 4, and substituted; the premise x ≤ 4 says that the substituted term is a number)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 12, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U3Tests.regE.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regE.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regE.graph (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regE.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.pub (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regE.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.pubs (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regE.pubsNodup (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.pubsTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.sel (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regE.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regE public x

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regE

/--
info: #logic_graph_sound Cleap.Bridge.U3Tests.regE:
  regE.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  regE.soundAtRead: the same, read through regE.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U3Tests.regE.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.sndAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regE.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regE

/-- A private-pair query for the joint route's read-step fixtures (step G8.4). -/
@[logic] def regP : N := let x : N := free; let p : N × N := free; atom!(x + p.2 ≤ p.1) &> x

#guard_msgs (drop info) in #logic_pair_source regP

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regP public x

/--
info: #logic_graph Cleap.Bridge.U3Tests.regP: public input x : N; private bindings: free p
observation: the result, of type N
regP.graph: the graph, relating each public input to the results it admits
regP.graph_iff: at the input x, the result v is in the graph exactly when ∃ p₁ p₂, x + p₂ ≤ p₁ ∧ v = Val.ofNat x (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U3Tests.regP.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regP.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regP.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regP.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regP.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regP.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U3Tests.regP.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regP.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regP.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regP public x

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regP

/--
info: #logic_graph_sound Cleap.Bridge.U3Tests.regP:
  regP.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  regP.soundAtRead: the same, read through regP.graph_iff
  the closed soundness is `Cleap.Bridge.U3Tests.regP.sourceA` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U3Tests.regP.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regP.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U3Tests.regP.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regP

end Cleap.Bridge.U3Tests
