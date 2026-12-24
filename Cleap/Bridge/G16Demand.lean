import Cleap.Bridge.G12Claims
import Cleap.Bridge.GraphTele
import Cleap.Bridge.P11Alias

/-!
# Cleap.Bridge.G16Demand: what a guard hides, the emitter's mutants, and what stays refused (step G16)

Tests of doc/TASK-G16.md E2, E3, E8: T2, T3 and T9. The conjunction in a graph is sound because the program looks at
nothing behind a guard that is false: not at a failure, and not at a computation that the fuel cuts.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)

set_option guard_msgs.diff false

namespace Cleap.Bridge.G16Demand

/-! ## T3: a false first guard, and what stands behind it -/

/-- A failing operand behind the false guard. -/
@[logic] def hidesFailure : N × N :=
  let p : N × N := free; let c : N := N.zero; let z : N := failed
  atom!(1 ≤ c) &> atom!(z ≤ 1) &> p

/-- It recurs on its argument, and spends fuel at each step. -/
@[logic] def slow : N → N
  | N.zero => N.zero
  | N.succ n => slow n

/-- An operand behind the false guard that needs more fuel than any one run has. -/
@[logic] def hidesFuel : N × N :=
  let p : N × N := free; let c : N := N.zero
  atom!(1 ≤ c) &> match p with | (x, y) => let z : N := slow x; atom!(z ≤ 1) &> (x, y)

/-- The control: the same operand in front. -/
@[logic] def showsFuel : N × N :=
  let p : N × N := free; let c : N := N.zero
  match p with | (x, y) => let z : N := slow x; atom!(z ≤ 1) &> atom!(1 ≤ c) &> (x, y)

/-- **The failure is not looked at**: at every fuel and under every valuation the program means a failure because the
first atom is false, whatever stands behind it. -/
theorem hidesFailure_semA (n : Nat) (σ : KicsLean.Valuation) :
    KicsLean.JointSem.semA (β := N × N) σ (hidesFailure.L n KicsLean.Supply.root) = .fail := by
  have h : hidesFailure.L n KicsLean.Supply.root =
      G16Guards.below [.guard (.prog [1]) ⟨[], 1, .le⟩] KicsLean.NonDet.fail := by cases n <;> rfl
  rw [h]
  exact G16Guards.semA_hidden σ _ (a := ⟨[], 1, .le⟩) (show false ≠ true from Bool.false_ne_true) _

/-- What stands behind the false guard is cut at fuel 0, below the opening of the pair. -/
theorem hidesFuel_cut : hidesFuel.L 0 KicsLean.Supply.root =
    G16Guards.below [.guard (.prog [1]) ⟨[], 1, .le⟩, .opening [0]] KicsLean.NonDet.cut := rfl

/-- **The cut is not looked at**: the program means a failure and never a cut, at fuel 0 too. -/
theorem hidesFuel_semA (σ : KicsLean.Valuation) :
    KicsLean.JointSem.semA (β := N × N) σ (hidesFuel.L 0 KicsLean.Supply.root) = .fail := by
  rw [hidesFuel_cut]
  exact G16Guards.semA_hidden σ _ (a := ⟨[], 1, .le⟩) (show false ≠ true from Bool.false_ne_true) _

/-- The control meets the operand first: no guard stands above the cut. -/
theorem showsFuel_cut : showsFuel.L 0 KicsLean.Supply.root =
    G16Guards.below [.opening [0]] KicsLean.NonDet.cut := rfl

/-- The source agrees: behind a condition that doesn't succeed, a guarded term derives the undefined value only. -/
theorem hidden_source {Γ : Cleap.Source.Ctx} {ρ : Cleap.Source.Env Γ} (e : Cleap.Source.Tm Γ (.pair .nat .nat))
    (v : Val (.pair .nat .nat)) : Cleap.Source.Derives ρ (.guard (.atom .le [] 1) e) v ↔ v = .bot :=
  G16Guards.hidden (by rw [Cleap.Source.Derives.atom_one_iff]; simp [Cleap.Source.linVal, Cleap.Source.Rel.test]) e v

-- The reader has no numeral and no unknown for either operand, and says so; it doesn't call the graph empty.

/--
error: #logic_pair_source: no result is left: the program fails where its next guard would post
-/
#guard_msgs in #logic_pair_source hidesFailure

/--
error: #logic_pair_source: a pair below a choice (the choice comes before the pair)
-/
#guard_msgs in #logic_pair_source hidesFuel

/-! A shared operand, and a second guard that contradicts the first. -/

@[logic] def sharedOperand : N × N :=
  let p : N × N := free; let y : N := free; atom!(y ≤ p.1) &> atom!(p.2 ≤ y) &> (y, y)

@[logic] def contradicts : N × N :=
  let p : N × N := free; atom!(p.1 ≤ 1) &> atom!(2 ≤ p.1) &> p

/--
info: Cleap.Bridge.G16Demand.sharedOperand.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Demand.sharedOperand.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guards: 2, each with its own identity, taken one at a time (step G16)
  1. on [2]: an atom of 2 terms (the number on [1], field 0; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
  2. on [3]: an atom of 2 terms (field 1, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source sharedOperand

/--
info: #logic_graph Cleap.Bridge.G16Demand.sharedOperand: no public input; private bindings: free p, y
observation: the result, of type N × N
sharedOperand.graph: the graph, the results the query admits
sharedOperand.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ y, y ≤ p₁ ∧ p₂ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, y; step G9.1)
-/
#guard_msgs in #logic_graph sharedOperand

/--
info: #logic_derive_claims Cleap.Bridge.G16Demand.sharedOperand (from its source theorem sharedOperand.sourceA):
  certified: sharedOperand.certified
  sound: sharedOperand.sound
  covered: sharedOperand.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: sharedOperand.correct
-/
#guard_msgs in #logic_derive_claims sharedOperand

/--
info: contradicts.sourceA: the answers of `Cleap.Bridge.G16Demand.contradicts` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ 1) &> (atom!(2 ≤ p.1) &> p)
-/
#guard_msgs in #logic_pair_source contradicts

/--
info: #logic_graph Cleap.Bridge.G16Demand.contradicts: no public input; private bindings: free p
observation: the result, of type N × N
contradicts.graph: the graph, the results the query admits
contradicts.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ 1 ∧ 2 ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph contradicts

theorem contradicts_none (v : Val (.pair .nat .nat)) :
    ¬ Graph.selGraph contradicts.sel contradicts.body () v := by
  rw [contradicts.graph_iff]
  rintro ⟨_, _, h, h', _⟩
  omega

/-! ## T2: the emitter's mutants

Each misreads the second guard of `eqm` in the claimed layers. The key equation states every guard with its identity,
so it refuses all three. The exchange is the one that would say nothing false of the results: with the identities kept
and the atoms exchanged the graph is the same (`meaning_swap`), and only the equation tells the two programs apart. -/

@[logic] def eqm : N × N :=
  let p : N × N := free; atom!(p.1 = p.2) &> atom!(1 ≤ p.1) &> p

/--
error: #logic_pair_source: the mutant `mutantSecondGuard` (drop) misreads the second guard, and the key equation of the program's guards is refused
-/
#guard_msgs in
set_option logic.pairSource.mutantSecondGuard "drop" in
#logic_pair_source eqm

/--
error: #logic_pair_source: the mutant `mutantSecondGuard` (swap) misreads the second guard, and the key equation of the program's guards is refused
-/
#guard_msgs in
set_option logic.pairSource.mutantSecondGuard "swap" in
#logic_pair_source eqm

/--
error: #logic_pair_source: the mutant `mutantSecondGuard` (sameId) misreads the second guard, and the key equation of the program's guards is refused
-/
#guard_msgs in
set_option logic.pairSource.mutantSecondGuard "sameId" in
#logic_pair_source eqm

/--
info: eqm.sourceA: the answers of `Cleap.Bridge.G16Demand.eqm` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 = p.2) &> (atom!(1 ≤ p.1) &> p)
-/
#guard_msgs in #logic_pair_source eqm

/-! ## T9: `=:=` beside a guard, by name; and the neighbours that are out of this step's scope -/

/--
error: #logic_pair_source: a `=:=` behind a guard, the guard on [2]: the joint route reads atoms there, and a `=:=` gives an unknown a value instead of posting one (step G16)
-/
#guard_msgs in #logic_pair_source P11Alias.m6

/--
error: #logic_pair_source: a `=:=` behind a guard, the guard on [2]: the joint route reads atoms there, and a `=:=` gives an unknown a value instead of posting one (step G16)
-/
#guard_msgs in #logic_pair_source P11Alias.m7

/--
error: #logic_pair_source: a `=:=` behind a guard, the guard on [2]: the joint route reads atoms there, and a `=:=` gives an unknown a value instead of posting one (step G16)
-/
#guard_msgs in #logic_pair_source P11Alias.m8

@[logic] def unifyFirst : N × N :=
  let p : N × N := free; let x : N := free; (x =:= N.zero) &> atom!(1 ≤ p.1) &> p

@[logic] def unifyBetween : N × N :=
  let p : N × N := free; let x : N := free; atom!(1 ≤ p.1) &> (x =:= N.zero) &> atom!(1 ≤ p.2) &> p

@[logic] def twoPairs : N × N :=
  let p : N × N := free; let q : N × N := free; atom!(1 ≤ p.1) &> atom!(p.1 ≤ q.2) &> p

@[logic] def innerFree : N × N :=
  let p : N × N := free; atom!(1 ≤ p.1) &> (let y : N := free; atom!(y ≤ p.2) &> (y, y))

@[logic] def inField : N × N :=
  let x : N := free; let y : N := free; atom!(1 ≤ x) &> (x, atom!(1 ≤ y) &> y)

/--
error: #logic_pair_source: a `=:=` beside another guard, the guard on [2]: the joint route reads atoms there, and a `=:=` gives an unknown a value instead of posting one (step G16)
-/
#guard_msgs in #logic_pair_source unifyFirst

/--
error: #logic_pair_source: a `=:=` beside another guard, the guard on [3]: the joint route reads atoms there, and a `=:=` gives an unknown a value instead of posting one (step G16)
-/
#guard_msgs in #logic_pair_source unifyBetween

/--
error: #logic_pair_source: an atom on fields of two pairs (the joint route reads one pair per atom)
-/
#guard_msgs in #logic_pair_source twoPairs

/--
info: innerFree.sourceA: the answers of `Cleap.Bridge.G16Demand.innerFree` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(1 ≤ p.1) &> (let y := free; atom!(y ≤ p.2) &> (y, y))
-/
#guard_msgs in #logic_pair_source innerFree

/--
error: #logic_pair_source: a guard inside a field of the result (the joint route reads the guards before the result)
-/
#guard_msgs in #logic_pair_source inField

/--
info: 'Cleap.Bridge.G16Demand.hidesFuel_semA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms hidesFuel_semA
/--
info: 'Cleap.Bridge.G16Demand.hidden_source' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms hidden_source

end Cleap.Bridge.G16Demand
