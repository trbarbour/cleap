import Cleap.Tests.Basic
import Cleap.Bridge.G17Proj
import Cleap.Bridge.G12Claims
import Cleap.Bridge.GraphTele

/-!
# Cleap.Bridge.G17Tests: projections wherever a value may stand (step G17.1)

Tests of doc/TASK-G17.md E1 to E5: T1 to T5. The searches run the lifted programs; each list is the whole answer, with
its repetitions.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Tests (answers answersAre)
open Cleap.Source (Val)

namespace Cleap.Bridge.G17Tests

/-! ## T1: the fields exchanged -/

@[logic] def swap (q : N × N) : N × N := (q.2, q.1)

/-- The match that it stands for. -/
@[logic] def swapM (q : N × N) : N × N := match q with | (a, b) => (b, a)

@[logic] def choiceInField : N × N := let q : N × N := (zero, zero <|> succ zero); swap q

/-- **A choice between two pairs**: the two pairs exchanged, and not the four that two choices would give. -/
@[logic] def choiceOfPairs : N × N := let q : N × N := (zero, succ zero) <|> (succ zero, zero); swap q

/-- The same with the projections in place. -/
@[logic] def choiceInPlace : N × N := let q : N × N := (zero, succ zero) <|> (succ zero, zero); (q.2, q.1)

#guard answersAre (choiceInField.L 4 []) [(zero, zero), (succ zero, zero)]
#guard answersAre (choiceOfPairs.L 4 []) [(succ zero, zero), (zero, succ zero)]
#guard answersAre (choiceInPlace.L 4 []) [(succ zero, zero), (zero, succ zero)]

/-! ## T2: the other field isn't demanded (E2) -/

@[logic] def slow : N → N
  | N.zero => N.zero
  | N.succ n => slow n

@[logic] def first (q : N × N) : N := q.1

@[logic] def firstM (q : N × N) : N := match q with | (a, _) => a

@[logic] def besideFailure : N := let q : N × N := (succ zero, failed); q.1

/-- The second field runs out of fuel at every fuel: `slow` looks for an end of a number that nobody knows. -/
@[logic] def besideSlow : N := let q : N × N := (succ zero, slow free); q.1

@[logic] def slowField : N := let q : N × N := (succ zero, slow free); q.2

#guard answersAre (besideFailure.L 0) [succ zero]
#guard answersAre (besideSlow.L 0 []) [succ zero]
#guard answersAre (besideSlow.L 2 []) [succ zero]
/-- info: ([none, none], [some (Cleap.Std.N.zero), some (Cleap.Std.N.zero), none, none]) -/
#guard_msgs in #eval (answers 32 (slowField.L 0 []), answers 32 (slowField.L 2 []))

/-! ## T3: one choice in the first field, read twice (E3) -/

@[logic] def both : N × N := let q : N × N := (zero <|> succ zero, zero); (q.1, q.1)

#guard answersAre (both.L 4 []) [(zero, zero), (succ zero, succ zero)]

/-- **The mutant**: each projection computes the pair again, with a choice of its own. -/
def bothTwice (_ : Nat) (s : KicsLean.Supply) : Prod.L Cleap.Std.N.L Cleap.Std.N.L :=
  let pair := fun k => Prod.L.mk (β := Cleap.Std.N.L)
    (Cleap.choice2 (Cleap.Supply.idAt k s) (fun _ => Cleap.Std.N.L.zero) fun _ => Cleap.Std.N.L.zero.succ) .zero
  .mk (Prod.L.fstO (pair 0)) (Prod.L.fstO (pair 1))

#guard answersAre (bothTwice 4 []) [(zero, zero), (zero, succ zero), (succ zero, zero), (succ zero, succ zero)]

/-- The source reads one choice: it doesn't derive `(0, 1)`. -/
theorem both_source : ¬ Source.Derives .nil (source% both) (.pair (.ofNat 0) (.ofNat 1)) := by
  intro h
  obtain ⟨u, hu, h⟩ := Source.Derives.let_iff.mp h
  obtain ⟨h₁, h₂⟩ := Source.Derives.pair_pair_iff.mp h
  have r₁ := (Source.Derives.fst_iff.mp h₁).resolve_left (by intro e; cases e)
  have r₂ := (Source.Derives.fst_iff.mp h₂).resolve_left (by intro e; cases e)
  have p₁ := Source.Derives.var_iff.mp r₁
  have p₂ := Source.Derives.var_iff.mp r₂
  change _ ⊑ u at p₁ p₂
  rcases Source.Derives.pair_iff.mp hu with rfl | ⟨a, b, rfl, -, -⟩
  · cases p₁
  · cases p₁ with | pair p₁ _ => cases p₂ with | pair p₂ _ => cases p₁; cases p₂

/-- The mutant has that result, so the source's meaning refuses it: which statement tells the two apart. -/
theorem bothTwice_result : ∃ σ, KicsLean.JointSem.semA σ (bothTwice 1 []) = .value (N.zero, N.succ N.zero) := by
  refine ⟨fun i => .app (if i = Cleap.Supply.idAt 0 [] then 0 else 1) [], ?_⟩
  decide +kernel

/-! ## T4: both fields demanded -/

@[logic] def leftFails : N × N := let q : N × N := (failed, zero); (q.2, q.1)
@[logic] def rightFails : N × N := let q : N × N := (zero, failed); (q.2, q.1)

#guard answersAre (leftFails.L 4) []
#guard answersAre (rightFails.L 4) []

/-! ## Where a projection may stand

As a result, a scrutinee, an argument, an operand of `=:=`, below another projection, in a recursive call; and of an
expression, which is bound first (E4). -/

@[logic] def scrutinee (q : N × N) : N := match q.1 with | N.zero => q.2 | N.succ n => n
@[logic] def nested (q : (N × N) × N) : N := q.1.2
@[logic] def ofCall : N := (swap (zero, zero <|> succ zero)).1
@[logic] def turn : N → N × N → N
  | N.zero, q => q.1
  | N.succ n, q => turn n (q.2, q.1)
@[logic] def unified : N := let p : N × N := free; (p.1 =:= p.2) &> (p.1 =:= succ zero) &> p.2
@[logic] def runs : N × N :=
  let q : N × N := (zero, succ zero) <|> (succ (succ zero), zero)
  (scrutinee q, turn (succ zero) q)
@[logic] def runNested : N := nested ((zero, zero <|> succ zero), failed)

#guard answersAre (ofCall.L 4 []) [zero, succ zero]
#guard (KicsLean.searchAt unified.L 4).answers.map (fun a => (KicsLean.N.L.toNat? (N.L.toRef a.value))) == [some 1]
#guard answersAre (runs.L 4 []) [(succ zero, succ zero), (succ zero, zero)]
#guard answersAre (runNested.L 4 []) [zero, succ zero]

/-- The generated evidence of a definition with a projection of its parameter: scope, typing, bound, keys, legality. -/
example := And.intro @swap.L.good (And.intro @swap.L.typed (And.intro @swap.L.aw (And.intro @swap.L.keys (And.intro @swap.L.legal @swap.L.mono))))

/-! ## T5: the projection and the match that it stands for -/

section Match
open KicsLean Cleap.Bridge.G17Proj

theorem firstM_pair (x y : Cleap.Std.N.L) : ∀ n, firstM.L n (.mk x y) = x
  | 0 | _ + 1 => rfl

/-- The generated match returns the first field, from fuel 1 on. (At fuel 0 it is cut on a pair that isn't known yet,
as every `match` on an unknown is; the projection has nothing to wait for.) -/
theorem firstM_isField (n : Nat) : IsField (fun x _ => x) (firstM.L (n + 1)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, fun _ => ⟨firstM.L n, rfl, firstM_pair _ _ n⟩⟩

/-- **`q.1` and `match q with | (a, _) => a` have the same results**, for every pair, fuel and valuation. -/
theorem first_same (n : Nat) (σ : Valuation) (q : Prod.L Cleap.Std.N.L Cleap.Std.N.L) :
    JointSem.semA σ (first.L (n + 1) q) = JointSem.semA σ (firstM.L (n + 1) q) :=
  fst_is_match readsN (firstM_isField n) σ q

end Match

/-! ### The same graph -/

/-- A free pair with a constraint on a field; the fields exchanged. -/
@[logic] def low : N × N := let q : N × N := free; atom!(q.1 ≤ 2) &> (q.2, q.1)

@[logic] def lowM : N × N := let q : N × N := free; atom!(q.1 ≤ 2) &> (match q with | (a, b) => (b, a))

/-- One field, and the pair private. -/
@[logic] def one : N := let q : N × N := free; atom!(q.1 ≤ 2) &> q.1

@[logic] def oneM : N := let q : N × N := free; atom!(q.1 ≤ 2) &> (match q with | (a, _) => a)

/--
info: low.sourceA: the answers of `Cleap.Bridge.G17Tests.low` are exactly the observations of its source term (joint reading), registered as `source`:
  let q := free; atom!(q.1 ≤ 2) &> (q.2, q.1)
-/
#guard_msgs in #logic_pair_source low
/--
info: #logic_graph Cleap.Bridge.G17Tests.low: public input q : N × N; private bindings: none
observation: the result, of type N × N
low.graph: the graph, relating each public input to the results it admits
low.graph_iff: at the input (k, j), the result v is in the graph exactly when k ≤ 2 ∧ v = Val.pair (Val.ofNat j) (Val.ofNat k)
-/
#guard_msgs in #logic_graph low public q
/--
info: #logic_derive_claims Cleap.Bridge.G17Tests.low (from its source theorem low.sourceA):
  certified: low.certified
  sound: low.sound
  covered: low.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: low.correct
-/
#guard_msgs in #logic_derive_claims low

/--
info: lowM.sourceA: the answers of `Cleap.Bridge.G17Tests.lowM` are exactly the observations of its source term (joint reading), registered as `source`:
  let q := free; atom!(q.1 ≤ 2) &> (match q with | (a, b) => (b, a))
-/
#guard_msgs in #logic_pair_source lowM
/--
info: #logic_graph Cleap.Bridge.G17Tests.lowM: public input q : N × N; private bindings: none
observation: the result, of type N × N
lowM.graph: the graph, relating each public input to the results it admits
lowM.graph_iff: at the input (k, j), the result v is in the graph exactly when k ≤ 2 ∧ v = Val.pair (Val.ofNat j) (Val.ofNat k)
-/
#guard_msgs in #logic_graph lowM public q
/--
info: #logic_derive_claims Cleap.Bridge.G17Tests.lowM (from its source theorem lowM.sourceA):
  certified: lowM.certified
  sound: lowM.sound
  covered: lowM.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: lowM.correct
-/
#guard_msgs in #logic_derive_claims lowM

/--
info: one.sourceA: the answers of `Cleap.Bridge.G17Tests.one` are exactly the observations of its source term (joint reading), registered as `source`:
  let q := free; atom!(q.1 ≤ 2) &> q.1
-/
#guard_msgs in #logic_pair_source one
/--
info: #logic_graph Cleap.Bridge.G17Tests.one: no public input; private bindings: free q
observation: the result, of type N
one.graph: the graph, the results the query admits
one.graph_iff: the result v is in the graph exactly when ∃ q₁ q₂, q₁ ≤ 2 ∧ v = Val.ofNat q₁ (the existential form: the private pair contributes two numbers, q₁ and q₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph one
/--
info: #logic_derive_claims Cleap.Bridge.G17Tests.one (from its source theorem one.sourceA):
  certified: one.certified
  sound: one.sound
  covered: one.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: one.correct
-/
#guard_msgs in #logic_derive_claims one

/--
info: oneM.sourceA: the answers of `Cleap.Bridge.G17Tests.oneM` are exactly the observations of its source term (joint reading), registered as `source`:
  let q := free; atom!(q.1 ≤ 2) &> (match q with | (a, n) => a)
-/
#guard_msgs in #logic_pair_source oneM
/--
info: #logic_graph Cleap.Bridge.G17Tests.oneM: no public input; private bindings: free q
observation: the result, of type N
oneM.graph: the graph, the results the query admits
oneM.graph_iff: the result v is in the graph exactly when ∃ q₁ q₂, q₁ ≤ 2 ∧ v = Val.ofNat q₁ (the existential form: the private pair contributes two numbers, q₁ and q₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph oneM
/--
info: #logic_derive_claims Cleap.Bridge.G17Tests.oneM (from its source theorem oneM.sourceA):
  certified: oneM.certified
  sound: oneM.sound
  covered: oneM.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: oneM.correct
-/
#guard_msgs in #logic_derive_claims oneM

/-- **The two graphs are one relation**: the first with the fields exchanged. -/
theorem low_same (k j : Nat) (v : Val (.pair .nat .nat)) :
    Graph.selGraph low.sel low.body ((Val.ofNat k).pair (Val.ofNat j), ()) v ↔
      Graph.selGraph lowM.sel lowM.body ((Val.ofNat k).pair (Val.ofNat j), ()) v :=
  (low.graph_iff k j v).trans (lowM.graph_iff k j v).symm

/-- And the second, with a private pair. -/
theorem one_same (v : Val .nat) :
    Graph.selGraph one.sel one.body () v ↔ Graph.selGraph oneM.sel oneM.body () v :=
  (one.graph_iff v).trans (oneM.graph_iff v).symm

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.G17Proj.fst_is_match' depends on axioms: [propext] -/
#guard_msgs in #print axioms G17Proj.fst_is_match
/-- info: 'Cleap.Bridge.G17Tests.first_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms first_same
/--
info: 'Cleap.Bridge.G17Tests.both_source' depends on axioms: [propext]
-/
#guard_msgs in #print axioms both_source
/--
info: 'Cleap.Bridge.G17Tests.low.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms low.correct
/--
info: 'Cleap.Bridge.G17Tests.low.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms low.graph_iff

end Cleap.Bridge.G17Tests
