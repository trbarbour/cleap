import Cleap.Bridge.A12Tests
import Cleap.Bridge.G17Behind
import Cleap.Bridge.G17Tests

/-!
# Cleap.Bridge.G17Review: the tests that the review of the Lean work asked for (step G17)

doc/TASK-G17.md, T9 to T12, added after doc/REVIEW-LEAN-THROUGH-413.md.

* **T9.** The fields exchanged with nothing in front, a choice between two pairs, a choice in a field that nobody reads.
* **T10.** A guard that fails in front of an unknown; one that holds, and the unknown used twice behind it.
* **T11.** What the projection and the match have in common at each fuel, and what they don't.
* **T12.** An applied `fun` (step A12) together with a projection.
-/

open KicsLean Cleap.Bridge.G17Proj
open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Tests (answersAre)
open Cleap.Source (Val)

set_option linter.unusedVariables false

namespace Cleap.Bridge.G17Review

@[logic] def coin : N := zero <|> succ zero

/-! ## T9: no guard in front -/

/-- The fields exchanged. Its source theorem and its graph are in `G17Behind`. -/
example (v : Val (.pair .nat .nat)) :
    Graph.selGraph G17Behind.sw.sel G17Behind.sw.body () v ↔
      Graph.selGraph G17Behind.swM.sel G17Behind.swM.body () v := by
  rw [G17Behind.sw.graph_iff, G17Behind.swM.graph_iff]

/-- A choice between two pairs, by a second name and with a projection of a projection's pair. -/
@[logic] def together : N × N :=
  let q : N × N := (zero, succ zero) <|> (succ zero, zero); let r : N × N := (q.2, q.1); (r.1, q.1)

#guard answersAre (together.L 4 []) [(succ zero, zero), (zero, succ zero)]

/-- A choice in the field that nobody reads. -/
@[logic] def unread : N := let q : N × N := (succ zero, coin); q.1
/-- The same choice in the field that is read. -/
@[logic] def read : N := let q : N × N := (succ zero, coin); q.2

/-- **The choice isn't demanded**: the program is the numeral, at every fuel and supply, with no choice in it. -/
theorem unread_value (n : Nat) (s : Supply) : unread.L n s = Cleap.Std.N.L.zero.succ := by cases n <;> rfl

#guard answersAre (unread.L 4 []) [succ zero]
#guard answersAre (read.L 4 []) [zero, succ zero]

/-! ## T10: demand and identity behind a guard

The meaning is in `G17Behind`: `fails` has no result, and `failsSlow` means a failure where what stands behind the guard
is cut (`failsSlow_semA`, `failsSlow_behind`), both read off the layers. Here the search is asked as well. -/

/-- Guards that exclude each other, in front of an unknown that `slow` would look into for ever. -/
@[logic] def closed : N × N :=
  let c : N := zero; let x : N := free
  atom!(1 ≤ x) &> atom!(x ≤ c) &> (let y : N := free; let z : N := G17Behind.slow y; (z, y))
/-- The same, but the guards hold. -/
@[logic] def opened : N × N :=
  let c : N := succ zero; let x : N := free
  atom!(1 ≤ x) &> atom!(x ≤ c) &> (let y : N := free; let z : N := G17Behind.slow y; (z, y))

/-- The nodes that a round of the search visits, and its candidates, where a guard may spend `slice` on the solver. -/
def visited (P : Program (Prod.L Cleap.Std.N.L Cleap.Std.N.L)) (S : TypingCtx) (slice j : Nat) : Nat × Nat :=
  let r := roundI (β := N × N) S slice defaultSchedule P j
  (r.nodes, r.candidates.length)

/--
info: ((2, 0), (2, 0), 16, 2)
-/
#guard_msgs in
#eval (visited closed.L closed.ctx 4 4, visited closed.L closed.ctx 4 6, visited closed.L closed.ctx 0 4)
/--
info: ((16, 7), 64, 31)
-/
#guard_msgs in
#eval (visited opened.L opened.ctx 4 4, visited opened.L opened.ctx 4 6)

/-- A guard over numbers alone, and no unknown in the program. -/
@[logic] def noUnknown : N × N := let c : N := zero; atom!(1 ≤ c) &> (c, c)
/- **What the search doesn't settle**: the solver refutes by two atoms that bound one unknown, so the result stays, marked
as undecided. It is so without any unknown, so it isn't of this step (REPORT-G17, P1). -/
/-- info: (1, true) -/
#guard_msgs in
#eval let r := roundI (β := N × N) noUnknown.ctx 4 defaultSchedule noUnknown.L 4; (r.candidates.length, r.flags.undecided)

/-- The guard holds, and the unknown behind it is used twice. -/
@[logic] def holds : N × N := let c : N := succ zero; atom!(1 ≤ c) &> (let x : N := free; (x, x))
/-- **The mutant**: an unknown for each use. -/
@[logic] def holdsTwice : N × N :=
  let c : N := succ zero; atom!(1 ≤ c) &> (let x : N := free; let y : N := free; (x, y))

/--
info: holds.sourceA: the answers of `Cleap.Bridge.G17Review.holds` are exactly the observations of its source term (joint reading), registered as `source`:
  let c := 1; atom!(1 ≤ c) &> (let x := free; (x, x))
-/
#guard_msgs in
#logic_pair_source holds
/--
info: #logic_graph Cleap.Bridge.G17Review.holds: no public input; private bindings: deterministic c
observation: the result, of type N × N
holds.graph: the graph, the results the query admits
holds.graph_iff: the result v is in the graph exactly when 1 ≤ 1 ∧ ∃ x, v = Val.pair (Val.ofNat x) (Val.ofNat x)
-/
#guard_msgs in
#logic_graph holds
/--
info: holdsTwice.sourceA: the answers of `Cleap.Bridge.G17Review.holdsTwice` are exactly the observations of its source term (joint reading), registered as `source`:
  let c := 1; atom!(1 ≤ c) &> (let x := free; let y := free; (x, y))
-/
#guard_msgs in
#logic_pair_source holdsTwice
/--
info: #logic_graph Cleap.Bridge.G17Review.holdsTwice: no public input; private bindings: deterministic c
observation: the result, of type N × N
holdsTwice.graph: the graph, the results the query admits
holdsTwice.graph_iff: the result v is in the graph exactly when 1 ≤ 1 ∧ ∃ x y, v = Val.pair (Val.ofNat x) (Val.ofNat y)
-/
#guard_msgs in
#logic_graph holdsTwice

/-- **One identity**: the layers have one unknown, and both fields of the result are at its root. -/
theorem holds_layers (n : Nat) : holds.L n Supply.root =
    G16Guards.below [.guard (.prog [0]) ⟨[], 0, .le⟩, .unknown [1]] (.mk (.hole (.prog [1])) (.hole (.prog [1]))) := by
  cases n <;> rfl

/-- The two fields of a result are equal, and the mutant has a result with two different ones. -/
theorem holds_same (a b : Nat) :
    Graph.selGraph holds.sel holds.body () ((Val.ofNat a).pair (Val.ofNat b)) → a = b := by
  rw [holds.graph_iff]
  rintro ⟨_, x, h⟩
  have h₁ := Cleap.Bridge.GraphRead.ofNat_eq_iff _ _ |>.mp (congrArg (fun | .pair a _ => a | .bot => .bot) h)
  have h₂ := Cleap.Bridge.GraphRead.ofNat_eq_iff _ _ |>.mp (congrArg (fun | .pair _ b => b | .bot => .bot) h)
  exact h₁.trans h₂.symm
theorem holdsTwice_other :
    Graph.selGraph holdsTwice.sel holdsTwice.body () ((Val.ofNat 0).pair (Val.ofNat 1)) :=
  (holdsTwice.graph_iff _).mpr ⟨Nat.le_refl 1, 0, 1, rfl⟩

/-- **In scope behind the guard only**: the rule asks that the root isn't among those in front, and with it there the
rule has nothing to say. -/
example : [1] ∉ ([] : List (List Nat)) := by decide
example : ¬ [1] ∉ [[1]] := by decide

/-! ## T11: the fuel -/

/-- The pair `(0, 0)` as the value of the unknown at `[0]`. -/
def zeros : Valuation := Valuation.ofRoots fun _ => .app 0 [.app 0 [], .app 0 []]

/-- **At fuel 0 the match is cut on an unknown pair, and the projection isn't**: it has the result `0` there. -/
theorem zero_differs : JointSem.semA zeros (G17Tests.first.L 0 (.hole (.prog [0]))) = .value N.zero ∧
    JointSem.semA (β := N) zeros (G17Tests.firstM.L 0 (.hole (.prog [0]))) = .cut := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- So the match returns no field at fuel 0, and the fuel of `first_same` can't be dropped. -/
theorem firstM_not_isField : ¬ IsField (fun x _ => x) (G17Tests.firstM.L 0) := by
  intro h
  have e := fst_is_match G17Proj.readsN h zeros (.hole (.prog [0]))
  cases (zero_differs.1.symm.trans e).trans zero_differs.2

/-- From fuel 1 on the match still lists an alternative that the projection doesn't: a second one, which fails. So the
programs differ where the graphs are equal. -/
theorem second_fails (n : Nat) : ∃ alts : Nat → Cleap.Std.N.L,
    G17Tests.firstM.L (n + 1) (.hole (.prog [0])) = .choice (.prog [0]) [2] alts ∧ alts 1 = .fail :=
  ⟨_, rfl, rfl⟩
theorem no_second (n k : Nat) : ∃ alts : Nat → Cleap.Std.N.L,
    G17Tests.first.L (n + 1) (.hole (.prog [0])) = .choice (.prog [0]) [2] alts ∧ alts k = .hole (.arg 0 (.prog [0])) :=
  ⟨_, rfl, rfl⟩

/-! ## T12: an applied `fun` and a projection -/

/-- The recursive call is at the outer `fun`'s name, below its projections; the inner `fun` binds the same name. -/
@[logic] def turn : N → N × N → N
  | .zero, q => q.1 | .succ .zero, q => q.2
  | .succ (.succ n), q => n |> fun k => Cleap.Std.add (q.1 |> fun k => Cleap.Std.add k coin) (turn k (Cleap.Std.add coin q.2, q.1))
/-- With `n` written. -/
@[logic] def turnN : N → N × N → N
  | .zero, q => q.1 | .succ .zero, q => q.2
  | .succ (.succ n), q => n |> fun k => Cleap.Std.add (q.1 |> fun k => Cleap.Std.add k coin) (turnN n (Cleap.Std.add coin q.2, q.1))
/-- The call is at the inner name. -/
@[logic] def under : N → N × N → N
  | .zero, q => q.1 | .succ .zero, q => q.2
  | .succ (.succ n), q => q.1 |> fun k => Cleap.Std.add k (n |> fun k => under k (Cleap.Std.add coin q.2, q.1))
@[logic] def underN : N → N × N → N
  | .zero, q => q.1 | .succ .zero, q => q.2
  | .succ (.succ n), q => q.1 |> fun k => Cleap.Std.add k (n |> fun k => underN n (Cleap.Std.add coin q.2, q.1))

-- The code is the same, so the supply and the identities of the choices are.
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code turn turnN
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code under underN
/--
info: [some (Cleap.Std.N.succ (Cleap.Std.N.zero)),
 some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero))),
 some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero))),
 some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero))))]
-/
#guard_msgs in
#eval Cleap.Tests.answers 64 (turn.L 12 [] (.succ (.succ .zero)) (.mk .zero (.succ .zero)))
/--
info: [some (Cleap.Std.N.succ (Cleap.Std.N.zero)),
 some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero))),
 some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero))),
 some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero))))]
-/
#guard_msgs in
#eval Cleap.Tests.answers 64 (turnN.L 12 [] (.succ (.succ .zero)) (.mk .zero (.succ .zero)))
/--
info: [some (Cleap.Std.N.succ (Cleap.Std.N.zero)), some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero)))]
-/
#guard_msgs in
#eval Cleap.Tests.answers 64 (under.L 12 [] (.succ (.succ .zero)) (.mk .zero (.succ .zero)))
/--
info: [some (Cleap.Std.N.succ (Cleap.Std.N.zero)), some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero)))]
-/
#guard_msgs in
#eval Cleap.Tests.answers 64 (underN.L 12 [] (.succ (.succ .zero)) (.mk .zero (.succ .zero)))

/-- For the source's meaning: the projection stands beside the recursion, whose own argument is passed on. -/
@[logic] def level : N → N × N → N
  | .zero, q => q.1 | .succ .zero, q => q.2
  | .succ (.succ n), q => n |> fun k => Cleap.Std.add (q |> fun k => k.2) (level k q)
@[logic] def levelN : N → N × N → N
  | .zero, q => q.1 | .succ .zero, q => q.2
  | .succ (.succ n), q => n |> fun k => Cleap.Std.add (q |> fun k => k.2) (levelN n q)
@[logic] def levelQ : N := let x : N := free; level x (zero, succ zero)
@[logic] def levelNQ : N := let x : N := free; levelN x (zero, succ zero)
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code level levelN
/-- **The source terms are the same**, so every graph that is read off them is. -/
theorem level_same_source : (source% levelQ) = (source% levelNQ) := rfl
/--
info: [some (Cleap.Std.N.succ (Cleap.Std.N.succ (Cleap.Std.N.zero)))]
-/
#guard_msgs in
#eval Cleap.Tests.answers 64 (level.L 12 (.succ (.succ (.succ .zero))) (.mk .zero (.succ .zero)))

/- A computed argument stays refused, with a projection beside it too. -/
/--
info: fail to show termination for
  Cleap.Bridge.G17Review.computed.G
with errors
failed to infer structural recursion:
Not considering parameter #1 of Cleap.Bridge.G17Review.computed.G:
  it is unchanged in the recursive calls
Not considering parameter #2 of Cleap.Bridge.G17Review.computed.G:
  it is unchanged in the recursive calls
Cannot use parameter #3:
  failed to eliminate recursive application
    G k✝ lvl✝ (Supply.site 0 s✝) (Prod.L.mk x_1.sndO x_1.fstO) k
Cannot use parameter x_1:
  failed to eliminate recursive application
    G k✝ lvl✝ (Supply.site 0 s✝) (Prod.L.mk x_1.sndO x_1.fstO) k
Cannot use parameter #5:
  failed to eliminate recursive application
    G k✝ lvl✝ (Supply.site 0 s✝) (Prod.L.mk x_1.sndO x_1.fstO) k


Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
                 x1 x_1 x3
-/
#guard_msgs in
#message @[logic] def computed : N → N × N → N
  | .zero, q => q.1 | .succ .zero, q => q.2 | .succ (.succ n), q => (id n) |> fun k => computed k (q.2, q.1)

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.G17Review.holds_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms holds_same
/--
info: 'Cleap.Bridge.G17Review.firstM_not_isField' depends on axioms: [propext]
-/
#guard_msgs in #print axioms firstM_not_isField
/--
info: 'Cleap.Bridge.G17Review.level_same_source' does not depend on any axioms
-/
#guard_msgs in #print axioms level_same_source

end Cleap.Bridge.G17Review
