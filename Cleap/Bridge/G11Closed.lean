import Cleap.Bridge.GraphDecide

/-!
# Cleap.Bridge.G11Closed: the closed shared choice, and no guard (step G11, parts 1 to 3)

doc/TASK-G11.md H1, H2, Y1 to Y5, T1, T4, T5. G10's queries need a guard over a public pair; these have
neither.

* **T1, H1** (`closedZ`): the closed `let z := 0 <|> 1; (z, z)` through the public commands only: the
  readable graph is a predicate on the result alone (Y2), with soundness, coverage and correctness by
  the public assembler, the two members and the two excluded pairs by request.
* **H2** (`closedZ_diagonal`): every result of the graph is `(z, z)`; so is every observation of the
  source (`closedZ_obs`).
* **Y4** (`closedInd`, `closedM`): two independent choices have all four pairs; the generator that
  gives the second read its own root is refused with no guard to help.
* **Y1, T4** (`partialZ`): no guard costs nothing: the program is its result, the telescope's roots
  are the choice's alone, and a query with a failed field has the answers of its run, none.
* **G11.2** (`numZ`, `closedN`): the number route, with a public number and without one.
* **Y5, T5** (`zy`): a private number with no bound: the graph, and a point decision refused with its
  reason.
* The registration and rollback fixtures are `Cleap/Bridge/E5Fixtures/ClosedGraph.lean`.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val Total Obs Derives)
open Cleap.Bridge.Graph (selGraph)

namespace Cleap.Bridge.G11Closed

/-! ## H1, T1: the closed query -/

@[logic] def closedZ : N × N :=
  let z : N := N.zero <|> N.succ N.zero; (z, z)

/--
info: closedZ.source: the answers of `Cleap.Bridge.G11Closed.closedZ` are exactly the observations of its source term, registered as `source`:
  let z := 0 <|> 1; (z, z)
-/
#guard_msgs in
#logic_pair_source closedZ

/--
info: #logic_graph Cleap.Bridge.G11Closed.closedZ: no public input; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N × N
closedZ.graph: the graph, the results the query admits
closedZ.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph closedZ

/--
info: closedZ.graph_iff : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  selGraph closedZ.sel closedZ.body () v ↔ ∃ z, (z = 0 ∨ z = 1) ∧ v = (Val.ofNat z).pair (Val.ofNat z)
-/
#guard_msgs in
#check @closedZ.graph_iff

/--
info: #logic_graph_sound Cleap.Bridge.G11Closed.closedZ:
  closedZ.soundAt: every result the search represents is in the graph; it holds at every schedule
  closedZ.soundAtRead: the same, read through closedZ.graph_iff
  the closed soundness is `Cleap.Bridge.G11Closed.closedZ.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound closedZ

/--
info: #logic_graph_covers Cleap.Bridge.G11Closed.closedZ at `Cleap.Bridge.defaultSchedule`:
  closedZ.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  closedZ.coversAtRead: the same, read through closedZ.graph_iff
  the closed coverage is `Cleap.Bridge.G11Closed.closedZ.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers closedZ

/--
info: closedZ.soundAtRead : ∀ (σ : KicsLean.Valuation) (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  Graph.CandRep closedZ.ctx closedZ.L scalarView σ v → ∃ z, (z = 0 ∨ z = 1) ∧ v = (Val.ofNat z).pair (Val.ofNat z)
-/
#guard_msgs in
#check @closedZ.soundAtRead

/--
info: closedZ.coversAtRead : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  (∃ z, (z = 0 ∨ z = 1) ∧ v = (Val.ofNat z).pair (Val.ofNat z)) →
    ∃ σ, Graph.Dom closedZ.ctx closedZ.iface σ ∧ Graph.LateRep closedZ.ctx defaultSchedule closedZ.L scalarView σ v
-/
#guard_msgs in
#check @closedZ.coversAtRead

/--
info: #logic_derive_claims Cleap.Bridge.G11Closed.closedZ (from its source theorem closedZ.sourceA):
  certified: closedZ.certified
  sound: closedZ.sound
  covered: closedZ.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: closedZ.correct
-/
#guard_msgs in
#logic_derive_claims closedZ

/--
info: logic_correct% Cleap.Bridge.G11Closed.closedZ: correctness for the reader's relation (`logic_correct_reader%` asks for it by name), at `Cleap.Bridge.defaultSchedule`
-/
#guard_msgs in
example := logic_correct% closedZ

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.closedZ: Cleap.Bridge.G11Closed.closedZ.has00: the result is in the graph (a witness among the 2 decision(s) of the shared choice(s) [z], by `decide`)
-/
#guard_msgs in
#logic_graph_decide closedZ [] (.pair (.ofNat 0) (.ofNat 0)) as has00

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.closedZ: Cleap.Bridge.G11Closed.closedZ.has11: the result is in the graph (a witness among the 2 decision(s) of the shared choice(s) [z], by `decide`)
-/
#guard_msgs in
#logic_graph_decide closedZ [] (.pair (.ofNat 1) (.ofNat 1)) as has11

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.closedZ: Cleap.Bridge.G11Closed.closedZ.no01: the result is not in the graph: excluded under each of the 2 decision(s) of the shared choice(s) [z] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide closedZ [] (.pair (.ofNat 0) (.ofNat 1)) as no01

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.closedZ: Cleap.Bridge.G11Closed.closedZ.no10: the result is not in the graph: excluded under each of the 2 decision(s) of the shared choice(s) [z] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide closedZ [] (.pair (.ofNat 1) (.ofNat 0)) as no10

/--
info: closedZ.no01 : ¬selGraph closedZ.sel closedZ.body () ((Val.ofNat 0).pair (Val.ofNat 1))
-/
#guard_msgs in
#check @closedZ.no01

/-- The readable graph is the two pairs. -/
theorem closedZ_two (v : Val (.pair .nat .nat)) : selGraph closedZ.sel closedZ.body () v ↔
    v = (Val.ofNat 0).pair (Val.ofNat 0) ∨ v = (Val.ofNat 1).pair (Val.ofNat 1) := by
  rw [closedZ.graph_iff]
  constructor
  · rintro ⟨z, rfl | rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, .inl rfl, rfl⟩
    · exact ⟨1, .inr rfl, rfl⟩

/-! ## H2: the diagonal law -/

/-- **H2**: every result in the closed query's graph has equal fields. -/
theorem closedZ_diagonal (v : Val (.pair .nat .nat))
    (h : selGraph closedZ.sel closedZ.body () v) : ∃ w : Val .nat, Total w ∧ v = w.pair w := by
  obtain ⟨z, -, rfl⟩ := (closedZ.graph_iff v).mp h
  exact ⟨Val.ofNat z, Total.ofNat z, rfl⟩

/-- **H2, at the source**: with no public binder the graph is the source's observations, so every
total result of the closed source has equal fields. -/
theorem closedZ_obs (v : Val (.pair .nat .nat)) (h : Obs (source% closedZ) v) :
    ∃ w : Val .nat, Total w ∧ v = w.pair w := closedZ_diagonal v h

/-! ## Y4: the control and the mutant -/

/-- **The control**: two independent choices. -/
@[logic] def closedInd : N × N :=
  let a : N := N.zero <|> N.succ N.zero; let b : N := N.zero <|> N.succ N.zero; (a, b)

/--
info: #logic_graph Cleap.Bridge.G11Closed.closedInd: no public input; private unknowns: none; shared choices: a, b (step G10)
observation: the result, of type N × N
closedInd.graph: the graph, the results the query admits
closedInd.graph_iff: the result v is in the graph exactly when ∃ a, (a = 0 ∨ a = 1) ∧ ∃ b, (b = 0 ∨ b = 1) ∧ v = Val.pair (Val.ofNat a) (Val.ofNat b) (nested existentials in binding order, one per private binder: a, b; step G9.1)
-/
#guard_msgs in
#logic_graph closedInd

/-- All four pairs. -/
theorem closedInd_four (a b : Nat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    selGraph closedInd.sel closedInd.body () ((Val.ofNat a).pair (Val.ofNat b)) :=
  (closedInd.graph_iff _).mpr ⟨a, ha, b, hb, rfl⟩

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.closedInd: Cleap.Bridge.G11Closed.closedInd.has01: the result is in the graph (a witness among the 4 decision(s) of the shared choice(s) [a,
 b], by `decide`)
-/
#guard_msgs in
#logic_graph_decide closedInd [] (.pair (.ofNat 0) (.ofNat 1)) as has01

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.closedInd: Cleap.Bridge.G11Closed.closedInd.has10: the result is in the graph (a witness among the 4 decision(s) of the shared choice(s) [a,
 b], by `decide`)
-/
#guard_msgs in
#logic_graph_decide closedInd [] (.pair (.ofNat 1) (.ofNat 0)) as has10

@[logic] def closedM : N × N :=
  let z : N := N.zero <|> N.succ N.zero; (z, z)

/--
error: #logic_pair_source: the shared binding 1 is realised on two roots ([0] and [0, 0])
-/
#guard_msgs in
set_option logic.pairSource.mutantSplitChoiceRoot true in
#logic_pair_source closedM

/--
error: #logic_graph: the pair's joint readers (as for `#logic_pair_source`) refuse: the shared binding 1 is realised on two roots ([0] and [0, 0])
-/
#guard_msgs in
set_option logic.pairSource.mutantSplitChoiceRoot true in
#logic_graph closedM

-- The retry without the mutant.
#guard_msgs (drop info) in
#logic_graph closedM

/-- The reading the mutant would give (`closedInd`'s form) is not the closed query's graph. -/
example : ¬ ∀ v, selGraph closedZ.sel closedZ.body () v ↔
    ∃ a, (a = 0 ∨ a = 1) ∧ ∃ b, (b = 0 ∨ b = 1) ∧ v = (Val.ofNat a).pair (Val.ofNat b) :=
  fun h => closedZ.no01 ((h _).mpr ⟨0, .inl rfl, 1, .inr rfl, rfl⟩)

/-! ## Y1, T4: no guard is no guard -/

/-- The program is its result under the one binding: no atom is posted, at any fuel. -/
example (n : Nat) (s : KicsLean.Supply) : closedZ.L n s =
    (let z := Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => N.L.zero) (fun _ => N.L.succ N.L.zero)
     Prod.L.mk z z) := by cases n <;> rfl

/-- **T4**: a query with no guard whose result has a failed field. -/
@[logic] def partialZ : N × N :=
  let z : N := N.zero <|> N.succ N.zero; (z, (failed : N))

/--
info: partialZ.source: the answers of `Cleap.Bridge.G11Closed.partialZ` are exactly the observations of its source term, registered as `source`:
  let z := 0 <|> 1; (z, failed)
-/
#guard_msgs in
#logic_pair_source partialZ

/--
info: #logic_graph Cleap.Bridge.G11Closed.partialZ: no public input; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N × N
partialZ.graph: the graph, the results the query admits
partialZ.graph: the joint form (no arithmetic restatement: a result that is not built from the inputs (`failed`)); the claims are stated over it
-/
#guard_msgs in
#logic_graph partialZ

#guard_msgs (drop info) in
#logic_graph_sound partialZ
#guard_msgs (drop info) in
#logic_graph_covers partialZ

/-- The source has no total result: its second field is a failure. -/
theorem partialZ_none (v : Val (.pair .nat .nat)) : ¬ Obs (source% partialZ) v := by
  rintro ⟨ht, h⟩
  obtain ⟨_, _, h⟩ := Derives.let_iff.mp h
  rcases Derives.pair_iff.mp h with rfl | ⟨v₁, v₂, rfl, _, h₂⟩
  · cases ht
  · obtain ⟨_, t₂⟩ := Total.pair_iff.mp ht
    exact t₂.ne_bot (Derives.failed_iff.mp h₂)

/-- **T4, the run**: the program has no answer at any fuel, as its source has none
(`partialZ.source`). -/
theorem partialZ_run (b : Cleap.Std.N × Cleap.Std.N) :
    ¬ KicsLean.answers partialZ.ctx partialZ.L b :=
  fun h => partialZ_none _ ((partialZ.source b).mpr h)

/-- A guardless query with an unused failed binding has `closedZ`'s results: the binding costs
nothing either. -/
@[logic] def unusedFail : N × N :=
  let z : N := N.zero <|> N.succ N.zero
  let _y : N := failed
  (z, z)

/--
info: #logic_graph Cleap.Bridge.G11Closed.unusedFail: no public input; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N × N
unusedFail.graph: the graph, the results the query admits
unusedFail.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph unusedFail

/-! ## G11.2: the number route -/

/-- A shared choice over a public number, no guard. -/
@[logic] def numZ : N :=
  let x : N := free; let z : N := x <|> N.succ x; z

/--
info: #logic_graph Cleap.Bridge.G11Closed.numZ: public input x : N; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N
numZ.graph: the graph, relating each public input to the results it admits
numZ.graph_iff: at the input x, the result v is in the graph exactly when ∃ z, (z = x ∨ z = x + 1) ∧ v = Val.ofNat z (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph numZ public x

/--
info: numZ.graph_iff : ∀ (x : Nat) (v : Val Source.Ty.nat),
  selGraph numZ.sel numZ.body (Val.ofNat x, ()) v ↔ ∃ z, (z = x ∨ z = x + 1) ∧ v = Val.ofNat z
-/
#guard_msgs in
#check @numZ.graph_iff

/--
info: #logic_graph_sound Cleap.Bridge.G11Closed.numZ:
  numZ.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  numZ.soundAtRead: the same, read through numZ.graph_iff
-/
#guard_msgs in
#logic_graph_sound numZ

/--
info: #logic_graph_covers Cleap.Bridge.G11Closed.numZ at `Cleap.Bridge.defaultSchedule`:
  numZ.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  numZ.coversAtRead: the same, read through numZ.graph_iff
-/
#guard_msgs in
#logic_graph_covers numZ

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.numZ: Cleap.Bridge.G11Closed.numZ.has4: the result is in the graph at the input (a witness among the 2 decision(s) of the shared choice(s) [z], by `decide`)
-/
#guard_msgs in
#logic_graph_decide numZ [3] (.ofNat 4) as has4

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.numZ: Cleap.Bridge.G11Closed.numZ.no5: the result is not in the graph at the input: excluded under each of the 2 decision(s) of the shared choice(s) [z] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide numZ [3] (.ofNat 5) as no5

/-- The same with a guard on the public number: the guard is the only conjunct added. -/
@[logic] def numG : N :=
  let x : N := free; let z : N := x <|> N.succ x; atom!(x ≤ 3) &> z

/--
info: #logic_graph Cleap.Bridge.G11Closed.numG: public input x : N; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N
numG.graph: the graph, relating each public input to the results it admits
numG.graph_iff: at the input x, the result v is in the graph exactly when ∃ z, (z = x ∨ z = x + 1) ∧ x ≤ 3 ∧ v = Val.ofNat z (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph numG public x

/-- A closed number. -/
@[logic] def closedN : N :=
  let z : N := N.zero <|> N.succ N.zero; z

/--
info: #logic_graph Cleap.Bridge.G11Closed.closedN: no public input; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N
closedN.graph: the graph, the results the query admits
closedN.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ v = Val.ofNat z (nested existentials in binding order, one per private binder: z; step G9.1)
-/
#guard_msgs in
#logic_graph closedN

/--
info: #logic_graph_sound Cleap.Bridge.G11Closed.closedN:
  closedN.soundAt: every result the search represents is in the graph; it holds at every schedule
  closedN.soundAtRead: the same, read through closedN.graph_iff
-/
#guard_msgs in
#logic_graph_sound closedN

/--
info: #logic_graph_covers Cleap.Bridge.G11Closed.closedN at `Cleap.Bridge.defaultSchedule`:
  closedN.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  closedN.coversAtRead: the same, read through closedN.graph_iff
-/
#guard_msgs in
#logic_graph_covers closedN

/--
info: closedN.coversAt : ∀ (v : Val Source.Ty.nat),
  selGraph closedN.sel closedN.body () v →
    ∃ σ,
      Graph.Dom closedN.ctx (Graph.ifaceN closedN.pubs) σ ∧
        Graph.LateRep closedN.ctx defaultSchedule closedN.L scalarView σ v
-/
#guard_msgs in
#check @closedN.coversAt

/--
info: #logic_graph_decide Cleap.Bridge.G11Closed.closedN: Cleap.Bridge.G11Closed.closedN.no2: the result is not in the graph: excluded under each of the 2 decision(s) of the shared choice(s) [z] (by `decide`)
-/
#guard_msgs in
#logic_graph_decide closedN [] (.ofNat 2) as no2

/--
info: #logic_derive_claims Cleap.Bridge.G11Closed.closedN:
  certified: closedN.certified
  sound: closedN.sound
  covered: closedN.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: closedN.correct
-/
#guard_msgs in
#logic_derive_claims closedN

/-! ## Y5, T5: a private number with no bound -/

@[logic] def zy : N × N :=
  let z : N := N.zero <|> N.succ N.zero; let y : N := free; (z, y)

/--
info: #logic_graph Cleap.Bridge.G11Closed.zy: no public input; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N × N
zy.graph: the graph, the results the query admits
zy.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ ∃ y, v = Val.pair (Val.ofNat z) (Val.ofNat y) (nested existentials in binding order, one per private binder: z, y; step G9.1)
-/
#guard_msgs in
#logic_graph zy

/--
info: #logic_graph_sound Cleap.Bridge.G11Closed.zy:
  zy.soundAt: every result the search represents is in the graph; it holds at every schedule
  zy.soundAtRead: the same, read through zy.graph_iff
  the closed soundness is `Cleap.Bridge.G11Closed.zy.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound zy

/--
info: #logic_graph_covers Cleap.Bridge.G11Closed.zy at `Cleap.Bridge.defaultSchedule`:
  zy.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  zy.coversAtRead: the same, read through zy.graph_iff
  the closed coverage is `Cleap.Bridge.G11Closed.zy.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers zy

/--
error: #logic_graph_decide: the private unknown `y` of `Cleap.Bridge.G11Closed.zy` ranges over all numbers (it is not bounded by a shared choice): no finite case split decides the point
-/
#guard_msgs in
#logic_graph_decide zy [] (.pair (.ofNat 0) (.ofNat 7)) as pt

/-- The refusal left the graph: the point is a member, by its witnesses. -/
theorem zy_mem (n : Nat) : selGraph zy.sel zy.body () ((Val.ofNat 0).pair (Val.ofNat n)) :=
  (zy.graph_iff _).mpr ⟨0, .inl rfl, n, rfl⟩

/-- And a first field outside the choice is excluded for every `y`. -/
theorem zy_not (n : Nat) : ¬ selGraph zy.sel zy.body () ((Val.ofNat 2).pair (Val.ofNat n)) := by
  intro h
  obtain ⟨z, hz, y, e⟩ := (zy.graph_iff _).mp h
  rw [Val.pair.injEq] at e
  have := Cleap.Source.Val.ofNat_injective e.1
  omega

/-! ## A public pair with no guard, and the refusals that stay (Y2) -/

/-- A public number and no guard: the pair of its two reads. -/
@[logic] def pubNoGuard : N × N :=
  let x : N := free; (x, x)

/--
info: #logic_graph Cleap.Bridge.G11Closed.pubNoGuard: public input x : N; private unknowns: none
observation: the result, of type N × N
pubNoGuard.graph: the graph, relating each public input to the results it admits
pubNoGuard.graph_iff: at the input x, the result v is in the graph exactly when v = Val.pair (Val.ofNat x) (Val.ofNat x)
-/
#guard_msgs in
#logic_graph pubNoGuard public x

/--
error: #logic_graph: `w` is not a leading unknown of `Cleap.Bridge.G11Closed.closedZ` (a binder `let w := free` before anything else); its leading unknowns are []
-/
#guard_msgs in
#logic_graph closedZ public w

@[logic] def closedZ' : N × N :=
  let z : N := N.zero <|> N.succ N.zero; (z, z)

-- A request that names a binder that is not there, and one that names the choice.
/--
error: #logic_graph: `w` is not a leading unknown of `Cleap.Bridge.G11Closed.closedZ'` (a binder `let w := free` before anything else); its leading unknowns are []
-/
#guard_msgs in
#logic_graph closedZ' public w

/--
error: #logic_graph: `z` is not a leading unknown of `Cleap.Bridge.G11Closed.closedZ'` (a binder `let z := free` before anything else); its leading unknowns are []
-/
#guard_msgs in
#logic_graph closedZ' public z

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G11Closed.closedZ.graph_iff' depends on axioms: [propext]
-/
#guard_msgs in #print axioms closedZ.graph_iff
/--
info: 'Cleap.Bridge.G11Closed.closedZ.source' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms closedZ.source
/--
info: 'Cleap.Bridge.G11Closed.closedZ.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms closedZ.coversAtRead
/--
info: 'Cleap.Bridge.G11Closed.closedZ.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms closedZ.correct
/--
info: 'Cleap.Bridge.G11Closed.closedZ.no01' depends on axioms: [propext]
-/
#guard_msgs in #print axioms closedZ.no01
/--
info: 'Cleap.Bridge.G11Closed.closedZ_obs' depends on axioms: [propext]
-/
#guard_msgs in #print axioms closedZ_obs
/--
info: 'Cleap.Bridge.G11Closed.partialZ_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms partialZ_run
/--
info: 'Cleap.Bridge.G11Closed.numZ.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms numZ.coversAtRead
/--
info: 'Cleap.Bridge.G11Closed.closedN.coversAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms closedN.coversAt

end Cleap.Bridge.G11Closed
