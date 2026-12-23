import Cleap.Bridge.G12Claims
import Cleap.Bridge.GraphTele

/-!
# Cleap.Bridge.G14Pairs: numerals in the fields of closed pairs (steps G14.1, G14.3)

Tests of doc/TASK-G14.md: Y1 to Y3, Y5; T1 to T4, T6. A constant field is an equality with the constant: no
unknown is introduced for it, and none is in the graph. A shared numeral is one number in every field that reads
it. An atom over numerals is evaluated. The pairs that stay refused each name their cause (three of step G14's four:
step G15.2 serves the guard over no variable).
-/

open Cleap.Std (N)
open Cleap.Std.N

set_option guard_msgs.diff false

namespace Cleap.Bridge.G14Pairs

/-! ## T1: two constants, equal and different -/

@[logic] def same : N × N := (N.succ N.zero, N.succ N.zero)
@[logic] def diff : N × N := (N.zero, N.succ N.zero)

/--
info: same.source: the answers of `Cleap.Bridge.G14Pairs.same` are exactly the observations of its source term, registered as `source`:
  (1, 1)
-/
#guard_msgs in
#logic_pair_source same

/--
info: diff.source: the answers of `Cleap.Bridge.G14Pairs.diff` are exactly the observations of its source term, registered as `source`:
  (0, 1)
-/
#guard_msgs in
#logic_pair_source diff

/--
info: #logic_graph Cleap.Bridge.G14Pairs.same: no public input; private bindings: none
observation: the result, of type N × N
same.graph: the graph, the results the query admits
same.graph_iff: the result v is in the graph exactly when v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph same

/--
info: #logic_graph Cleap.Bridge.G14Pairs.diff: no public input; private bindings: none
observation: the result, of type N × N
diff.graph: the graph, the results the query admits
diff.graph_iff: the result v is in the graph exactly when v = Source.Val.pair (Source.Val.ofNat 0) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph diff

/--
info: #logic_derive_claims Cleap.Bridge.G14Pairs.same (from its source theorem same.sourceA):
  certified: same.certified
  sound: same.sound
  covered: same.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: same.correct
-/
#guard_msgs in
#logic_derive_claims same

/--
info: #logic_derive_claims Cleap.Bridge.G14Pairs.diff (from its source theorem diff.sourceA):
  certified: diff.certified
  sound: diff.sound
  covered: diff.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: diff.correct
-/
#guard_msgs in
#logic_derive_claims diff

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.same: Cleap.Bridge.G14Pairs.same.right: the result is in the graph (its condition holds, by `decide`)
-/
#guard_msgs in
#logic_graph_decide same [] (.pair (.ofNat 1) (.ofNat 1)) as right

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.same: Cleap.Bridge.G14Pairs.same.wrongFst: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide same [] (.pair (.ofNat 0) (.ofNat 1)) as wrongFst

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.same: Cleap.Bridge.G14Pairs.same.wrongSnd: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide same [] (.pair (.ofNat 1) (.ofNat 2)) as wrongSnd

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.diff: Cleap.Bridge.G14Pairs.diff.right: the result is in the graph (its condition holds, by `decide`)
-/
#guard_msgs in
#logic_graph_decide diff [] (.pair (.ofNat 0) (.ofNat 1)) as right

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.diff: Cleap.Bridge.G14Pairs.diff.wrongFst: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide diff [] (.pair (.ofNat 1) (.ofNat 1)) as wrongFst

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.diff: Cleap.Bridge.G14Pairs.diff.wrongSnd: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide diff [] (.pair (.ofNat 0) (.ofNat 0)) as wrongSnd

-- The public requests about the graph serve them too, also when the program takes no supply.
/--
info: #logic_graph_sound Cleap.Bridge.G14Pairs.diff:
  diff.soundAt: every result the search represents is in the graph; it holds at every schedule
  diff.soundAtRead: the same, read through diff.graph_iff
  the closed soundness is `Cleap.Bridge.G14Pairs.diff.source` (no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound diff

/--
info: #logic_graph_covers Cleap.Bridge.G14Pairs.diff at `Cleap.Bridge.defaultSchedule`:
  diff.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  diff.coversAtRead: the same, read through diff.graph_iff
  the closed coverage is `Cleap.Bridge.G14Pairs.diff.source` (no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers diff

/-! ## T2: a shared deterministic successor in both fields -/

@[logic] def shared : N × N :=
  let y : N := N.succ N.zero; (y, y)

/--
info: Cleap.Bridge.G14Pairs.shared.source: one application of `Cleap.Bridge.SourceLevel.env_result_rule` (binding); realisation: binding 1: the numeral 1, no unknown (`Real.det`; step G14.1)
guard: none (nothing is posted or evaluated for it; step G11.1)
result: keeps the realisation
registered as `source`
Cleap.Bridge.G14Pairs.shared.sourceA: the same, stated jointly (the program posts no atom), for `#logic_derive_claims`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source shared

/--
info: #logic_graph Cleap.Bridge.G14Pairs.shared: no public input; private bindings: deterministic y
observation: the result, of type N × N
shared.graph: the graph, the results the query admits
shared.graph_iff: the result v is in the graph exactly when v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph shared

/--
info: #logic_derive_claims Cleap.Bridge.G14Pairs.shared (from its source theorem shared.sourceA):
  certified: shared.certified
  sound: shared.sound
  covered: shared.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: shared.correct
-/
#guard_msgs in
#logic_derive_claims shared

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.shared: Cleap.Bridge.G14Pairs.shared.together: the result is in the graph (its condition holds, by `decide`)
-/
#guard_msgs in
#logic_graph_decide shared [] (.pair (.ofNat 1) (.ofNat 1)) as together

-- The fields are one number: a point where they differ is excluded.
/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.shared: Cleap.Bridge.G14Pairs.shared.apart: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide shared [] (.pair (.ofNat 1) (.ofNat 0)) as apart

/-- Successors of a shared numeral, and a numeral bound to another: one number each (Y1). -/
@[logic] def chain : N × N :=
  let y : N := N.succ N.zero; let z : N := N.succ y; (N.succ z, y)

#guard_msgs (drop info) in
#logic_pair_source chain

/--
info: #logic_graph Cleap.Bridge.G14Pairs.chain: no public input; private bindings: deterministic y, z
observation: the result, of type N × N
chain.graph: the graph, the results the query admits
chain.graph_iff: the result v is in the graph exactly when v = Source.Val.pair (Source.Val.ofNat 3) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph chain

/--
info: #logic_derive_claims Cleap.Bridge.G14Pairs.chain (from its source theorem chain.sourceA):
  certified: chain.certified
  sound: chain.sound
  covered: chain.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: chain.correct
-/
#guard_msgs in
#logic_derive_claims chain

/-! ## T3: the same with a guard that holds, and with one that can't -/

@[logic] def holds : N × N :=
  let y : N := N.succ N.zero; atom!(y ≤ 3) &> (y, y)

@[logic] def cant : N × N :=
  let y : N := N.succ N.zero; atom!(4 ≤ y) &> (y, y)

@[logic] def cantEq : N × N :=
  let y : N := N.succ N.zero; let z : N := N.succ y; atom!(y = z) &> (y, z)

/--
info: Cleap.Bridge.G14Pairs.holds.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G14Pairs.holds.guard_shape; realisation: binding 1: the numeral 1, no unknown (`Real.det`; step G14.1)
guard: an atom over the numbers [the numeral 1], no field of a pair (atom_reader_nums; keeps the realisation; step G15.2)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source holds

#guard_msgs (drop info) in
#logic_pair_source cant

#guard_msgs (drop info) in
#logic_pair_source cantEq

/--
info: #logic_graph Cleap.Bridge.G14Pairs.holds: no public input; private bindings: deterministic y
observation: the result, of type N × N
holds.graph: the graph, the results the query admits
holds.graph_iff: the result v is in the graph exactly when 1 ≤ 3 ∧ v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph holds

/--
info: #logic_graph Cleap.Bridge.G14Pairs.cant: no public input; private bindings: deterministic y
observation: the result, of type N × N
cant.graph: the graph, the results the query admits
cant.graph_iff: the result v is in the graph exactly when 4 ≤ 1 ∧ v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph cant

/--
info: #logic_graph Cleap.Bridge.G14Pairs.cantEq: no public input; private bindings: deterministic y, z
observation: the result, of type N × N
cantEq.graph: the graph, the results the query admits
cantEq.graph_iff: the result v is in the graph exactly when 1 = 2 ∧ v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat 2)
-/
#guard_msgs in
#logic_graph cantEq

/--
info: #logic_derive_claims Cleap.Bridge.G14Pairs.holds (from its source theorem holds.sourceA):
  certified: holds.certified
  sound: holds.sound
  covered: holds.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: holds.correct
-/
#guard_msgs in
#logic_derive_claims holds

/--
info: #logic_derive_claims Cleap.Bridge.G14Pairs.cant (from its source theorem cant.sourceA):
  certified: cant.certified
  sound: cant.sound
  covered: cant.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: cant.correct
-/
#guard_msgs in
#logic_derive_claims cant

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.holds: Cleap.Bridge.G14Pairs.holds.right: the result is in the graph (its condition holds, by `decide`)
-/
#guard_msgs in
#logic_graph_decide holds [] (.pair (.ofNat 1) (.ofNat 1)) as right

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.holds: Cleap.Bridge.G14Pairs.holds.wrong: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide holds [] (.pair (.ofNat 1) (.ofNat 2)) as wrong

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.cant: Cleap.Bridge.G14Pairs.cant.noResult: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide cant [] (.pair (.ofNat 1) (.ofNat 1)) as noResult

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.cantEq: Cleap.Bridge.G14Pairs.cantEq.noResult: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide cantEq [] (.pair (.ofNat 1) (.ofNat 2)) as noResult

/-- No pair is a result of `cant`, whatever its fields. -/
theorem cant_empty (v : Source.Val (.pair .nat .nat)) : ¬ Graph.selGraph cant.sel cant.body () v :=
  fun h => absurd ((cant.graph_iff v).mp h).1 (by decide)

/-! ## T4: one field constant and one not -/

@[logic] def half : N × N :=
  let y : N := free; (N.succ N.zero, y)

@[logic] def next : N × N :=
  let y : N := free; (N.succ y, y)

/--
info: half.source: the answers of `Cleap.Bridge.G14Pairs.half` are exactly the observations of its source term, registered as `source`:
  let y := free; (1, y)
-/
#guard_msgs in
#logic_pair_source half

#guard_msgs (drop info) in
#logic_pair_source next

/--
info: #logic_graph Cleap.Bridge.G14Pairs.half: no public input; private bindings: free y
observation: the result, of type N × N
half.graph: the graph, the results the query admits
half.graph_iff: the result v is in the graph exactly when ∃ y, v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph half

/--
info: #logic_graph Cleap.Bridge.G14Pairs.next: no public input; private bindings: free y
observation: the result, of type N × N
next.graph: the graph, the results the query admits
next.graph_iff: the result v is in the graph exactly when ∃ y, v = Source.Val.pair (Source.Val.ofNat (y + 1)) (Source.Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph next

/--
info: #logic_derive_claims Cleap.Bridge.G14Pairs.half (from its source theorem half.sourceA):
  certified: half.certified
  sound: half.sound
  covered: half.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: half.correct
-/
#guard_msgs in
#logic_derive_claims half

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.half: Cleap.Bridge.G14Pairs.half.right: the result is in the graph, with y = 7 (from the second field)
-/
#guard_msgs in
#logic_graph_decide half [] (.pair (.ofNat 1) (.ofNat 7)) as right

/--
info: #logic_graph_decide Cleap.Bridge.G14Pairs.half: Cleap.Bridge.G14Pairs.half.wrong: the result is not in the graph: the first field is 0, and the query gives 1 there at y = 7 (from the second field)
-/
#guard_msgs in
#logic_graph_decide half [] (.pair (.ofNat 0) (.ofNat 7)) as wrong

/-! ## T6: the pairs that stay refused, each by its own cause; and the guard over no variable, served since step G15.2 -/

@[logic] def ground : N × N :=
  Logic.atom (α := N) .le (.nil (Int.negSucc 0)) &> (N.zero, N.succ N.zero)

@[logic] def before : N × N :=
  let y : N := N.zero <|> N.succ N.zero; atom!(y ≤ 3) &> (y, y)

@[logic] def demand : N × N :=
  let _y : N := failed; (_y, _y)

@[logic] def gone : N × N :=
  let _y : N := failed; atom!(_y ≤ 3) &> (_y, _y)

/--
info: ground.sourceA: the answers of `Cleap.Bridge.G14Pairs.ground` are exactly the observations of its source term (joint reading), registered as `source`:
  atom!(0 ≤ 1) &> (0, 1)
-/
#guard_msgs in
#logic_pair_source ground

/--
error: #logic_pair_source: a pair below a choice (the choice comes before the pair)
-/
#guard_msgs in
#logic_pair_source before

/--
error: #logic_pair_source: demand on something that fails: a field reads the shared binding 1, which is `failed`, so no pair is a result (a `failed` binding is read only when nothing demands it)
-/
#guard_msgs in
#logic_pair_source demand

/--
error: #logic_pair_source: no pair is left: the program fails before it builds a pair (`Prod.L.fail` at the root)
-/
#guard_msgs in
#logic_pair_source gone

/--
info: #logic_graph Cleap.Bridge.G14Pairs.ground: no public input; private bindings: none
observation: the result, of type N × N
ground.graph: the graph, the results the query admits
ground.graph_iff: the result v is in the graph exactly when 0 ≤ 1 ∧ v = Source.Val.pair (Source.Val.ofNat 0) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph ground

/--
error: #logic_graph: the pair's joint readers (as for `#logic_pair_source`) refuse: a pair below a choice (the choice comes before the pair)
-/
#guard_msgs in
#logic_graph before

/--
error: #logic_graph: the pair's joint readers (as for `#logic_pair_source`) refuse: demand on something that fails: a field reads the shared binding 1, which is `failed`, so no pair is a result (a `failed` binding is read only when nothing demands it)
-/
#guard_msgs in
#logic_graph demand

/--
error: #logic_graph: the pair's joint readers (as for `#logic_pair_source`) refuse: no pair is left: the program fails before it builds a pair (`Prod.L.fail` at the root)
-/
#guard_msgs in
#logic_graph gone

/-- A failing field beside a deterministic binding: the joint readers' refusal has the same words. -/
@[logic] def demandOne : N × N :=
  let y : N := N.succ N.zero; let _z : N := failed; (y, _z)

/--
error: #logic_pair_source: demand on something that fails: a field reads the shared binding 2, which is `failed`, so no pair is a result (a `failed` binding is read only when nothing demands it)
-/
#guard_msgs in
#logic_pair_source demandOne

-- The mutant claims that a field that fails is an arbitrary number: the proof is refused.
/--
error: #logic_pair_source: the obligations do not check: Application type mismatch: The argument
  i✝
has type
  KicsLean.Instance σ✝ (Prod.L.mk L.zero.succ L.fail) w✝
but is expected to have type
  KicsLean.Instance σ✝ (Prod.L.mk L.zero.succ (L.hole (KicsLean.ID.prog [99]))) w✝
in the application
  (fun x σ w hσ i =>
      PairEnvKit.FS.pair (ChoiceBind.FS.reads (ChoiceBind.Reads.succ ChoiceBind.Reads.zero fun x_1 => ?m.90))
        (PairEnvKit.FS.var fun x_1 => ?m.108) σ w hσ i)
    0 σ✝ w✝ hσ✝ i✝
-/
#guard_msgs in
set_option logic.pairSource.mutantFailedAsUnknown true in
#logic_pair_source demandOne

/-- What the mutant would claim is false: no number stands in the field that fails. -/
theorem demandOne_no_pair (n k : Nat) :
    ¬ Source.Derives .nil (source% demandOne) (.pair (.ofNat n) (.ofNat k)) := fun h => by
  have h := (DetBind.derives_let_det (DetBind.DetT.succ DetBind.DetT.nzero)).mp h
  have h := (DetBind.derives_let_det DetBind.DetT.failed).mp h
  rcases Source.Derives.pair_iff.mp h with h | ⟨_, w, e, _, d⟩
  · cases h
  · cases e
    have l := Source.Le.bot_iff.mp (Source.Derives.var_iff.mp d)
    cases k <;> cases l

/-! ## An atom over a numeral and an unknown, served since step G15.2 -/

@[logic] def mixed : N × N :=
  let y : N := N.succ N.zero; let z : N := free; atom!(z ≤ y) &> (y, z)

/--
info: mixed.sourceA: the answers of `Cleap.Bridge.G14Pairs.mixed` are exactly the observations of its source term (joint reading), registered as `source`:
  let y := 1; let z := free; atom!(z ≤ y) &> (y, z)
-/
#guard_msgs in
#logic_pair_source mixed

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G14Numeral.FS.det' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G14Numeral.FS.det
/--
info: 'Cleap.Bridge.G14Numeral.FC.det' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G14Numeral.FC.det
/--
info: 'Cleap.Bridge.G14Pairs.diff.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms diff.correct
/--
info: 'Cleap.Bridge.G14Pairs.shared.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms shared.correct
/--
info: 'Cleap.Bridge.G14Pairs.holds.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms holds.correct
/--
info: 'Cleap.Bridge.G14Pairs.cant.noResult' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms cant.noResult

end Cleap.Bridge.G14Pairs
