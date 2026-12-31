import Cleap.Bridge.REP199Inner
import Cleap.Tests.REP189Client

/-!
# Cleap.Tests.REP199Inner: a balanced tree of one piece, with the run that waits inside (step REP199)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP199"; results in doc/reports/REPORT-REP199.md. The tables come from
scripts/rep199/find.py. Only the kernel's check of them counts here.

* **`inner`**: an environment where one run of `x₂` waits, and a tree that is `Held` and balanced for all weights. So
  `Edged` can't be left out of step REP189's `held_unbalanced`.
* `no_weights`: no weights for the two sides of a choice refute that tree by the count of step REP177.
* `edges`: in every such environment the first and the last run of the part don't wait. `moved`: the same tables fail
  with the run at four other places. `other_piece`: they fail for the piece with all ends stopping.
* `ten_never`: step REP177's balanced tree with ten runs is no such example, as it isn't `Held`.
* `just_one`: the statement is about one run that waits. The case of several is separate and open.
-/

namespace Cleap.Tests.REP199Inner

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Nine
open Cleap.Tests.REP177Seven (ten)

/-! ## The tables -/

/-- The choices of the tree that the run leaves, which has 417 ends: a row for each number of sides 0. -/
def restC : Pol₂ := [[1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 2, 1, 0, 1, 2, 2, 0, 1, 1],
  [1, 1, 2, 2, 1, 2, 3, 2, 2, 2, 1],
  [1, 2, 0, 1, 1, 1, 3, 0, 0, 1, 2, 1],
  [1, 3, 3, 3, 4, 5, 7, 3, 2, 1, 1, 1],
  [1, 3, 0, 3, 7, 2, 3, 1, 0, 1, 0, 1, 1],
  [1, 3, 3, 6, 13, 10, 8, 6, 1, 1, 1],
  [1, 4, 4, 8, 13, 9, 2, 0, 0, 1, 1],
  [1, 3, 7, 15, 19, 19, 12, 6, 3],
  [0, 3, 3, 9, 9, 1, 0, 1],
  [0, 2, 5, 14, 23, 17, 5],
  [0, 1, 4, 5, 2],
  [0, 0, 3, 5, 6, 4],
  [0, 0, 0, 2, 2]]

/-- The choices of the part of `x₂`, which has 1,849 runs. -/
def partC : Pol₂ := [[1, 1, 1, 1, 1, 1, 1],
  [1, 2, 3, 4, 4, 3, 4, 4, 4, 2],
  [1, 3, 3, 2, 2, 5, 8, 6, 4, 5, 5, 3, 1],
  [1, 4, 4, 6, 8, 7, 6, 7, 11, 11, 7, 4, 4, 2],
  [1, 4, 2, 3, 10, 10, 9, 3, 1, 7, 11, 10, 6, 4, 2],
  [1, 4, 6, 9, 14, 13, 18, 20, 10, 6, 2, 1, 3, 3, 4, 2],
  [1, 5, 7, 9, 16, 16, 6, 5, 15, 21, 14, 5, 3, 3, 1, 1, 1],
  [1, 4, 11, 20, 31, 35, 33, 34, 14, 1, 4, 5, 4, 2, 2, 1],
  [0, 4, 8, 16, 23, 26, 26, 40, 50, 35, 17, 5, 1, 2, 1],
  [0, 3, 8, 24, 43, 45, 41, 29, 18, 20, 13, 6, 4, 1],
  [0, 1, 7, 11, 17, 29, 45, 62, 51, 18, 6, 4],
  [0, 0, 5, 11, 28, 36, 31, 24, 20, 17, 6],
  [0, 0, 1, 6, 12, 16, 27, 36, 23, 5],
  [0, 0, 0, 3, 6, 12, 16, 9, 6, 4],
  [0, 0, 0, 0, 2, 5, 5, 8, 6],
  [0, 0, 0, 0, 0, 0, 2, 2]]

/-- The piece, with nine ends. Seven of them stop, and two ask for `x₁`. -/
def own : Tr Bool :=
  .node none (.leaf true) (.node none
    (.node none
      (.node none (.leaf true) (.node none (.node none (.leaf true) (.node none (.leaf true) (.leaf true))) (.leaf true)))
      (.node none (.leaf true) (.leaf false)))
    (.leaf false))

/-- The run that waits is behind two sides 0 and two sides 1 of the part. -/
def waitsAt : Nat × Nat := (2, 2)
/-- The part is behind four sides 0 and two sides 1 of `x₂`. -/
def partAt : Nat × Nat := (4, 2)

/-- The first polynomial without the second one. -/
def without : Pol₂ → Pol₂ → Pol₂
  | [], _ => []
  | P, [] => P
  | r :: P, r' :: Q => ((List.range r.length).map fun i => r.getD i 0 - r'.getD i 0) :: without P Q

/-- The choices of `x₂` with the part as one end. The first of the two equations determines them. -/
def runsC : Pol₂ :=
  let s := poly (fun _ => 1) own; let κ := term waitsAt.1 waitsAt.2; let π := term partAt.1 partAt.2
  let t := add₂ (spare [1] partC) (mul₂ κ (spare [1] restC))
  back [1] (without (add₂ (mul₂ s t) (add₂ π (mul₂ π κ))) (add₂ (mul₂ π t) (mul₂ s κ)))

/-! ## The example -/

theorem suits : Suits own restC partC runsC waitsAt partAt where
  choices := by decide +kernel
  large := by decide +kernel
  room := by decide +kernel
  whole := by decide +kernel
  count := by decide +kernel

/-- **A balanced tree of one piece behind a part of `x₂`, with one run that waits.** It leaves a tree with 417 ends, and
`x₂` has 19,969 runs. All premises of step REP189's `held_unbalanced` hold but `Edged`, and its result doesn't. -/
theorem inner : ∃ (W : World Stage) (q : Tr (Bool × Bool)) (D : Tr (Tr (Bool × Bool))),
    InnerRun W .start false q D ∧ ¬ Edged W .start D ∧ q.size = 417 ∧ (W.ask true .start).size = 19969 := by
  obtain ⟨W, q, D, h, a, b⟩ := inner_of_tables suits
  have a' : ev₂ (spare [1] restC) 1 1 = 417 := by decide +kernel
  have b' : ev₂ (spare [1] runsC) 1 1 + ev₂ (spare [1] partC) 1 1 = 19970 := by decide +kernel
  exact ⟨W, q, D, h, h.inside, a.trans a', Nat.add_right_cancel (b.trans b')⟩

/-- **So weights can't refute it**: the strict inequality that `lone_crowd` needs is false for all of them. -/
theorem no_weights : ∃ (W : World Stage) (D : Tr (Tr (Bool × Bool))), Late W .start ∧ (∀ p, Fair W .start (heavy p)) ∧
    D ∈ onward W .start false ∧ Held W .start D ∧ ∀ q, Waits q → ∀ p,
      ¬ wsum (heavy p) (hits W q) (W.ask true .start) * (wsize (heavy p) D - 1) <
        wmarks (heavy p) q D * (wsize (heavy p) (W.ask true .start) - wsize (heavy p) D) :=
  have ⟨W, _, D, h, _⟩ := inner
  ⟨W, D, h.late, h.fair, h.goes, h.held, fun q w p => Nat.not_lt.mpr (Nat.le_of_eq (h.equal q w p).symm)⟩

/-! ## Controls -/

/-- **Both edges**: whatever the environment, a part that fits has two runs or more, and its first and last run don't
wait. -/
theorem edges {S : Type} {W : World S} {s : S} {w : Bool} {q : Tr (Bool × Bool)} {D : Tr (Tr (Bool × Bool))}
    (h : InnerRun W s w q D) : ∀ t ∈ pieces (W.ask true s), ¬ common W t D = [] →
      2 ≤ t.size ∧ ∀ b, ¬ Waits (look W (tip b t).2) := fun t i c => by
  have two := of_decide_eq_true (List.mem_filter.mp h.goes).2
  refine ⟨Nat.lt_of_not_le fun one => ?_, fun b e => edge_unbalanced h.single two i c b e h.balanced⟩
  obtain ⟨y, rfl⟩ := Tr.leaf_of_size one
  exact alone_unbalanced h.waits h.single two i c h.balanced

/-- The run at the first or the last place, or next to its own: no equation holds. -/
theorem moved : ∀ k ∈ [(0, 0), (7, 0), (0, 7), (1, 2), (2, 1), (3, 2)], ¬ Suits own restC partC runsC k partAt := by
  have h : ∀ k ∈ [(0, 0), (7, 0), (0, 7), (1, 2), (2, 1), (3, 2)],
      let s := poly (fun _ => 1) own; let κ := term k.1 k.2; let π := term partAt.1 partAt.2
      let t := add₂ (spare [1] partC) (mul₂ κ (spare [1] restC))
      ¬ Same₂ (add₂ (spare [1] runsC) (add₂ (mul₂ π t) (mul₂ s κ))) (add₂ (mul₂ s t) (add₂ π (mul₂ π κ))) := by
    decide +kernel
  exact fun k m a => h k m a.whole

/-- The piece whose ends all stop. -/
def stops : Tr Bool := own.map fun _ => true

/-- With the same weights of the piece but all its ends stopping, the count isn't equal. -/
theorem other_piece : ¬ Suits stops restC partC runsC waitsAt partAt := by
  have h : let s := poly (fun _ => 1) stops; let a := poly (fun b => cond b 1 0) stops
      let κ := term waitsAt.1 waitsAt.2; let π := term partAt.1 partAt.2
      let c := mul₂ κ a; let e := add₂ (mul₂ π κ) c; let t := spare [1] partC; let q := spare [1] restC
      ¬ Same₂ (add₂ (mul₂ e (add₂ (mul₂ t s) (add₂ (mul₂ κ (mul₂ s q)) c))) (mul₂ c π))
        (add₂ (add₂ (mul₂ c (add₂ (spare [1] runsC) (mul₂ π t))) (mul₂ π κ))
          (mul₂ e (add₂ (mul₂ κ s) (mul₂ c q)))) := by
    decide +kernel
  exact fun a => h a.count

/-- A table with more choices than ways has no tree. -/
theorem too_many : ¬ Fits [1] [[1, 1], [1, 3]] ∧ Fits [1] [[1, 1], [1, 2]] := by decide +kernel

/-- **Step REP177's tree with ten runs**: one run waits and both sides are equal (`ten_all`), but it isn't the tree of
one piece. -/
theorem ten_never : ∀ D ∈ REP189Client.trees ten, D.size = 7 →
    Balanced (REP189Client.runs ten) D ∧ ∀ q, ¬ InnerRun (world₂ ten) empty false q D := fun D m e =>
  ⟨REP189Client.ten_all D m e, fun _ h => (REP189Client.ten_not_held.2.2 D m e).2 h.held⟩

/-- **Just one run waits.** With several of them nothing is said here. -/
theorem just_one {S : Type} {W : World S} {s : S} {w : Bool} {q : Tr (Bool × Bool)} {D : Tr (Tr (Bool × Bool))}
    (h : InnerRun W s w q D) : wsum (heavy (0, 0)) (fun u => if u = q then 1 else 0) (shows W (W.ask true s)) = 1 := by
  have go : ∀ {X : Tr (Tr (Bool × Bool))}, Single q X → marked (heavy (0, 0)) q X = 1 := fun {X} => by
    induction X with
    | leaf u => exact fun e => ite_eq_left e
    | node o l r hl hr =>
      intro e
      show (0 + 1) * marked _ q l + (0 + 1) * marked _ q r = 1
      rcases e with ⟨e, n⟩ | ⟨n, e⟩
      · rw [hl e, n.marked h.waits]
      · rw [hr e, n.marked h.waits]
  exact go h.single

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.of_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms of_table
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.inner_of_tables' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inner_of_tables
/-- info: 'Cleap.Tests.REP199Inner.suits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms suits
/-- info: 'Cleap.Tests.REP199Inner.inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inner
/-- info: 'Cleap.Tests.REP199Inner.no_weights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_weights
/-- info: 'Cleap.Tests.REP199Inner.edges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms edges
/-- info: 'Cleap.Tests.REP199Inner.moved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms moved
/-- info: 'Cleap.Tests.REP199Inner.ten_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ten_never

end Cleap.Tests.REP199Inner
