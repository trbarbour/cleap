import Cleap.Tests.REP132Runs

/-!
# Cleap.Tests.REP143Six: nine tests where six runs show one value (step REP143)

doc/TASK-LEAN-AFTER-1258.md (#1314), "REP143"; results in doc/reports/REPORT-REP143.md. The theorem is step REP132's
`most_enough`. Its condition `Settles₂` has no bound on the number of runs. Only the environments and the weights are
new. All choices of the environments and all tosses of the pieces are at the place `1`.

* `env`, `of`: the environments with six runs, over nine shared draws. `certificate_most`: a list of weights is a proof.
* **`first_same`, `heavy_same`, `last_same`**: three environments that are settled, and pieces that look alike.
* `few_weights`: the four pairs of weights of step REP132 don't settle `heavy`.
* `still_open`: three of the environments that are left. `no_weights`: why more weights don't help in one of them.
* Controls: `first_apart`, `heavy_apart`, `wrong_certificate`.
-/

namespace Cleap.Tests.REP143Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Kinds Full₂ Weighed₂ Most Settles₂ Twin sides wsize Tr)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared
open Cleap.Tests.REP122Small (Field)
open Cleap.Tests.REP132Runs (Shape shapes rests most_same left₃ right₃ few scales)

/-! ## The environments with six runs -/

abbrev Nine : Ctx := .shared .bit :: REP132Runs.Eight

def draw : Nat → Tm Nine .bit
  | 0 => .var .here
  | 1 => .var (.there .here)
  | 2 => .var (.there (.there .here))
  | 3 => .var (.there (.there (.there .here)))
  | 4 => .var (.there (.there (.there (.there .here))))
  | 5 => .var (.there (.there (.there (.there (.there .here)))))
  | 6 => .var (.there (.there (.there (.there (.there (.there .here))))))
  | 7 => .var (.there (.there (.there (.there (.there (.there (.there .here)))))))
  | _ => .var (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))

def tm : Field → Tm Nine .bit
  | .val b => .lit b
  | .on k l r => .ite (draw k) (tm l) (tm r)

/-- The environment with these two fields, over nine shared draws. -/
def env (f : Field × Field) : Tm [] Bits :=
  .letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss
    (.pair (tm f.1) (tm f.2))))))))))

/-- `x₂` has the form with the number `i`, six runs and the value `false`. `x₁` waits for so many more draws after each
run, and its own draws are `5` to `8`. The numbers are those of `scripts/rep143/runs.py`. -/
def of (i : Nat) (more : List Nat) : Tm [] Bits :=
  let s := (shapes 6 6).getD i .end
  env (s.fill 0 (rests 5 more), s.fill 0 (more.map fun _ => .val false))

#guard (shapes 6 6).length = 42

/-! The three kinds of proofs that nine tests are enough. `scripts/rep143/Kernel.lean` makes one for each settled
environment, from a file of weights that isn't trusted. -/

theorem certificate_free {d : Tm [] Bits} (h : Kinds d ∨ Full₂ d) : Most d := .inl (h.imp_right .inl)
theorem certificate_older {d : Tm [] Bits} (x y i : Nat) (h : Weighed₂ d x y i) : Most d :=
  .inl (.inr (.inr ⟨x, y, i, h⟩))
theorem certificate_most {d : Tm [] Bits} (L : List (Nat × Nat)) (h : Settles₂ d L) : Most d := .inr ⟨L, h⟩

/-! ## Settled environments -/

/-- One further choice, behind the fourth run of the first form. -/
def first : Tm [] Bits := of 0 [0, 0, 0, 1, 0, 0]
theorem first_settles : Settles₂ first [(1, 1)] := by decide +kernel
theorem first_same : Same₂ first first left₃ right₃ := most_same (certificate_most _ first_settles) (by decide +kernel)

/-- `x₁` waits once, behind the third run. The four pairs of weights of step REP132 aren't enough, and neither are the
conditions without weights. One other pair is. -/
def heavy : Tm [] Bits := of 14 [0, 0, 1, 0, 0, 0]
theorem heavy_settles : Settles₂ heavy [(6, 2)] := by decide +kernel
theorem heavy_same : Same₂ heavy heavy left₃ right₃ := most_same (certificate_most _ heavy_settles) (by decide +kernel)
theorem few_weights : ¬ Kinds heavy ∧ ¬ Full₂ heavy ∧ ¬ Settles₂ heavy scales := by decide +kernel

/-- An importing client that runs the piece three times. -/
theorem heavy_thrice : Agree (.letS heavy (.letN left₃ thrice)) (.letS heavy (.letN right₃ thrice)) :=
  heavy_same.2 thrice

/-! ## What is left -/

/-- `x₁` waits once, behind the fourth run. Weights that aren't whole would do. -/
def parts : Tm [] Bits := of 6 [0, 0, 0, 1, 0, 0]
/-- `x₁` waits once, behind the second run. -/
def trees : Tm [] Bits := of 16 [0, 1, 0, 0, 0, 0]
/-- The case that step REP132 leaves open, with a sixth run. -/
def last : Tm [] Bits := of 14 [0, 1, 2, 0, 0, 0]

/-- The weights up to 6, a sample of the 900 pairs of `scripts/rep143/runs.py`. -/
def sample : List (Nat × Nat) := [(1, 1), (1, 3), (2, 3), (3, 1), (6, 2), (2, 6), (5, 1), (1, 5)]

/-- None of the conditions settles them with these weights. -/
theorem still_open : ∀ d ∈ [parts, trees, last], ¬ Kinds d ∧ ¬ Full₂ d ∧ ¬ Settles₂ d sample := by decide +kernel

-- The trees with fewer ends than `x₂` has runs, by their number of ends.
#guard ([parts, trees, last].map fun d => (few d).map Tr.size) =
  [[5], [4, 5, 5, 5], [3, 4, 5, 4, 5, 5, 4, 5, 5, 5]]

/-- Two different trees with five ends that go on in `trees`. They have the same ways, in other places. -/
def one : Tr Unit := .node (some 1) (.node (some 1) (.leaf ()) (.leaf ()))
  (.node (some 1) (.node (some 1) (.leaf ()) (.leaf ())) (.leaf ()))
@[inherit_doc one] def other : Tr Unit := .node (some 1)
  (.node (some 1) (.leaf ()) (.node (some 1) (.leaf ()) (.leaf ()))) (.node (some 1) (.leaf ()) (.leaf ()))

#guard ((few trees).map fun D => D.map fun _ => ()).filter (fun D => D = one ∨ D = other) = [one, other]

theorem same_weight (x y : Nat) : wsize (sides x y) one = wsize (sides x y) other := by
  show x * (x * 1 + y * 1) + y * (x * (x * 1 + y * 1) + y * 1) = x * (x * 1 + y * (x * 1 + y * 1)) + y * (x * 1 + y * 1)
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm y x]
  rw [Nat.mul_comm y x]; ac_rfl

/-- **No weights tell these two trees apart.** Where they are lighter than the runs of `x₂`, the equations for "one tree
goes on for each piece" have a solution, as for one tree (step REP132's `twin_same`). The lemma `same_ends` is only
about one tree. So a new argument is needed here, and more weights don't help. -/
theorem no_weights (x y B K : Nat) (i : 1 ≤ wsize (sides x y) one) (j : wsize (sides x y) one < K) :
    ¬ Twin K B (wsize (sides x y) one) (wsize (sides x y) other) := by
  rw [← same_weight]; exact REP132Runs.twin_same i j

/-! ## Controls -/

/-- **A pair that differs.** Of the nine tests `y12` and `yy` tell the two apart. -/
theorem first_apart : apartIn first (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by decide +kernel
theorem heavy_apart : apartIn heavy (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by decide +kernel

/-- **Weights that don't fit aren't accepted**: a certificate for one environment isn't one for another. -/
theorem wrong_certificate : ¬ Settles₂ parts [(6, 2)] ∧ ¬ Settles₂ heavy [(1, 1)] := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP143Six.heavy_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms heavy_same
/-- info: 'Cleap.Tests.REP143Six.still_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms still_open
/-- info: 'Cleap.Tests.REP143Six.no_weights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_weights

end Cleap.Tests.REP143Six
