import Cleap.Bridge.REP132Settle
import Cleap.Tests.REP122Runs

/-!
# Cleap.Tests.REP132Runs: nine tests where five runs show one value (step REP132)

Brief REP132 of the work packages after #1201 (#1258); results in doc/reports/REPORT-REP132.md. All choices of the
environments and all tosses of the pieces are at the place `1`, so a client can't tell them apart.

* **`most_decide`**: nine tests decide every client if the environment is of one of the kinds of `Most`.
* `Rest` is what is still open, and `rest_iff` says so.
* **`five_same`**: the environment `five` of step REP122 is settled, with a client that runs the piece three times.
* `open64`: the environments with five runs that step REP122 leaves open. 62 of them are settled. `pair` is one of the
  other two. `twin_same`: no weights at all refute the case that is left there.
* `thin`: here no whole weights do for one tree, and `Low` does.
* Controls: `five_apart`, `few_weights`, `no_zero`, `swapped_scope`.
-/

namespace Cleap.Tests.REP132Runs

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine
  (Kinds Full₂ More Most Settles₂ Low Barred onward halts word most_env world₂ second₂ sides empty wsize wboth Twin Lone
    Bars covers leafs Tr)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared
open Cleap.Tests.REP122Small (Field waiting)

section Decide

variable {d d' : Tm [] Bits} {e e' : Piece}

/-- **Nine tests decide every client in these environments.** There is no condition on the pieces. -/
theorem most_decide (k : Most d) (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  have ⟨hy, hby⟩ := most_env k (in_one h)
  decide_of h hy hby

theorem most_same (k : Most d) (h : passes d e e' = true) : Same₂ d d e e' :=
  most_decide k fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

end Decide

/-! ## What is left -/

/-- **The lemma that is still open**, for environments of none of these kinds. -/
def Rest : Prop := ∀ (d : Tm [] Bits) (e e' : Piece), ¬ Settled d e e' → ¬ Most d →
  (∀ ds ∈ FieldsEnv.Nine.nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) →
  Same d d e e' [r] ∧ Same d d e e' [b, r]

/-- It is all that is missing for step REP122's lemma, and so for all environments. -/
theorem rest_less : Rest ↔ Cleap.Tests.REP122Runs.Rest :=
  ⟨fun l d e e' n _ h =>
      have : Decidable (Same d d e e' [r] ∧ Same d d e e' [b, r]) :=
        decidable_of_iff (_ ∧ _) (and_congr same_iff same_iff)
      Decidable.byContradiction fun no => no (l d e e' n (fun k => no (most_env k h)) h),
    fun l d e e' n k h => l d e e' n (fun k' => k (.inl k')) h⟩

theorem rest_iff : Rest ↔ ∀ (d d' : Tm [] Bits) (e e' : Piece), (∀ w ∈ nine, Same d d' e e' w) → Same₂ d d' e e' :=
  rest_less.trans Cleap.Tests.REP122Runs.rest_iff

/-! ## The environments with five runs -/

abbrev Eight : Ctx := [.shared .bit, .shared .bit, .shared .bit, .shared .bit, .shared .bit, .shared .bit,
  .shared .bit, .shared .bit]

def draw : Nat → Tm Eight .bit
  | 0 => .var .here
  | 1 => .var (.there .here)
  | 2 => .var (.there (.there .here))
  | 3 => .var (.there (.there (.there .here)))
  | 4 => .var (.there (.there (.there (.there .here))))
  | 5 => .var (.there (.there (.there (.there (.there .here)))))
  | 6 => .var (.there (.there (.there (.there (.there (.there .here))))))
  | _ => .var (.there (.there (.there (.there (.there (.there (.there .here)))))))

def tm : Field → Tm Eight .bit
  | .val b => .lit b
  | .on k l r => .ite (draw k) (tm l) (tm r)

/-- The environment with these two fields, over eight shared draws. -/
def env (f : Field × Field) : Tm [] Bits :=
  .letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss
    (.pair (tm f.1) (tm f.2)))))))))

/-- The form of `x₂`: how its choices lie. -/
inductive Shape where
  | end
  | fork (l r : Shape)

def Shape.size : Shape → Nat
  | .end => 1
  | .fork l r => l.size + r.size

/-- All forms with `n` runs, in the order of `scripts/rep122/cover.py`. -/
def shapes : (fuel n : Nat) → List Shape
  | 0, _ => []
  | _ + 1, 1 => [.end]
  | m + 1, n => (List.range (n - 1)).flatMap fun k => (shapes m (k + 1)).flatMap fun a =>
      (shapes m (n - (k + 1))).map (.fork a)

/-- The field with this form, whose choices are the draws from `k` on, and with these ends. -/
def Shape.fill : Shape → Nat → List Field → Field
  | .end, _, l => l.headD (.val false)
  | .fork a b, k, l => .on k (a.fill (k + 1) (l.take a.size)) (b.fill (k + a.size) (l.drop a.size))

/-- What `x₁` waits for after each run of `x₂`. Its own draws are `4` to `7`. -/
def rests (k : Nat) : List Nat → List Field
  | [] => []
  | n :: ns => waiting k n :: rests (k + n) ns

/-- `x₂` has the form with the number `i` and the value `false`, and `x₁` waits for so many more draws after each run.
-/
def of (i : Nat) (more : List Nat) : Field × Field :=
  let s := (shapes 5 5).getD i .end
  (s.fill 0 (rests 4 more), s.fill 0 (more.map fun _ => .val false))

#guard (shapes 5 5).length = 14

/-- **The environments with five runs that step REP122 leaves open**, as `scripts/rep122/cover.py` finds them. -/
def open64 : List (Nat × List Nat) :=
  [(0, [1, 2, 0, 0, 0]), (0, [2, 1, 0, 0, 0]), (2, [2, 0, 0, 0, 1]), (2, [2, 0, 1, 0, 0]), (3, [1, 0, 0, 0, 2]),
   (3, [2, 0, 0, 0, 1]), (5, [0, 0, 1, 0, 0]), (5, [0, 0, 2, 0, 1]), (5, [0, 1, 2, 0, 0]), (5, [0, 1, 2, 0, 1]),
   (5, [1, 2, 0, 0, 0]), (5, [2, 1, 0, 0, 0]), (6, [0, 0, 0, 1, 0]), (6, [0, 0, 0, 1, 1]), (6, [0, 0, 0, 1, 2]),
   (6, [0, 0, 1, 0, 0]), (6, [0, 0, 1, 0, 1]), (6, [0, 0, 1, 0, 2]), (6, [0, 0, 1, 1, 0]), (6, [0, 0, 1, 1, 1]),
   (6, [0, 0, 1, 1, 2]), (6, [0, 0, 1, 2, 0]), (6, [0, 0, 1, 2, 1]), (6, [0, 0, 2, 1, 0]), (6, [0, 0, 2, 1, 1]),
   (6, [0, 1, 0, 0, 2]), (6, [0, 1, 0, 2, 0]), (6, [0, 1, 0, 2, 1]), (6, [0, 1, 1, 2, 0]), (6, [0, 1, 2, 0, 0]),
   (6, [0, 1, 2, 0, 1]), (6, [0, 1, 2, 1, 0]), (7, [0, 0, 0, 1, 2]), (7, [0, 0, 0, 2, 1]), (7, [0, 0, 1, 0, 0]),
   (7, [0, 0, 2, 0, 1]), (7, [0, 1, 0, 0, 0]), (7, [0, 1, 1, 0, 0]), (7, [0, 1, 2, 0, 0]), (7, [0, 1, 2, 0, 1]),
   (7, [0, 2, 0, 0, 1]), (7, [0, 2, 1, 0, 0]), (7, [0, 2, 1, 0, 1]), (7, [1, 0, 1, 0, 0]), (7, [1, 0, 2, 0, 1]),
   (7, [1, 1, 0, 0, 0]), (7, [1, 1, 1, 0, 0]), (7, [1, 1, 2, 0, 0]), (7, [1, 2, 0, 0, 1]), (7, [1, 2, 1, 0, 0]),
   (7, [2, 0, 0, 0, 1]), (7, [2, 0, 1, 0, 0]), (7, [2, 1, 0, 0, 0]), (7, [2, 1, 1, 0, 0]), (8, [0, 0, 1, 0, 0]),
   (8, [0, 0, 2, 0, 1]), (8, [0, 1, 2, 0, 0]), (8, [0, 1, 2, 0, 1]), (9, [1, 0, 0, 0, 2]), (9, [2, 0, 0, 0, 1]),
   (11, [0, 0, 0, 1, 2]), (11, [0, 1, 0, 0, 2]), (12, [0, 0, 0, 1, 2]), (12, [0, 0, 0, 2, 1])]

/-- Four pairs of weights are enough. The first number is for the first side of each choice. -/
def scales : List (Nat × Nat) := [(1, 1), (1, 3), (2, 3), (3, 1)]

/-- What the new condition leaves. -/
def left64 : List (Nat × List Nat) := open64.filter fun a => !decide (Settles₂ (env (of a.1 a.2)) scales)

/-- **The interpreter finds that 62 of the 64 are settled.** The kernel does so in `scripts/rep132/Kernel.lean`, which
takes some minutes and is no part of the build. The last two are mirror images of each other. -/
def counts : Nat × List (Nat × List Nat) := (open64.length, left64)
#guard counts = (64, [(5, [0, 1, 2, 0, 1]), (8, [0, 1, 2, 0, 1])])
/-- Neither of step REP113's kinds nor `Full₂` has any of them. -/
def older : List (Nat × List Nat) := open64.filter fun a => decide (Kinds (env (of a.1 a.2)) ∨ Full₂ (env (of a.1 a.2)))
#guard older = []

/-! ## The case that step REP122 names -/

open Cleap.Tests.REP122Runs (five five_open)

/-- **`five` is settled**, the first case that step REP122 leaves open. -/
theorem five_settles : Settles₂ (REP122Small.env five) scales := by decide +kernel
theorem five_most : Most (REP122Small.env five) := .inr ⟨scales, five_settles⟩

/-- Two pieces that toss before, between and after their reads. `x₂` always is `false`. -/
abbrev left₃ : Piece := .ite toss (thenDo x₂ (.ite toss x₁ (.lit false))) (thenDo x₁ toss)
@[inherit_doc left₃] abbrev right₃ : Piece :=
  .ite toss (thenDo x₂ (.ite toss (thenDo x₁ x₁) x₂)) (thenDo x₁ (thenDo x₂ toss))

theorem five_same : Same₂ (REP122Small.env five) (REP122Small.env five) left₃ right₃ :=
  most_same five_most (by decide +kernel)

/-- **An importing client** that runs the piece three times, and reads both fields in between. -/
theorem five_thrice : Agree (.letS (REP122Small.env five) (.letN left₃ thrice))
    (.letS (REP122Small.env five) (.letN right₃ thrice)) := five_same.2 thrice

/-! ## A case that needs one side to weigh almost nothing -/

/-- `x₂` waits for a second draw on either side, and for a third and a fourth one behind the second side. -/
def thin : Tm [] Bits := env (of 6 [0, 0, 1, 0, 0])
theorem thin_settles : Settles₂ thin scales := by decide +kernel
theorem thin_same : Same₂ thin thin left₃ right₃ := most_same (.inr ⟨scales, thin_settles⟩) (by decide +kernel)

/-- The trees that can go on from the start and have fewer ends than `x₂` has runs. -/
def few (d : Tm [] Bits) : List (Tr (Tr (Bool × Bool))) :=
  (onward (world₂ d) empty false).filter fun D => decide (D.size < (second₂ d).size)

/-- The trees for which these weights don't refute that only one piece ends at the start. -/
def unmet (d : Tm [] Bits) (L : List (Nat × Nat)) : List (Tr (Tr (Bool × Bool))) := (few d).filter fun D =>
  !L.any fun p => decide (Lone (wsize (sides p.1 p.2) (second₂ d)) (wboth (world₂ d) empty (sides p.1 p.2))
    (wsize (sides p.1 p.2) D))

/-- All weights up to `n`. -/
def upTo (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun x => (List.range n).map fun y => (x + 1, y + 1)

-- **No whole weights up to `12` do for `thin`**: one tree with four ends is left, and `Low` refutes it.
#guard ((few thin).length, (unmet thin (upTo 12)).map Tr.size) = (1, [4])
#guard (unmet thin (upTo 12)).all fun D => decide (∃ b, Low (world₂ thin) empty b D)

/-! ## What is not settled -/

/-- **One of the last two.** `x₂` has two runs behind its first side and three behind its second one. -/
def pair : Tm [] Bits := env (of 5 [0, 1, 2, 0, 1])
theorem pair_open : ¬ Kinds pair ∧ ¬ Full₂ pair ∧ ¬ Settles₂ pair scales := by decide +kernel

/-- The tree goes on for both pieces, and the lemma `same_ends` doesn't refute it. -/
def alike (D : Tr (Tr (Bool × Bool))) : Bool := (leafs D).all fun q => q.size = 1 || q.size = D.size

-- **What is left of `pair`**: both pieces end at the start, and the same tree with three ends goes on for both. Each of
-- its ends leaves three ways to read `x₁`. All else is refuted.
#guard ((few pair).filter alike).map (fun D => (leafs D).map Tr.size) = [[3, 3, 3]]
#guard (few pair).all fun D => alike D || decide (Barred (world₂ pair) empty false
  (scales.map fun p => sides p.1 p.2) D)

/-- **No weights refute that**: if the same tree goes on for both pieces, the equations have a solution. So a failed
search for weights says nothing about the two pieces. -/
theorem twin_same {K B d : Nat} (i : 1 ≤ d) (j : d < K) : ¬ Twin K B d d := fun h => by
  refine FieldsEnv.Nine.twin_not (u := K - 1) (u' := K - 1) (e := K - d) (e' := K - d) h (by omega) (by omega)
    (by omega) (by omega) ?_ ?_ ?_
  all_goals
    obtain ⟨k, rfl⟩ : ∃ k, K = d + k + 1 := ⟨K - d - 1, by omega⟩
    rw [show d + k + 1 - 1 = d + k by omega, show d + k + 1 - d = k + 1 by omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm k d]
    omega

/-! ## Controls -/

/-- **A pair that differs in `five`.** Of the nine tests `y12` and `yy` tell the two apart. -/
theorem five_apart : apartIn (REP122Small.env five) (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by
  decide +kernel

/-- **A client that tells them apart**: it runs the piece twice. -/
theorem five_client : ¬ Agree (.letS (runs (REP122Small.env five) (thenDo toss (.lit false))) (tup r [s]))
    (.letS (runs (REP122Small.env five) (thenDo x₂ (thenDo toss (.lit false)))) (tup r [s])) := fun h => by
  have := same_iff.mpr (same_client.mp h)
  revert this; decide +kernel

/-- Equal weights alone do not settle `five`. -/
theorem few_weights : ¬ Settles₂ (REP122Small.env five) [(1, 1)] := by decide +kernel
/-- A weight of `0` is refused. -/
theorem no_zero (d : Tm [] Bits) (x : Nat) (L : List (Nat × Nat)) :
    ¬ Settles₂ d ((x, 0) :: L) ∧ ¬ Settles₂ d ((0, x) :: L) :=
  ⟨fun h => absurd (h.1 _ List.mem_cons_self).2 (Nat.not_succ_le_zero 0),
    fun h => absurd (h.1 _ List.mem_cons_self).1 (Nat.not_succ_le_zero 0)⟩
/-- An environment where `x₂` can show both values is out of scope. -/
theorem swapped_scope (L : List (Nat × Nat)) : ¬ Settles₂ REP113Two.swapped L := fun ⟨_, w, h⟩ =>
  (by decide +kernel : ∀ w, ¬ FieldsEnv.Nine.One (world₂ REP113Two.swapped) empty w) w h.one

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.same_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.same_ends
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.enough_settles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.enough_settles
/-- info: 'Cleap.Tests.REP132Runs.most_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms most_decide
/-- info: 'Cleap.Tests.REP132Runs.rest_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rest_iff
/-- info: 'Cleap.Tests.REP132Runs.five_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_same
/-- info: 'Cleap.Tests.REP132Runs.thin_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms thin_same

end Cleap.Tests.REP132Runs
