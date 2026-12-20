import Cleap.Tests.Constrained
import KicsLean.ExactStore
open Cleap.Std (N)

/-!
# Tests of the exact store (step C1b, C1b.2)

doc/TASK-C1b.md X1–X4, T2–T5, T7, T9.

* **X4**: for `positive` (`x =:= succ y &> x`) with `x = 0`, the exact store
  `{x ≥ 0, x = c + 1, y ≥ 0, c ≥ 0, c = y}` (column 2 is the private hole `c = arg 0 x`) and the
  atom have a checked closing certificate.
* **T3**: with a solver that combines atoms, the exact bridge drops the answer: exhaustive and empty.
* **T2**: the alias `x =:= y` with `x = 0, y = 1`: closed on the exact store.
* **T4**: `positive` with `x = 2`: witnessed with `x = 2, y = 1`, exhaustive (the relaxed store's
  `[2, 0]` stays a store model, `positive_x2_relaxed`); with `x = 20`, at search fuel 1, still
  witnessed (the value check does not cut a large model here).
* **T5**: `positive` with `x ≥ 1`: witnessed for one model; the result keeps its atoms.
* **T7**: a context that gives `x` a pair type code: the exact store is not built and the relaxed path
  labels the answer.
* **T9**: an atom over column 5 with two listed variables is refused.
-/

namespace Cleap.Tests.ExactStore

open Cleap.Tests
open Cleap.Tests.Constrained
open KicsLean (TypingCtx Site TypeCode)
open KicsLean.Linear

/-- Every root has the type code of numbers. -/
def natCtx : TypingCtx := fun _ => some (.data .nat)

/-- `x` (path `[0]`) is a pair. -/
def pairCtx : TypingCtx := fun p => if p = [0] then some (.data (.prod .nat .nat)) else some (.data .nat)

/-- All sign vectors of length `n`. -/
def signs : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => (signs n).flatMap fun v => [0 :: v, 1 :: v, -1 :: v]

/-- An untrusted solver: a small model, else a closure with multipliers in `{-1, 0, 1}`. -/
def combSolver (Γ : List Atom) : Verdict :=
  match (box 3 (width Γ)).find? (checkModel Γ ·) with
  | some m => .model m
  | none => match ((signs Γ.length).map fun v => (List.range Γ.length).zip v).find? (checkClose Γ ·) with
    | some c => .close c
    | none => .unknown

/-- A solver that always proposes `m` (checked by the driver). -/
def fixedSolver (m : List Int) : List Atom → Verdict := fun _ => .model m

/-- The exact bridge on `positive` at search fuel `k`. -/
def runP (S : TypingCtx) (s : List Atom → Verdict) (Γ : List Atom) (k : Nat) : CResult N.L :=
  bridgeX S s 1 [xId, yId] Γ (OpenAnswer.positive.R.run k KicsLean.Supply.root)
    (OpenAnswer.positive.R.search k)

def posMap : KicsLean.DecisionMap := [(.arg 0 xId, .alias yId), (xId, .ctor 1 1)]

theorem posMap_eq : (OpenAnswer.positive.R.search 1).answers.map (·.map) = [posMap] := by
  decide +kernel

/-- The exact store of `positive`'s map: columns `x, y, c`; five atoms. -/
theorem posStore :
    (exactStore natCtx posMap [xId, yId]).map (·.cols) = some [xId, yId, .arg 0 xId] ∧
    (exactStore natCtx posMap [xId, yId]).map (·.atoms) = some
      [.le ⟨[-1], 0⟩, .eq ⟨[1, 0, -1], -1⟩, .le ⟨[0, -1], 0⟩, .le ⟨[0, 0, -1], 0⟩,
        .eq ⟨[0, -1, 1], 0⟩] := by
  decide +kernel

/-- **X4.** The exact store and `x = 0` have a checked closing certificate:
`−(x − c − 1) − (c − y) + x + (−y) = 1 > 0`. -/
theorem x4_certificate :
    checkClose ([.le ⟨[-1], 0⟩, .eq ⟨[1, 0, -1], -1⟩, .le ⟨[0, -1], 0⟩, .le ⟨[0, 0, -1], 0⟩,
      .eq ⟨[0, -1, 1], 0⟩] ++ [xZero]) [(1, -1), (4, -1), (5, 1), (2, 1)] = true := by
  decide

/-- The relaxed store of the same answer has no closing certificate: it has the model `[0, 0]`. -/
theorem x4_relaxed_open : checkModel (storeOf [xId, yId] [xZero] posMap) [0, 0] = true := by
  decide +kernel

/-- **T3.** On the exact store a combining solver closes `positive` with `x = 0`: the answer is
dropped and the result is exhaustive and empty. -/
theorem t3_closed :
    (runP natCtx combSolver [xZero] 1).answers.length = 0 ∧
    (runP natCtx combSolver [xZero] 1).flags.exhaustive = true := by
  decide +kernel

/-- **T2.** The alias with `x = 0, y = 1` is closed on the exact store. -/
theorem t2_closed :
    (bridgeX natCtx combSolver 1 [xId, yId] x0y1 (same.R.run 1 KicsLean.Supply.root)
      (same.R.search 1)).answers.length = 0 ∧
    (bridgeX natCtx combSolver 1 [xId, yId] x0y1 (same.R.run 1 KicsLean.Supply.root)
      (same.R.search 1)).flags.exhaustive = true := by
  decide +kernel

/-- **T4.** `positive` with `x = 2`: witnessed with `x = 2, y = 1` (column 2 is the hole
`c = 1`), and exhaustive. -/
theorem t4_exact :
    shown (runP natCtx boxSolver [xTwo] 1) = [(none, .witnessed [2, 1, 1])] ∧
    (runP natCtx boxSolver [xTwo] 1).flags.exhaustive = true := by
  decide +kernel

/-- The witnessed answer has a constrained instance (`witnessedX_sound`). -/
theorem t4_covers : ∃ v : N, CoversC [xId, yId] [xTwo] (runP natCtx boxSolver [xTwo] 1).plain v := by
  cases h : (runP natCtx boxSolver [xTwo] 1).answers with
  | nil => have := t4_exact.1; rw [shown, h] at this; cases this
  | cons c cs =>
    have hc : c ∈ (runP natCtx boxSolver [xTwo] 1).answers := by rw [h]; exact List.mem_cons_self
    cases hl : c.label with
    | witnessed m D' =>
      obtain ⟨v, a, ha, hrest⟩ := KicsLean.Linear.Refining.witnessedX_sound OpenAnswer.positive.R
        OpenAnswer.positive_good 1 KicsLean.defaultBudget natCtx boxSolver 1 [xId, yId] [xTwo]
        (by decide) hc hl
      rw [List.mem_singleton] at ha
      subst ha
      exact ⟨v, c.answer, List.mem_map.mpr ⟨c, hc, rfl⟩, hrest⟩
    | storeModel m =>
      have := t4_exact.1; rw [shown, h] at this
      simp only [List.map_cons, hl, labelTag, List.cons.injEq, Prod.mk.injEq] at this
      exact absurd this.1.2 (by intro h; cases h)
    | unresolved =>
      have := t4_exact.1; rw [shown, h] at this
      simp only [List.map_cons, hl, labelTag, List.cons.injEq, Prod.mk.injEq] at this
      exact absurd this.1.2 (by intro h; cases h)

/-- **T4, a large model.** With `x = 20` and the model `[20, 19, 19]` the answer is witnessed
at search fuel 1: the value check on the program term does not cut here, since the answer's value
is the hole `x` itself. 20 is twenty times the search fuel. The pins of a numeral `n` are a chain
of `n` bindings whose IDs grow with depth, so the kernel's cost grows much faster than `n`: `x = 50`
(until 19 December) made this file take 7.6 GB and 47 s to check locally, close to the 8 GB of a
CI runner; with `x = 20` the file takes 1.7 GB (1.3 GB of it imports) and 4 s. -/
theorem t4_large :
    shown (runP natCtx (fixedSolver [20, 19, 19]) [.eq ⟨[1], -20⟩] 1) =
      [(none, .witnessed [20, 19, 19])] := by
  decide +kernel

/-- **T5.** `positive` with `x ≥ 1`: witnessed for one model; the result keeps its atoms and the
search's own map. -/
theorem t5_exact :
    shown (runP natCtx boxSolver [xGe1] 1) = [(none, .witnessed [1, 0, 0])] ∧
    (runP natCtx boxSolver [xGe1] 1).atoms = [xGe1] ∧
    (runP natCtx boxSolver [xGe1] 1).plain.map (·.map) = [posMap] := by
  decide +kernel

/-- **T7.** With `x` of pair type code the exact store is not built; the relaxed path labels the answer
at most a store model (W7), even where the relaxed model would lift (`positive_ge1` is witnessed on
the relaxed bridge), and the result is then undecided. -/
theorem t7_pair :
    (exactStore pairCtx posMap [xId, yId]).isNone = true ∧
    shown (runP pairCtx boxSolver [xZero] 1) = [(none, .storeModel [0, 0])] ∧
    shown (runP pairCtx boxSolver [xGe1] 1) = [(none, .storeModel [1, 0])] ∧
    (runP pairCtx boxSolver [xGe1] 1).flags.undecided = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Columns are given to distinct IDs: two listed successors whose children alias one hole. -/
@[logic] def twoSucc : N :=
  let x : N := free; let y : N := free; let z : N := free
  (x =:= N.succ z) &> (y =:= N.succ z) &> x

/-- Five distinct IDs (`x, y, z`, the two holes), five columns; concatenating the raw chains
would have given ten. -/
theorem twoSucc_width :
    ((twoSucc.R.search 1).answers.map fun a =>
      ((exactStore natCtx a.map [xId, yId, .prog [2]]).map (·.cols.length))) = [some 5] := by
  decide +kernel

/-- **T9.** An atom over column 5 with two listed variables is refused. -/
theorem t9_refused :
    (constrained natCtx boxSolver 1 [xId, yId] [.le ⟨[0, 0, 0, 0, 0, 1], 0⟩]
      (OpenAnswer.positive.R.run 1 KicsLean.Supply.root) (OpenAnswer.positive.R.search 1)).toOption.isNone
      = true := by
  decide +kernel

theorem t9_refusal :
    (match constrained natCtx boxSolver 1 [xId, yId] [xZero, .le ⟨[0, 0, 0, 0, 0, 1], 0⟩]
      (OpenAnswer.positive.R.run 1 KicsLean.Supply.root) (OpenAnswer.positive.R.search 1) with
     | .error r => some r
     | .ok _ => none) = some (.atomOutOfRange 1) := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.ExactStore.t4_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t4_covers

end Cleap.Tests.ExactStore
