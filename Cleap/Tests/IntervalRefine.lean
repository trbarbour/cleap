import KicsLean.ExtremalCloser
import Cleap.Tests.IntervalCloser

/-!
# Tests of the local refinement and the extremal closer (step K4, doc/TASK-K4.md S1–S3)

* **S1** (`s1_*`): the brute-force comparison of the brief, at a size CI can afford. Every store of
  at most two atoms from a pool of 21 unit and non-unit atoms on two columns (463 stores), radii
  0 to 2, depths and budgets 0 to 4 taken independently: `solveW` with and without the interval
  closer return equal credit and leaf lists related position by position (`refinesB`, the Boolean
  form of `Refines`); the extremal closer's runs equal the pairwise closer's. A2 and
  `solveW_extremal_eq_interval` prove this for every input; the table guards the definitions
  against a change that the proofs would not see (none can, short of editing them), and pins how
  many runs differ.
* **S2** (`s2_*`): D1 to D4 of step K3 with the extremal closer: unchanged.
* **S3** (`s3_*`): a store of 40 unit bounds on one column, none crossing. The extremal closer
  reads each atom once (40 visits); the pairwise closer evaluates `pairOf` on 1,600 pairs, each with
  two list lookups that walk `i + 1` and `j + 1` cells: 65,600 cells (`n²(n + 1)`).
* **S6** (`s6_*`): the thirteen rows of REPORT-C3b (`Cleap/Tests/Prune.lean`) at radii 2 and 4.
  Every witnessed label the reference solver gives without a closer, it gives with the interval
  closer, at the same position: no witnessed label is lost by the move of the default. (Pruning
  earlier in a search may change node use and stopping, L4; on these rows it does not lose a
  witness.)
-/

namespace Cleap.Tests.IntervalRefine

open KicsLean
open KicsLean.Linear
open Cleap.Tests.IntervalCloser (x5 contra contra2 three twoNonUnit kind)
open Cleap.Tests.Branch
open Cleap.Tests.Prune (wide b4rev)
open Cleap.Tests.ExactStore (natCtx)
open Cleap.Tests.Constrained (xId)

/-! ## S1: the brute-force comparison -/

/-- `LeafRef` as a Boolean. -/
def leafRefB : Leaf → Leaf → Bool
  | .unresolved _, .closed => true
  | l, l' => l == l'

/-- `Refines` as a Boolean. -/
def refinesB : List Leaf → List Leaf → Bool
  | [], [] => true
  | l :: ls, l' :: ls' => leafRefB l l' && refinesB ls ls'
  | _, _ => false

theorem refinesB_sound : ∀ {ls ls' : List Leaf}, refinesB ls ls' = true → Refines ls ls'
  | [], [], _ => .nil
  | l :: ls, l' :: ls', h => by
    simp only [refinesB, Bool.and_eq_true] at h
    refine .cons ?_ (refinesB_sound h.2)
    have h1 := h.1
    unfold leafRefB at h1
    split at h1
    · exact .inr ⟨_, rfl, rfl⟩
    · exact .inl (of_decide_eq_true h1)
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

/-- The atom pool: unit bounds and equalities on `x` and `y`, and two non-unit atoms. -/
def pool : List Atom :=
  ([-1, 0, 2].flatMap fun c : Int =>
    [.le ⟨[1], -c⟩, .le ⟨[-1], c⟩, .eq ⟨[1], -c⟩, .le ⟨[0, 1], -c⟩, .le ⟨[0, -1], c⟩,
      .eq ⟨[0, -1], c⟩]) ++
  [.le ⟨[1, -1], 0⟩, .le ⟨[-1, 1], 1⟩, .eq ⟨[1, 1], -1⟩]

/-- Every store of at most two atoms from the pool. -/
def stores : List (List Atom) :=
  [[]] ++ pool.map (fun a => [a]) ++ pool.flatMap fun a => pool.map fun b => [a, b]

/-- The inputs: radius, depth, budget. -/
def inputs : List (Nat × Nat × Nat) :=
  (List.range 3).flatMap fun r => (List.range 5).flatMap fun d => (List.range 5).map fun b => (r, d, b)

/-- One comparison: (refines with equal credit, extremal = pairwise, differs). -/
def compare (Γ : List Atom) (x : Nat × Nat × Nat) : Bool × Bool × Bool :=
  let (r, d, b) := x
  let L := solveW (refSolver r) d b Γ
  let R := solveW (refSolverC intervalCloser r) d b Γ
  let X := solveW (refSolverC extremalCloser r) d b Γ
  (L.2 == R.2 && refinesB L.1 R.1, X == R, L.1 != R.1)

/-- All comparisons: (runs, failures of A2, failures of equal runs, runs that differ). -/
def s1Summary : Nat × Nat × Nat × Nat :=
  stores.foldl (fun acc Γ => inputs.foldl (fun (n, f₁, f₂, dd) x =>
    let (ok₁, ok₂, df) := compare Γ x
    (n + 1, if ok₁ then f₁ else f₁ + 1, if ok₂ then f₂ else f₂ + 1, if df then dd + 1 else dd))
    acc) (0, 0, 0, 0)

#guard stores.length = 463

-- S1: 34,725 runs, no exception; the closer changes 2,304 of them.
#guard s1Summary = (34725, 0, 0, 2304)

/-! ## S2: the controls of step K3 with the extremal closer -/

theorem s2_d1 : (extremalCloser x5, kind (refSolverC extremalCloser 3 x5)) = (none, "unknown") := by
  decide

theorem s2_d2 : extremalCloser contra = some [(1, 1), (0, 1)] := by decide

theorem s2_d2_solve : solve (refSolverC extremalCloser 3) 1 contra = [.closed] := by decide

theorem s2_d3 : extremalCloser contra2 = some [(3, 1), (1, 1)] := by decide

theorem s2_d4 : (extremalCloser three, extremalCloser twoNonUnit) = (none, none) := by decide

theorem s2_d4_leaves : let ls := solve (refSolverC extremalCloser 3) (refFuel 3 three) three
    (ls.length, ls.all Leaf.isUnresolved) = (16, true) := by
  decide +kernel

/-! ## S3: the cost of a call in both forms -/

/-- 40 unit bounds on one column, `x ≤ 20 + i` and `x ≥ -i` for `i < 20`: no crossing. -/
def many : List Atom :=
  (List.range 20).flatMap fun (i : Nat) =>
    [.le ⟨[1], -((20 : Int) + (i : Int))⟩, .le ⟨[-1], -(i : Int)⟩]

/-- The same with one atom `x ≥ 100` at the end: the crossing is found at the last atom. -/
def manyX : List Atom := many ++ [.le ⟨[-1], 100⟩]

/-- The list cells the pairwise closer's lookups walk: `Γ[i]?` reads `i + 1` cells, for every pair. -/
def pairCells (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => (List.range n).foldl (fun acc j => acc + (i + 1) + (j + 1)) acc) 0

#guard many.length = 40
#guard (extremalCloser many, intervalCloser many) = (none, none)
#guard xVisits 0 .empty many = 40
#guard pairCells 40 = 65600
#guard pairCells 40 = 40 * 40 * 41
#guard (intervalCands many).length = 0

-- With a crossing at the end both find it; the extremal closer reads every atom once.
#guard (extremalCloser manyX).isSome && (intervalCloser manyX).isSome
#guard xVisits 0 .empty manyX = 41
#guard pairCells 41 = 41 * 41 * 42

-- The pass stops at the first crossing: put `x ≥ 100` first and it reads two atoms.
#guard xVisits 0 .empty (.le ⟨[-1], 100⟩ :: many) = 2

/-! ## S6: the rows of step C3b at the new default -/

/-- The witnessed labels of a search, with their positions among the candidates. -/
def wits (s : List Atom → Verdict) (S : TypingCtx) (credit slice : Nat) (t : KicsLean.N.L)
    (budget : Nat) : List (Nat × List Int) :=
  ((searchP S s credit slice t budget).candidates.zipIdx).filterMap fun (c, i) =>
    match c.label with | .witnessed m => some (i, m) | .unresolved => none

/-- No witnessed label lost: every label without a closer appears with the interval closer. -/
def keeps (r : Nat) (S : TypingCtx) (credit slice : Nat) (t : KicsLean.N.L) (budget : Nat) : Bool :=
  (wits (refSolver r) S credit slice t budget).all fun w =>
    (wits (refSolverC intervalCloser r) S credit slice t budget).contains w

/-- The thirteen rows of Y2 at radius `r`. -/
def s6Rows (r : Nat) : Bool :=
  keeps r natCtx 0 0 b1 10 && keeps r natCtx 10 5 b1 10 && keeps r natCtx 40 5 b3same 10 &&
  keeps r natCtx 10 5 b4 10 && keeps r natCtx 10 5 b5 10 && keeps r ctx6 40 5 b6 10 &&
  keeps r ctx6 10 5 b6 10 && keeps r natCtx 0 0 b7 10 && keeps r ctx6 40 5 b8alt 10 &&
  keeps r natCtx 40 5 (.guard g1 (.atom twoX) (.hole xId)) 10 && keeps r ctx6 40 5 wide 30 &&
  keeps r natCtx 40 5 b4rev 10 && keeps r natCtx 10 0 b1 10

theorem s6_radius4 : s6Rows 4 = true := by decide +kernel

theorem s6_radius2 : s6Rows 2 = true := by decide +kernel

/-! ## The axioms of the converted files (pinned)

Moved from `KicsLean.IntervalRefine` and `KicsLean.ExtremalCloser`: `#print axioms` is refused in a file with a `module` header (step I18). -/

/-- info: 'KicsLean.Linear.solveW_interval_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.solveW_interval_refines
/-- info: 'KicsLean.Linear.boxStep_unknown_of_intervalCloser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.boxStep_unknown_of_intervalCloser
/-- info: 'KicsLean.Linear.interval_first_model_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.interval_first_model_index

/-- info: 'KicsLean.Linear.extremal_iff_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.extremal_iff_interval
/-- info: 'KicsLean.Linear.solveW_extremal_eq_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.solveW_extremal_eq_interval
/-- info: 'KicsLean.Linear.refProgress_crossing_extremal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.refProgress_crossing_extremal

end Cleap.Tests.IntervalRefine
