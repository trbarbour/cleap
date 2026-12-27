import Cleap.Bridge.M9Cases

/-!
# Cleap.Bridge.M84Once: the search by cases, with each point worked out once (step M84)

doc/TASK-LEAN-AFTER-811.md M84; doc/reports/REPORT-M84.md; `scripts/m84`.

The search by cases of step M9 looks at points one after another, and `solve` is the work at each. Its functions name some results several times:

* `LeastPoint.rows`, which puts a tree into words, solves each split three times and each clash twice, and walks up the bounds of each cycle twice.
* `searchLast` goes through the points of an undecided search again for each of its four trials (`leftOpen`), to hear where it stopped.
* `refute?` runs those trials too. No trial ever gives a refutation (`searchLast_refuted`), so for this caller they are in vain.
* A rule that has found nothing asks `settled` whether that means something, and that is the whole search once more.

Here a result that is needed later is **passed on as a value** (`node`, `Scan`), so it is worked out once, whatever the compiler shares. `rowsOnce_same`, `searchOnce_same`,
`refuteOnce_same` and `verdict_same` say that nothing else changes, for all systems: the same numbers, trees and rows, and for an open search the same first reason and number of
cases left. How often the compiled programs run `solve` isn't a property of a function. That is an observation, by the emitted code and by a counter in the linked program.

An experiment: no rule, table or default changes, and the modules of steps M7 to M12 are imported as they are.
-/

namespace Cleap.Bridge.M84Once

open Cleap.Bridge.LeastPoint

/-! ## A tree in words -/

/-- **One node**: its row, and the points of its cases. One `solve` at most. -/
def node (gs : List Con) (d : Nat) (x : List Nat) : Step → List Row × List (List Nat)
  | .climb => match solve (inClass gs) fuel x with
    | .clash g y => ([.clash d g y.reverse], [])
    | _ => ([], [])
  | .cycle _ is => ([.cycle d (Cleap.Bridge.Diff.walkEdges (edgesAt gs x) is) x.reverse], [])
  | .split i second => match solve (inClass gs) fuel x with
    | .least y => match gs[i]? with
      | some c =>
        let s := dot c.cs y + c.k
        let zs := if c.cs.length = y.length then ((pairs? c.cs).map (shareBy s y second)).getD [] else []
        ([.split d c.guard s.toNat zs.length y.reverse], zs)
      | none => ([], [])
    | _ => ([], [])

/-- `LeastPoint.rows`, with each node worked out once. -/
def rowsOnce (gs : List Con) : List Step → List (Nat × List Nat) → List Row
  | s :: ss, (d, x) :: xs =>
    let (row, zs) := node gs d x s
    row ++ rowsOnce gs ss (zs.map (d + 1, ·) ++ xs)
  | _, _ => []

theorem node_next (gs : List Con) (d : Nat) (x : List Nat) (s : Step) : (node gs d x s).2 = (s.next gs x).getD [] := by
  cases s with
  | climb => unfold node; rw [next_climb]; dsimp only; cases solve (inClass gs) fuel x <;> rfl
  | cycle b is => unfold node; rw [next_cycle]; dsimp only; split <;> rfl
  | split i second =>
    unfold node; rw [next_split]; dsimp only
    cases solve (inClass gs) fuel x with
    | least y =>
      dsimp only
      unfold splitAt?
      cases gs[i]? with
      | none => rfl
      | some c => dsimp only; split <;> rfl
    | _ => rfl

/-- **The same rows**, for any list of nodes, also one that the check refuses. -/
theorem rowsOnce_same (gs : List Con) : ∀ (ss : List Step) (xs : List (Nat × List Nat)), rowsOnce gs ss xs = LeastPoint.rows gs ss xs
  | [], _ => by unfold rowsOnce LeastPoint.rows; rfl
  | _ :: _, [] => rfl
  | s :: ss, (d, x) :: xs => by
    have h2 := node_next gs d x s
    unfold rowsOnce LeastPoint.rows
    dsimp only
    rw [rowsOnce_same gs ss, ← h2]
    congr 1
    rw [h2]
    unfold node
    cases s with
    | climb => cases solve (inClass gs) fuel x <;> rfl
    | cycle b is => rfl
    | split i second =>
      rw [next_split]
      dsimp only
      cases solve (inClass gs) fuel x with
      | least y =>
        dsimp only
        unfold splitAt?
        cases gs[i]? with
        | none => rfl
        | some c => dsimp only; split <;> rfl
      | _ => rfl

/-! ## The search and its trials -/

/-- **What one pass over the points says**: the answer, the constraints that stopped a case with the numbers reached, and the points without budget. -/
structure Scan where
  shared : Shared
  stops : List (Con × List Nat)
  rest : List (List Nat)

/-- `LeastPoint.search`, which also keeps what the trials ask for. -/
def scan (gs : List Con) : Nat → List (List Nat) → Scan
  | _, [] => ⟨.refuted [], [], []⟩
  | 0, x :: xs => ⟨.undecided .spent (xs.length + 1), [], x :: xs⟩
  | k + 1, x :: xs => match look gs x with
    | .found y => ⟨.found y, [], []⟩
    | .step s ys =>
      let r := scan gs k (ys ++ xs)
      { r with shared := r.shared.step s }
    | .stuck w stop =>
      let r := scan gs k xs
      { r with shared := r.shared.stuck w, stops := stop.toList ++ r.stops }

/-- The trials of the constraints that stopped a case, without those that propose nothing. -/
def Scan.trials (r : Scan) (ps : Propose) : List (List (List Nat)) := (r.stops.map fun p => ps p.1 p.2).filter (!·.isEmpty)

theorem scan_shared (gs : List Con) : ∀ (k : Nat) (xs : List (List Nat)), (scan gs k xs).shared = search gs k xs
  | 0, [] | _ + 1, [] | 0, _ :: _ => rfl
  | k + 1, x :: xs => by
    unfold scan search
    cases look gs x with
    | found y => rfl
    | step s ys => exact congrArg (Shared.step s) (scan_shared gs k (ys ++ xs))
    | stuck w stop => exact congrArg (Shared.stuck w) (scan_shared gs k xs)

/-- **One pass is enough for every trial**: what `leftOpen` hears in a pass of its own is kept already. -/
theorem scan_open (gs : List Con) (ps : Propose) : ∀ (k : Nat) (xs : List (List Nat)), leftOpen gs ps k xs = ((scan gs k xs).trials ps, (scan gs k xs).rest)
  | 0, [] | _ + 1, [] | 0, _ :: _ => rfl
  | k + 1, x :: xs => by
    unfold scan leftOpen
    cases look gs x with
    | found y => rfl
    | step s ys => exact scan_open gs ps k (ys ++ xs)
    | stuck w stop =>
      dsimp only
      rw [scan_open gs ps k xs]
      cases stop with
      | none => rfl
      | some p =>
        show (if (ps p.1 p.2).isEmpty then _ else _, _) = ((List.filter _ (ps p.1 p.2 :: _), _) : List (List (List Nat)) × List (List Nat))
        rw [List.filter_cons]
        cases (ps p.1 p.2).isEmpty <;> rfl

/-- Step M10's search is its first part and one trial. -/
theorem with_trial (k t n : Nat) (gs : List Con) : searchWith k t n gs = (search gs k [List.replicate n 0]).orTrial fun _ =>
    match leftOpen gs Con.tries k [List.replicate n 0] with
    | ([], _) => none
    | (ws, xs) => trial gs Con.tries t (ws ++ [xs]) := by
  unfold searchWith
  cases search gs k [List.replicate n 0] with
  | found _ | refuted _ => rfl
  | undecided w l =>
    unfold Shared.orTrial
    dsimp only
    obtain ⟨_ | ⟨a, as⟩, xs⟩ := leftOpen gs Con.tries k [List.replicate n 0] <;> rfl

/-- And step M11's has one more. -/
theorem more_trial (k t m n : Nat) (gs : List Con) : searchMore k t m n gs = (searchWith k t n gs).orTrial fun _ =>
    if gs.any Con.pushesMany then
      trial gs Con.both m ((leftOpen gs Con.both k [List.replicate n 0]).1 ++ [(leftOpen gs Con.both k [List.replicate n 0]).2])
    else none := by
  unfold searchMore
  cases searchWith k t n gs with
  | found _ | refuted _ => rfl
  | undecided w l => cases gs.any Con.pushesMany <;> rfl

/-- **`LeastPoint.searchLast` with one pass** before its trials. The trials and their budgets are the same. -/
def searchOnce (k t m e b n : Nat) (gs : List Con) : Shared :=
  let r := scan gs k [List.replicate n 0]
  (((r.shared.orTrial fun _ => match r.trials Con.tries with
    | [] => none
    | ws => trial gs Con.tries t (ws ++ [r.rest])).orTrial fun _ =>
      if gs.any Con.pushesMany then trial gs Con.both m (r.trials Con.both ++ [r.rest]) else none).orTrial fun _ =>
        trial gs Con.both e ((r.rest.take e).map ([·]))).orTrial fun _ =>
          match r.trials (Con.within gs) with
          | [] => none
          | _ => trial gs (Con.within gs) b [[List.replicate n 0]]

/-- **The same answer**, for all budgets and systems: the same numbers, the same tree, and for an open search the same first reason and number of cases. -/
theorem searchOnce_same (k t m e b n : Nat) (gs : List Con) : searchOnce k t m e b n gs = searchLast k t m e b n gs := by
  unfold searchOnce searchLast trialEach trialWithin
  rw [more_trial, with_trial, scan_open, scan_open, scan_open, ← scan_shared]
  dsimp only
  congr 4
  funext _
  cases (scan gs k [List.replicate n 0]).trials Con.tries <;> rfl

/-- The search with the library's budgets. -/
def searchFromOnce (n : Nat) (gs : List Con) : Shared := searchOnce points trials trials trials trials n gs

theorem searchFromOnce_same (n : Nat) (gs : List Con) : searchFromOnce n gs = searchFrom n gs := searchOnce_same ..

/-! ## What the rules ask -/

/-- The tree of an answer, if it begins with a split. -/
def tree : Shared → Option (List Step)
  | .refuted (.split i second :: ss) => some (.split i second :: ss)
  | _ => none

/-- Whether an answer is exact, for a system of `n` unknowns. -/
def exact (n : Nat) : Shared → Bool
  | .found x => x.length == n
  | .refuted (.split _ _ :: _) => true
  | _ => false

/-- **`LeastPoint.refute?` without trials.** -/
def refuteOnce (n : Nat) (gs : List Con) : Option (List Step) := if shares gs then tree (search gs points [List.replicate n 0]) else none

theorem refute_tree (n : Nat) (gs : List Con) : refute? n gs = if shares gs then tree (searchFrom n gs) else none := by
  unfold refute?
  refine congrArg (fun t => if shares gs then t else none) ?_
  cases hs : search gs points [List.replicate n 0] with
  | refuted ss =>
    rw [show searchFrom n gs = .refuted ss from searchLast_refuted.mpr hs]
    obtain _ | ⟨_ | _ | _, _⟩ := ss <;> rfl
  | _ =>
    cases hl : searchFrom n gs with
    | refuted ss => rw [searchLast_refuted.mp hl] at hs; cases hs
    | _ => rfl

theorem settled_exact (n : Nat) (gs : List Con) : settled n gs = if shares gs then exact n (searchFrom n gs) else true := by
  unfold settled
  generalize searchFrom n gs = r
  cases shares gs <;> obtain _ | (_ | ⟨_ | _ | _, _⟩) | _ := r <;> rfl

theorem refuteOnce_same (n : Nat) (gs : List Con) : refuteOnce n gs = refute? n gs := by
  rw [refute_tree]
  unfold refuteOnce
  refine congrArg (fun t => if shares gs then t else none) ?_
  have h : ∀ ss, searchFrom n gs = .refuted ss ↔ search gs points [List.replicate n 0] = .refuted ss := fun ss => searchLast_refuted
  cases hs : search gs points [List.replicate n 0] with
  | refuted ss => rw [(h ss).mpr hs]
  | _ =>
    cases hl : searchFrom n gs with
    | refuted ss => rw [hs] at h; exact nomatch (h ss).mp hl
    | _ => rfl

/-- **Both questions of a rule**, the tree and whether its absence means something, from one search. The trials run only if the first pass is undecided. -/
def verdict (n : Nat) (gs : List Con) : Option (List Step) × Bool :=
  if shares gs then
    let r := searchFromOnce n gs
    (tree r, exact n r)
  else (none, true)

theorem verdict_same (n : Nat) (gs : List Con) : verdict n gs = (refute? n gs, settled n gs) := by
  rw [refute_tree, settled_exact]
  unfold verdict
  rw [searchFromOnce_same]
  split <;> rfl

/-- **The message of a refutation by cases**, as `LineMember.outcomeTree` has it: the tree, then its rows. -/
def explain (n : Nat) (gs : List Con) : Option (List Row) := (refute? n gs).map fun ss => LeastPoint.rows gs ss [(0, List.replicate n 0)]

def explainOnce (n : Nat) (gs : List Con) : Option (List Row) := (refuteOnce n gs).map fun ss => rowsOnce gs ss [(0, List.replicate n 0)]

theorem explainOnce_same (n : Nat) (gs : List Con) : explainOnce n gs = explain n gs := by
  unfold explainOnce explain
  rw [refuteOnce_same]
  exact congrArg (fun f => Option.map f (refute? n gs)) (funext fun ss => rowsOnce_same ..)

/-! ## On terms -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

/-- `LeastPoint.tree?` for a term's guards. -/
def treeOnce {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (List Step) :=
  let s := system (numIx ρ) 0 e
  refuteOnce s.1 s.2

theorem treeOnce_same {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : treeOnce ρ e = tree? ρ e := refuteOnce_same ..

/-- **A tree that is found excludes every value** of the original term. -/
theorem treeOnce_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {ss : List Step} (h : treeOnce ρ e = some ss) : Cleap.Bridge.AbsRules.Excl ρ e :=
  treeCheck_excl (tree?_ok (treeOnce_same ρ e ▸ h))

end Cleap.Bridge.M84Once
