import Cleap.Bridge.M8Split
import Cleap.Bridge.M11Edges
import Cleap.Bridge.M12Trial
import Cleap.Bridge.M7Fixed
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M9Cases: a system refuted by cases (steps M9.1, M9.2)

doc/TASK-M9.md D1 to D8. Where a guard pushes up two unknowns, what it lacks is shared between them in finitely
many ways (`share_cover`). The search tries the ways in turn. Where one gives numbers that every guard accepts,
that is a proposal of a witness. Where each is refuted, so is the system, and the steps of the search are the
certificate.

* `Step`: one node of the tree of cases, and `casesOk` its check. **The tree is written as the list of its nodes,
  each before its children**; the check keeps the points still to be refuted, takes one for each node, and puts
  the children's points, which it computes itself, in front. So a case left out or one too many is refused.
* `casesOk_refutes` (D5): a list accepted from zero leaves no solution. Nothing about the search is used.
* `look`, `search`: the finder. `Shared` is what it says: numbers, a refutation, or open, with the first reason
  and how many cases were left (D3). `search_found`, `search_refuted`: both answers check.
* `trial`, `searchWith`, `searchMore` (steps M10.2, M11.2): where the finder is left open by a guard with too many ways,
  or by one that pushes up three unknowns or more, some points are tried for a witness.
* `searchLast` (step M12): where that is undecided too, each point that the search had no budget for takes its turn
  (`trialEach`), then shares within the unknowns' bounds are tried (`trialWithin`). `searchLast_refuted`: a refutation
  never comes from any trial.
* `settled`: where the finder is exact, so that no certificate exists that it doesn't find.
-/

namespace Cleap.Bridge.LeastPoint

open Cleap.Bridge.Diff (Edge edges cycleOk cycleIn? cycle_refutes edges_hold num lowered lowered_hold extra extra_hold)

/-! ## The certificate -/

/-- **A node of the tree of cases**, at a point below which there is no solution left to look at. `climb`: raising
what must rise reaches a guard that nothing can raise. `cycle`: the differences and the bounds reached contain a
closed walk of positive weight. `split`: the constraint at a position is shared out, by the second of its two
unknowns or by the first, after raising what must rise. -/
inductive Step where
  | climb
  | cycle (start : Nat) (edges : List Nat)
  | split (at_ : Nat) (second : Bool)
  deriving DecidableEq, Repr

/-- The lower bounds reached, as edges (D7): added by the check, and marked as bounds. -/
def boundEdges : Nat → List Nat → List Edge
  | _, [] => []
  | i, x :: xs => ⟨.bound, i + 1, 0, x⟩ :: boundEdges (i + 1) xs

/-- The first edges of a system at a point: its differences, the bounds reached, and the other guards with those bounds put for
the unknowns that aren't at an end (step M10.1). The bounds are the point's own, where this case began: none that the
climb from it reached, which could rest on the guard itself, and none of another case (doc/TASK-M10.md D7). -/
def edgesFirst (gs : List Con) (x : List Nat) : List Edge := edges x.length gs ++ boundEdges 0 x ++ lowered gs x

/-- **The edges of a system at a point**: the first ones, then those of step M11, whose places are after them. -/
def edgesAt (gs : List Con) (x : List Nat) : List Edge := edgesFirst gs x ++ extra gs x

/-- The points that share out a constraint at a point. -/
def splitAt? (gs : List Con) (y : List Nat) (i : Nat) (second : Bool) : Option (List (List Nat)) :=
  match gs[i]? with
  | none => none
  | some c => if c.cs.length = y.length then
      (pairs? c.cs).map (shareBy (dot c.cs y + c.k) y second) else none

/-- **What a node leaves to refute** at a point: nothing for a leaf that checks, the points of the cases for a
split. A node that doesn't check gives `none`. -/
def Step.next (gs : List Con) (x : List Nat) : Step → Option (List (List Nat))
  | .climb => match solve (inClass gs) fuel x with
    | .clash _ _ => some []
    | _ => none
  | .cycle b is => if cycleOk (edgesAt gs x) b is then some [] else none
  | .split i second => match solve (inClass gs) fuel x with
    | .least y => splitAt? gs y i second
    | _ => none

theorem next_climb (gs : List Con) (x : List Nat) : Step.climb.next gs x =
    match solve (inClass gs) fuel x with
    | .clash _ _ => some []
    | _ => none := rfl

theorem next_cycle (gs : List Con) (x : List Nat) (b : Nat) (is : List Nat) : (Step.cycle b is).next gs x =
    if cycleOk (edgesAt gs x) b is then some [] else none := rfl

theorem next_split (gs : List Con) (x : List Nat) (i : Nat) (second : Bool) : (Step.split i second).next gs x =
    match solve (inClass gs) fuel x with
    | .least y => splitAt? gs y i second
    | _ => none := rfl

/-- **The check of a tree of cases**: one node for each point, in order. -/
def casesOk (gs : List Con) : List Step → List (List Nat) → Bool
  | [], [] => true
  | s :: ss, x :: xs => match s.next gs x with
    | some ys => casesOk gs ss (ys ++ xs)
    | none => false
  | _, _ => false

theorem boundEdges_hold {ys : List Nat} : ∀ {i : Nat} {xs : List Nat}, (∀ j, at0 xs j ≤ at0 ys (i + j)) →
    ∀ e ∈ boundEdges i xs, e.holds (num ys)
  | _, [], _, _, he => nomatch he
  | i, x :: xs, h, e, he => by
    cases he with
    | head =>
      have h0 : x ≤ at0 ys i := h 0
      show (0 : Int) + (x : Int) ≤ (at0 ys i : Int)
      omega
    | tail _ he =>
      exact boundEdges_hold (i := i + 1) (xs := xs)
        (fun j => by have := h (j + 1); rwa [show i + (j + 1) = i + 1 + j by omega] at this) e he

/-- **One node**: a solution above the point is above one of the points left. -/
theorem Step.next_cover {gs : List Con} {x y : List Nat} (hn : ∀ c ∈ gs, c.cs.length = y.length) (hy : Sol gs y)
    (hl : LE x y) : ∀ {s : Step} {ys : List (List Nat)}, s.next gs x = some ys → ∃ z ∈ ys, LE z y
  | .climb, ys, h => by
    rw [next_climb] at h
    split at h
    · rename_i g p hs
      exact absurd hs ((solve_spec (inClass_ok _) (inClass_sol hy) hl).1 g p)
    · cases h
  | .cycle b is, ys, h => by
    rw [next_cycle] at h
    split at h
    · rename_i hc
      refine absurd (fun e he => ?_) (cycle_refutes hc (num y))
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact edges_hold hn hy e he
          · exact boundEdges_hold (fun j => by rw [Nat.zero_add]; exact le_at0 hl j) e he
        · exact lowered_hold hn hy hl hl.length e he
      · exact extra_hold hn hy hl e he
    · cases h
  | .split i second, ys, h => by
    rw [next_split] at h
    split at h
    · rename_i x' hs
      have hl' := (solve_spec (inClass_ok _) (inClass_sol hy) hl).2 x' hs
      unfold splitAt? at h
      split at h
      · cases h
      · rename_i c hc
        split at h
        · rename_i hlen
          obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
          exact share_cover second hp hl' hlen (hy c (List.mem_of_getElem? hc))
        · cases h
    · cases h

/-- **Soundness**: where the check accepts, no solution is above any of the points. -/
theorem casesOk_sound {gs : List Con} {y : List Nat} (hn : ∀ c ∈ gs, c.cs.length = y.length) (hy : Sol gs y) :
    ∀ {ss : List Step} {xs : List (List Nat)}, casesOk gs ss xs = true → ∀ x ∈ xs, ¬ LE x y
  | [], [], _, _, hx => nomatch hx
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => nomatch h
  | s :: ss, x :: xs, h, z, hz => by
    unfold casesOk at h
    split at h
    · rename_i ys hs
      have ih := casesOk_sound hn hy h
      cases hz with
      | head =>
        intro hl
        obtain ⟨w, hw, hle⟩ := s.next_cover hn hy hl hs
        exact ih w (List.mem_append_left _ hw) hle
      | tail _ hz => exact ih z (List.mem_append_right _ hz)
    · cases h

/-- **A refutation by cases** of a system of `n` unknowns: a tree that begins with a split, accepted from zero.
(A tree that is a single leaf is `clash?` or `Diff.cycleCheck`.) -/
def refutes (n : Nat) (gs : List Con) : List Step → Bool
  | .split i second :: ss => casesOk gs (.split i second :: ss) [List.replicate n 0]
  | _ => false

/-- **Only the whole tree refutes, and it starts from zero** (D5). -/
theorem refutes_sound {n : Nat} {gs : List Con} {ss : List Step} (h : refutes n gs ss = true) {y : List Nat}
    (hl : y.length = n) (hn : ∀ c ∈ gs, c.cs.length = n) : ¬ Sol gs y := fun hy => by
  unfold refutes at h
  split at h
  · exact casesOk_sound (fun c hc => (hn c hc).trans hl.symm) hy h _ (.head _) (hl ▸ LE.zeros y)
  · cases h

/-! ## The search -/

/-- **Why a case is left open.** Three numbers are kept apart where a guard has too many ways (D1): what the guard
`lacks` at the point, the `most` that the unknown shared out first is raised by, and the number of `ways`. -/
inductive Open where
  | tooWide (guard lacks most ways : Nat) (reached : List Nat)
  | pushesMore (guard : Nat) (reached : List Nat)
  | climbing (reached : List Nat)
  | spent
  deriving DecidableEq, Repr

/-- **How a search ends**: numbers that every constraint accepts; a refutation, as the nodes of its tree; or open,
with the first reason and the number of cases left. -/
inductive Shared where
  | found (x : List Nat)
  | refuted (steps : List Step)
  | undecided (why : Open) (left : Nat)
  deriving DecidableEq, Repr

/-- A node before the rest. -/
def Shared.step (s : Step) : Shared → Shared
  | .refuted ss => .refuted (s :: ss)
  | r => r

/-- A case left open before the rest: its reason is the first, and numbers found are still numbers (D3). -/
def Shared.stuck (w : Open) : Shared → Shared
  | .found x => .found x
  | .refuted _ => .undecided w 1
  | .undecided _ k => .undecided w (k + 1)

/-- **Which unknown is shared out first** (D2), compared before any list is made: the first where it has few enough
ways, else the second where that has. So a coefficient's place doesn't decide whether there is an answer. (The one
with fewer ways every time would change witnesses that were given before; `doc/reports/REPORT-M9.md`.) -/
def order? (s a b : Int) : Option Bool :=
  if ways s a ≤ wide then some false else if ways s b ≤ wide then some true else none

/-- The first constraint that fails at a point, with its position. -/
def fails? (y : List Nat) : List Con → Nat → Option (Nat × Con)
  | [], _ => none
  | c :: cs, i => if c.holds y then fails? y cs (i + 1) else some (i, c)

theorem fails?_none {y : List Nat} : ∀ {gs : List Con} {i : Nat}, fails? y gs i = none → Sol gs y
  | [], _, _, _, hc => nomatch hc
  | c :: cs, i, h, d, hd => by
    unfold fails? at h
    split at h
    · rename_i hc
      cases hd with
      | head => exact hc
      | tail _ hd => exact fails?_none h d hd
    · cases h

/-- Why a constraint that fails can't be shared out. -/
def Con.why (c : Con) (y : List Nat) : Open :=
  match pairs? c.cs with
  | none => .pushesMore c.guard y
  | some p =>
    let s := dot c.cs y + c.k
    let a := max p.1.2 p.2.2
    .tooWide c.guard s.toNat (up s a) (ways s a) y

/-- **What a point is**: numbers that every constraint accepts, a node of the tree with the points it leaves, or a
case left open, with the constraint that stopped it and the numbers reached there, where a trial has something to share
out. -/
inductive Look where
  | found (x : List Nat)
  | step (s : Step) (next : List (List Nat))
  | stuck (why : Open) (stop : Option (Con × List Nat))

def look (gs : List Con) (x : List Nat) : Look :=
  match solve (inClass gs) fuel x with
  | .clash _ _ => .step .climb []
  | .climbing => match cycleIn? (edgesFirst gs x) (extra gs x) x.length with
    | some p => .step (.cycle p.1 p.2) []
    | none => .stuck (.climbing x) none
  | .least y => match fails? y gs 0 with
    | none => .found y
    | some (i, c) =>
      match (pairs? c.cs).bind fun p => order? (dot c.cs y + c.k) p.1.2 p.2.2 with
      | none => .stuck (c.why y) (some (c, y))
      | some second => match splitAt? gs y i second with
        | some ys => .step (.split i second) ys
        | none => .stuck (c.why y) none

/-- **The search**, the first point first. A case left open doesn't end it (D3). -/
def search (gs : List Con) : Nat → List (List Nat) → Shared
  | _, [] => .refuted []
  | 0, _ :: xs => .undecided .spent (xs.length + 1)
  | k + 1, x :: xs => match look gs x with
    | .found y => .found y
    | .step s ys => (search gs k (ys ++ xs)).step s
    | .stuck w _ => (search gs k xs).stuck w

theorem look_found {gs : List Con} {x y : List Nat} (h : look gs x = .found y) : Sol gs y := by
  unfold look at h
  split at h
  · cases h
  · split at h <;> cases h
  · split at h
    · rename_i hf; cases h; exact fails?_none hf
    · split at h
      · cases h
      · split at h <;> cases h

theorem look_step {gs : List Con} {x : List Nat} {s : Step} {ys : List (List Nat)} (h : look gs x = .step s ys) :
    s.next gs x = some ys := by
  unfold look at h
  split at h
  · rename_i hs; cases h
    rw [next_climb, hs]
  · split at h
    · rename_i p hp; cases h
      rw [next_cycle]; exact ite_eq_left (Cleap.Bridge.Diff.cycleIn?_ok hp)
    · cases h
  · rename_i y hs
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hy; cases h
          rw [next_split, hs]; exact hy
        · cases h

/-- **What is found satisfies every constraint.** -/
theorem search_found {gs : List Con} : ∀ {k : Nat} {xs : List (List Nat)} {y : List Nat},
    search gs k xs = .found y → Sol gs y
  | 0, [], _, h | _ + 1, [], _, h | 0, _ :: _, _, h => nomatch h
  | k + 1, x :: xs, y, h => by
    unfold search at h
    split at h
    · rename_i hf; cases h; exact look_found hf
    · rename_i s ys _
      cases hr : search gs k (ys ++ xs) <;> rw [hr] at h <;> cases h
      exact search_found hr
    · cases hr : search gs k xs <;> rw [hr] at h <;> cases h
      exact search_found hr

/-- **A refutation that is found checks.** -/
theorem search_refuted {gs : List Con} : ∀ {k : Nat} {xs : List (List Nat)} {ss : List Step},
    search gs k xs = .refuted ss → casesOk gs ss xs = true
  | 0, [], _, h | _ + 1, [], _, h => by cases h; rfl
  | 0, _ :: _, _, h => nomatch h
  | k + 1, x :: xs, ss, h => by
    unfold search at h
    split at h
    · cases h
    · rename_i s ys hs
      cases hr : search gs k (ys ++ xs) <;> rw [hr] at h <;> cases h
      unfold casesOk
      rw [look_step hs]
      exact search_refuted hr
    · cases hr : search gs k xs <;> rw [hr] at h <;> cases h

/-! ### The trials (steps M10.2, M11.2 and M12) -/

/-- **What a trial proposes** for a constraint that stopped a case, at the numbers reached there. The points cover nothing,
so nothing is concluded from them. -/
abbrev Propose : Type := Con → List Nat → List (List Nat)

/-- The proposals of the second trial: the ways of a guard that pushes up two, the raises of one that pushes up more. -/
def Con.both : Propose := fun c y => c.tries y ++ c.many y

/-- The proposals at a case left open. -/
def Propose.at_ (ps : Propose) : Option (Con × List Nat) → List (List Nat)
  | some (c, y) => ps c y
  | none => []

/-- What a search leaves open: the trial of each constraint that has one, and the points it had no budget for. -/
def leftOpen (gs : List Con) (ps : Propose) : Nat → List (List Nat) → List (List (List Nat)) × List (List Nat)
  | _, [] => ([], [])
  | 0, xs => ([], xs)
  | k + 1, x :: xs => match look gs x with
    | .found _ => ([], [])
    | .step _ ys => leftOpen gs ps k (ys ++ xs)
    | .stuck _ stop =>
      let r := leftOpen gs ps k xs
      let ts := ps.at_ stop
      (if ts.isEmpty then r.1 else ts :: r.1, r.2)

/-- **The first list of a queue**, which is a front and the lists added since, the last one first. So a list is added in one
step, however many are waiting: a queue that is one list costs each turn a step for every list in it (step M12, O6). -/
def pop {α : Type} : List α → List α → Option (α × List α × List α)
  | l :: q, b => some (l, q, b)
  | [], b => match b.reverse with
    | [] => none
    | l :: q => some (l, q, [])

/-- **The trial** (M10, D5, D6): the lists take turns, one point each, with a budget of its own. The cases of a point go in
front of its own list, and a trial met on the way becomes a list of its own. **It gives numbers or nothing**: nothing
says only that none were found. -/
def trial (gs : List Con) (ps : Propose) : Nat → List (List (List Nat)) → (added : List (List (List Nat)) := []) →
    Option (List Nat)
  | 0, _, _ => none
  | k + 1, q, b => match pop q b with
    | none => none
    | some ([], q, b) => trial gs ps k q b
    | some (x :: xs, q, b) => match look gs x with
      | .found y => some y
      | .step _ ys => trial gs ps k q ((ys ++ xs) :: b)
      | .stuck _ stop => trial gs ps k q (ps.at_ stop :: xs :: b)

theorem trial_found {gs : List Con} {ps : Propose} : ∀ {k : Nat} {q b : List (List (List Nat))} {y : List Nat},
    trial gs ps k q b = some y → Sol gs y
  | 0, _, _, _, h => nomatch h
  | k + 1, q, b, y, h => by
    unfold trial at h
    split at h
    · cases h
    · exact trial_found h
    · split at h
      · rename_i hx; cases h; exact look_found hx
      · exact trial_found h
      · exact trial_found h

/-- The turns of a trial, of either. -/
def trials : Nat := 200

/-- **The search over a system of `n` unknowns, from zero**, with its two budgets: `k` points for a witness or a
refutation; then, only where that is undecided and some constraint had too many ways, `t` turns of the trial. So the
trial takes nothing from the search, and changes no answer of it. -/
def searchWith (k t n : Nat) (gs : List Con) : Shared :=
  match search gs k [List.replicate n 0] with
  | .undecided w l => match leftOpen gs Con.tries k [List.replicate n 0] with
    | ([], _) => .undecided w l
    | (ws, xs) => match trial gs Con.tries t (ws ++ [xs]) with
      | some y => .found y
      | none => .undecided w l
  | r => r

theorem searchWith_found {k t n : Nat} {gs : List Con} {y : List Nat} (h : searchWith k t n gs = .found y) :
    Sol gs y := by
  unfold searchWith at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i ht; cases h; exact trial_found ht
      · cases h
  · exact search_found h

/-- **A refutation is the search's own** (D5): the trial gives none. -/
theorem searchWith_refuted {k t n : Nat} {gs : List Con} {ss : List Step} :
    searchWith k t n gs = .refuted ss ↔ search gs k [List.replicate n 0] = .refuted ss := by
  unfold searchWith
  cases search gs k [List.replicate n 0] with
  | found _ | refuted _ => exact Iff.rfl
  | undecided w l =>
    refine ⟨fun h => ?_, nofun⟩
    dsimp only at h
    split at h
    · cases h
    · split at h <;> cases h

/-- **What the search found without the trial it still finds**, the same numbers. -/
theorem searchWith_of_found {k t n : Nat} {gs : List Con} {y : List Nat}
    (h : search gs k [List.replicate n 0] = .found y) : searchWith k t n gs = .found y := by
  unfold searchWith; rw [h]

/-- **The same, with the second trial** (step M11.2): where the first leaves it undecided and some constraint pushes up
three unknowns or more, `m` turns of a trial that takes the raises of those too. It comes last, so it changes no answer
that step M10 gives. -/
def searchMore (k t m n : Nat) (gs : List Con) : Shared :=
  match searchWith k t n gs with
  | .undecided w l => if gs.any Con.pushesMany then
      let r := leftOpen gs Con.both k [List.replicate n 0]
      match trial gs Con.both m (r.1 ++ [r.2]) with
      | some y => .found y
      | none => .undecided w l
    else .undecided w l
  | r => r

theorem searchMore_found {k t m n : Nat} {gs : List Con} {y : List Nat} (h : searchMore k t m n gs = .found y) :
    Sol gs y := by
  unfold searchMore at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · rename_i ht; cases h; exact trial_found ht
      · cases h
    · cases h
  · exact searchWith_found h

/-- **A refutation is the search's own** (M11, D6): neither trial gives one, whatever its budget. -/
theorem searchMore_refuted {k t m n : Nat} {gs : List Con} {ss : List Step} :
    searchMore k t m n gs = .refuted ss ↔ search gs k [List.replicate n 0] = .refuted ss := by
  rw [← searchWith_refuted (t := t)]
  unfold searchMore
  cases searchWith k t n gs with
  | found _ | refuted _ => exact Iff.rfl
  | undecided w l =>
    refine ⟨fun h => ?_, nofun⟩
    dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h

/-- **What step M10 found is still found**, the same numbers. -/
theorem searchMore_of_found {k t m n : Nat} {gs : List Con} {y : List Nat} (h : searchWith k t n gs = .found y) :
    searchMore k t m n gs = .found y := by
  unfold searchMore; rw [h]

/-- What a further trial says, where a search ended undecided. It isn't run otherwise. -/
def Shared.orTrial (r : Shared) (t : Unit → Option (List Nat)) : Shared :=
  match r with
  | .undecided w l => match t () with
    | some y => .found y
    | none => .undecided w l
  | r => r

theorem Shared.orTrial_congr {r r' : Shared} {t t' : Unit → Option (List Nat)} (hr : r = r') (ht : t () = t' ()) :
    r.orTrial t = r'.orTrial t' := by
  subst hr; unfold orTrial; rw [ht]

theorem Shared.orTrial_found {r : Shared} {t : Unit → Option (List Nat)} {y : List Nat} (h : r.orTrial t = .found y) :
    r = .found y ∨ t () = some y := by
  cases r with
  | undecided w l =>
    unfold orTrial at h
    dsimp only at h
    split at h
    · rename_i ht; cases h; exact .inr ht
    · cases h
  | _ => exact .inl h

theorem Shared.orTrial_refuted {r : Shared} {t : Unit → Option (List Nat)} {ss : List Step} :
    r.orTrial t = .refuted ss ↔ r = .refuted ss := by
  cases r with
  | undecided w l =>
    refine ⟨fun h => ?_, nofun⟩
    unfold orTrial at h
    dsimp only at h
    split at h <;> cases h
  | _ => exact Iff.rfl

/-- **Each point that the search had no budget for, as a list of its own** (step M12.1), so that a long first case doesn't
take the turns of the others. The lists of the earlier trials aren't among them: those were tried. One turn takes one
list, so lists after the first `m` would never have one. -/
def trialEach (k m n : Nat) (gs : List Con) : Option (List Nat) :=
  trial gs Con.both m (((leftOpen gs Con.both k [List.replicate n 0]).2.take m).map ([·]))

/-- **From zero, with shares within the bounds of the single unknowns** (step M12.2), where the search met a guard that can
be shared out so. -/
def trialWithin (k m n : Nat) (gs : List Con) : Option (List Nat) :=
  match (leftOpen gs (Con.within gs) k [List.replicate n 0]).1 with
  | [] => none
  | _ => trial gs (Con.within gs) m [[List.replicate n 0]]

theorem trialEach_found {k m n : Nat} {gs : List Con} {y : List Nat} (h : trialEach k m n gs = some y) : Sol gs y :=
  trial_found h

theorem trialWithin_found {k m n : Nat} {gs : List Con} {y : List Nat} (h : trialWithin k m n gs = some y) :
    Sol gs y := by
  unfold trialWithin at h
  split at h
  · cases h
  · exact trial_found h

/-- **What one pass over the points says**: the answer, the constraints that stopped a case with the numbers reached, and the points without budget. -/
structure Scan where
  shared : Shared
  stops : List (Con × List Nat)
  rest : List (List Nat)

/-- `search`, which also keeps what the trials ask for. -/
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

/-- **The search with its last two trials** (step M12), each with a budget of its own, `e` and `b` turns, and each only
where all before it is undecided. So they change no answer that step M11 gives. The points are gone through once: the
trials read what that pass kept (step M84). `searchLast_eq` has the search as steps M10 to M12 describe it. -/
def searchLast (k t m e b n : Nat) (gs : List Con) : Shared :=
  let r := scan gs k [List.replicate n 0]
  (((r.shared.orTrial fun _ => match r.trials Con.tries with
    | [] => none
    | ws => trial gs Con.tries t (ws ++ [r.rest])).orTrial fun _ =>
      if gs.any Con.pushesMany then trial gs Con.both m (r.trials Con.both ++ [r.rest]) else none).orTrial fun _ =>
        trial gs Con.both e ((r.rest.take e).map ([·]))).orTrial fun _ =>
          match r.trials (Con.within gs) with
          | [] => none
          | _ => trial gs (Con.within gs) b [[List.replicate n 0]]

/-- **One pass gives the same answer** as one for each trial, for all budgets and systems. -/
theorem searchLast_eq (k t m e b n : Nat) (gs : List Con) : searchLast k t m e b n gs =
    ((searchMore k t m n gs).orTrial fun _ => trialEach k e n gs).orTrial fun _ => trialWithin k b n gs := by
  unfold searchLast
  rw [more_trial, with_trial]
  refine Shared.orTrial_congr (Shared.orTrial_congr (Shared.orTrial_congr (Shared.orTrial_congr (scan_shared ..) ?_) ?_) ?_) ?_
  · rw [scan_open]; cases (scan gs k [List.replicate n 0]).trials Con.tries <;> rfl
  · rw [scan_open]
  · unfold trialEach; rw [scan_open]
  · unfold trialWithin; rw [scan_open]

theorem searchLast_found {k t m e b n : Nat} {gs : List Con} {y : List Nat} (h : searchLast k t m e b n gs = .found y) :
    Sol gs y := by
  rw [searchLast_eq] at h
  rcases Shared.orTrial_found h with h | h
  · rcases Shared.orTrial_found h with h | h
    · exact searchMore_found h
    · exact trialEach_found h
  · exact trialWithin_found h

/-- **A refutation is the search's own** (M12, O3): no trial gives one, whatever its budget. -/
theorem searchLast_refuted {k t m e b n : Nat} {gs : List Con} {ss : List Step} :
    searchLast k t m e b n gs = .refuted ss ↔ search gs k [List.replicate n 0] = .refuted ss := by
  rw [searchLast_eq]
  exact (Shared.orTrial_refuted.trans Shared.orTrial_refuted).trans searchMore_refuted

/-- **What step M11 found is still found**, the same numbers. -/
theorem searchLast_of_found {k t m e b n : Nat} {gs : List Con} {y : List Nat} (h : searchMore k t m n gs = .found y) :
    searchLast k t m e b n gs = .found y := by
  rw [searchLast_eq, h]; rfl

/-- The search over a system of `n` unknowns, with the budgets of the library. -/
def searchFrom (n : Nat) (gs : List Con) : Shared := searchLast points trials trials trials trials n gs

/-- Whether some constraint can be shared out at all. -/
def shares (gs : List Con) : Bool := gs.any fun c => (pairs? c.cs).isSome

/-- **The refutation by cases**, where the search finds one. One that is a single leaf is left to the rules for a
clash and a cycle. The trials for numbers are left out, since they never give a refutation (`searchLast_refuted`). -/
def refute? (n : Nat) (gs : List Con) : Option (List Step) :=
  if shares gs then
    match search gs points [List.replicate n 0] with
    | .refuted (.split i second :: ss) => some (.split i second :: ss)
    | _ => none
  else none

theorem refute?_ok {n : Nat} {gs : List Con} {ss : List Step} (h : refute? n gs = some ss) :
    refutes n gs ss = true := by
  unfold refute? at h
  split at h
  · split at h
    · rename_i hs; cases h
      exact search_refuted hs
    · cases h
  · cases h

/-- **Where the finder is exact** (D6): no constraint can be shared out, or the search ended with numbers or with a
tree. A search that ran out, or left a case open, says nothing about what other trees there are. -/
def settled (n : Nat) (gs : List Con) : Bool :=
  !shares gs ||
    match searchFrom n gs with
    | .found x => x.length == n
    | .refuted (.split _ _ :: _) => true
    | _ => false

theorem settled_exact {n : Nat} {gs : List Con} (hn : ∀ c ∈ gs, c.cs.length = n) (h : settled n gs = true)
    (h0 : refute? n gs = none) (ss : List Step) : refutes n gs ss = false := by
  cases hr : refutes n gs ss with
  | false => rfl
  | true =>
    exfalso
    unfold settled at h
    cases hs : shares gs with
    | false =>
      unfold refutes at hr
      split at hr
      · rename_i i second ss
        unfold casesOk at hr
        split at hr
        · rename_i ys hy
          rw [next_split] at hy
          split at hy
          · unfold splitAt? at hy
            split at hy
            · cases hy
            · rename_i c hc
              have := List.any_eq_false.mp hs c (List.mem_of_getElem? hc)
              split at hy
              · cases hp : pairs? c.cs with
                | none => rw [hp] at hy; cases hy
                | some p => exact this (by rw [hp]; rfl)
              · cases hy
          · cases hy
        · cases hr
      · cases hr
    | true =>
      rw [hs] at h
      unfold refute? at h0
      rw [hs, ite_eq_left rfl] at h0
      cases hq : searchFrom n gs with
      | found x =>
        rw [hq] at h
        exact refutes_sound hr (eq_of_beq h) hn (searchLast_found hq)
      | undecided _ _ => rw [hq] at h; cases h
      | refuted st =>
        rw [hq] at h
        rw [searchLast_refuted.mp hq] at h0
        cases st with
        | nil => cases h
        | cons s st =>
          cases s with
          | split i second => exact nomatch (show some (Step.split i second :: st) = none from h0)
          | _ => cases h

/-! ## The guards of a term (M9.2) -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

/-- The search for a term's guards, from zero. -/
def shareOf {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Shared :=
  let s := system (numIx ρ) 0 e
  searchFrom s.1 s.2

/-- The numbers found, outermost binder first: a proposal. -/
def sharedPoint? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (List Nat) :=
  match shareOf ρ e with
  | .found x => some x.reverse
  | _ => none

/-- The check of a tree of cases among a term's guards. -/
def treeCheck {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (ss : List Step) : Bool :=
  let s := system (numIx ρ) 0 e
  refutes s.1 s.2 ss

/-- A tree of cases among a term's guards. -/
def tree? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (List Step) :=
  let s := system (numIx ρ) 0 e
  refute? s.1 s.2

/-- Where `tree?` is exact. -/
def treeSettled {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Bool :=
  let s := system (numIx ρ) 0 e
  settled s.1 s.2

/-- **An accepted tree excludes every value.** -/
theorem treeCheck_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {ss : List Step}
    (h : treeCheck ρ e ss = true) : Cleap.Bridge.AbsRules.Excl ρ e := by
  intro v hv hd
  obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  exact refutes_sound h hl system_length hy

theorem tree?_ok {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {ss : List Step} (h : tree? ρ e = some ss) :
    treeCheck ρ e ss = true := refute?_ok h

theorem tree?_exact {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} (h : treeSettled ρ e = true)
    (h0 : tree? ρ e = none) (ss : List Step) : treeCheck ρ e ss = false :=
  settled_exact system_length h h0 ss

/-! ## With the equation of a requested value (M9.3) -/

/-- **The value's equation as two constraints** (D8), numbered 0: the result is at most the value, and at least.
Only where they are differences; another equation is left to the rules that read it. -/
def valueCons {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : List Con :=
  match equation (numIx ρ) 0 e, v.num? with
  | some (cs, k), some m =>
    if (Cleap.Bridge.Diff.edge? ⟨0, cs, k - m⟩).isSome then [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] else []
  | _, _ => []

/-- A term's guards with the equation of a value beside them. -/
def valueSystem {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Nat × List Con :=
  let s := system (numIx ρ) 0 e
  (s.1, s.2 ++ valueCons ρ e v)

theorem valueSystem_length {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} :
    ∀ g ∈ (valueSystem ρ e v).2, g.cs.length = (valueSystem ρ e v).1 := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact system_length g hg
  · unfold valueCons at hg
    split at hg
    · rename_i cs k m he _
      have hl := equation_length he
      split at hg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hl
        · exact (List.length_map _).trans hl
      · cases hg
    · cases hg

/-- **A term that gives the value gives a solution of the guards and the equation.** -/
theorem valueSystem_sol {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} (hv : Total v)
    (hd : Derives ρ e v) : ∃ y : List Nat, y.length = (valueSystem ρ e v).1 ∧ Sol (valueSystem ρ e v).2 y := by
  unfold valueSystem valueCons
  split
  · rename_i cs k m he hm
    obtain ⟨y, m', h1, h2, h3, h4, h5⟩ := equation_sol (Under.zero ρ) hv hd he
    rw [hm] at h4; cases h4
    refine ⟨y, h1, fun g hg => ?_⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact h2 g hg
    · split at hg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact decide_eq_true (by show dot cs y + (k - m) ≤ 0; omega)
        · exact decide_eq_true (by show dot (cs.map (-·)) y + (m - k) ≤ 0; rw [dot_neg]; omega)
      · cases hg
  · obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
    exact ⟨y, hl, by simpa only [List.append_nil] using hy⟩

/-- The check of a tree of cases among a term's guards and the value's equation, where that is a difference; a tree
of the guards alone is `treeCheck`'s. -/
def valueTreeCheck {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) (ss : List Step) : Bool :=
  !(valueCons ρ e v).isEmpty && refutes (valueSystem ρ e v).1 (valueSystem ρ e v).2 ss

def valueTree? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option (List Step) :=
  if (valueCons ρ e v).isEmpty then none else refute? (valueSystem ρ e v).1 (valueSystem ρ e v).2

def valueTreeSettled {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Bool :=
  (valueCons ρ e v).isEmpty || settled (valueSystem ρ e v).1 (valueSystem ρ e v).2

/-- The numbers that the same search finds, outermost binder first: a proposal of a member, checked elsewhere. -/
def valuePoint? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option (List Nat) :=
  if shares (valueSystem ρ e v).2 || (valueSystem ρ e v).2.any Con.pushesMany then
    match searchFrom (valueSystem ρ e v).1 (valueSystem ρ e v).2 with
    | .found x => some x.reverse
    | _ => none
  else none

/-- **An accepted tree with the value's equation excludes that value**, and says nothing of another. -/
theorem valueTreeCheck_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {ss : List Step}
    (h : valueTreeCheck ρ e v ss = true) (hv : Total v) : ¬ Derives ρ e v := fun hd => by
  obtain ⟨y, hl, hy⟩ := valueSystem_sol hv hd
  exact refutes_sound (Bool.and_eq_true_iff.mp h).2 hl valueSystem_length hy

theorem valueTree?_ok {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {ss : List Step}
    (h : valueTree? ρ e v = some ss) : valueTreeCheck ρ e v ss = true := by
  unfold valueTree? at h
  split at h
  · cases h
  · rename_i hc
    exact Bool.and_eq_true_iff.mpr ⟨by rw [Bool.eq_false_iff.mpr hc]; rfl, refute?_ok h⟩

theorem valueTree?_exact {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c}
    (h : valueTreeSettled ρ e v = true) (h0 : valueTree? ρ e v = none) (ss : List Step) :
    valueTreeCheck ρ e v ss = false := by
  unfold valueTreeSettled at h
  unfold valueTree? at h0
  unfold valueTreeCheck
  cases hc : (valueCons ρ e v).isEmpty with
  | true => rfl
  | false =>
    rw [hc] at h h0
    rw [settled_exact valueSystem_length h h0 ss]; rfl

/-! ## A tree in words -/

/-- One node of a tree as a message shows it, with its depth and the numbers reached there, outermost binder
first; guard 0 is the value's equation. -/
inductive Row where
  | clash (depth guard : Nat) (reached : List Nat)
  | cycle (depth : Nat) (edges : List Edge) (reached : List Nat)
  | split (depth guard lacks ways : Nat) (reached : List Nat)
  deriving DecidableEq, Repr

/-- The nodes of a tree, for a message: read again from the system, as the check reads them. -/
def rows (gs : List Con) : List Step → List (Nat × List Nat) → List Row
  | s :: ss, (d, x) :: xs =>
    let row : List Row := match s, solve (inClass gs) fuel x with
      | .climb, .clash g y => [.clash d g y.reverse]
      | .cycle _ is, _ => [.cycle d (Cleap.Bridge.Diff.walkEdges (edgesAt gs x) is) x.reverse]
      | .split i _, .least y => match gs[i]? with
        | some c => [.split d c.guard (dot c.cs y + c.k).toNat (((s.next gs x).getD []).length) y.reverse]
        | none => []
      | _, _ => []
    row ++ rows gs ss (((s.next gs x).getD []).map (d + 1, ·) ++ xs)
  | _, _ => []

end Cleap.Bridge.LeastPoint
