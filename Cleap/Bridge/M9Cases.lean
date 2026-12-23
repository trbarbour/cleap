import Cleap.Bridge.M8Split
import Cleap.Bridge.M10Edges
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
* `trial`, `searchFrom` (step M10.2): where the finder is left open by a guard with too many ways, some of them are
  tried for a witness. `searchWith_refuted`: a refutation never comes from there.
* `settled`: where the finder is exact, so that no certificate exists that it doesn't find.
-/

namespace Cleap.Bridge.LeastPoint

open Cleap.Bridge.Diff (Edge edges cycleOk cycleOf? cycle_refutes edges_hold num lowered lowered_hold)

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

/-- The edges of a system at a point: its differences, the bounds reached, and the other guards with those bounds put for
the unknowns that aren't at an end (step M10.1). The bounds are the point's own, where this case began: none that the
climb from it reached, which could rest on the guard itself, and none of another case (doc/TASK-M10.md D7). -/
def edgesAt (gs : List Con) (x : List Nat) : List Edge := edges x.length gs ++ boundEdges 0 x ++ lowered gs x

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

theorem le_length : ∀ {xs ys : List Nat}, LE xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (le_length h)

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
        · exact edges_hold hn hy e he
        · exact boundEdges_hold (fun j => by rw [Nat.zero_add]; exact le_at0 hl j) e he
      · exact lowered_hold hn hy hl (le_length hl) e he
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

/-- **Which of `n` ways are tried** where they are too many (step M10.2, D4), at most 64: in turn one from the first, one
from the last, and one of those spread evenly between, where there are any. Only the places are listed, not the ways. -/
def tries (n : Nat) : List Nat :=
  if n ≤ wide then List.range n else
    (List.range 21).flatMap (fun i => [i, n - 1 - i, 21 + i * (n - 43) / 21]) ++ [n - 22]

/-- **The trial of a constraint with too many ways**: the points of those ways, by the unknown that has fewer. Nothing for
a constraint that can't be shared out at all. -/
def Con.tries (c : Con) (y : List Nat) : List (List Nat) :=
  match pairs? c.cs with
  | none => []
  | some p =>
    let s := dot c.cs y + c.k
    let q := if ways s p.2.2 < ways s p.1.2 then (p.2, p.1) else p
    (LeastPoint.tries (ways s q.1.2)).map (shareAt s y q)

/-- **What a point is**: numbers that every constraint accepts, a node of the tree with the points it leaves, or a
case left open, with some points above it to try for a witness. Those cover nothing, so nothing is concluded from
them. -/
inductive Look where
  | found (x : List Nat)
  | step (s : Step) (next : List (List Nat))
  | stuck (why : Open) (trial : List (List Nat))

def look (gs : List Con) (x : List Nat) : Look :=
  match solve (inClass gs) fuel x with
  | .clash _ _ => .step .climb []
  | .climbing => match cycleOf? (edgesAt gs x) x.length with
    | some p => .step (.cycle p.1 p.2) []
    | none => .stuck (.climbing x) []
  | .least y => match fails? y gs 0 with
    | none => .found y
    | some (i, c) =>
      match (pairs? c.cs).bind fun p => order? (dot c.cs y + c.k) p.1.2 p.2.2 with
      | none => .stuck (c.why y) (c.tries y)
      | some second => match splitAt? gs y i second with
        | some ys => .step (.split i second) ys
        | none => .stuck (c.why y) []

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
      rw [next_cycle, ite_eq_left (Cleap.Bridge.Diff.cycleOf?_ok hp)]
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

/-! ### The trial (step M10.2) -/

/-- What a search leaves open: the trial of each constraint with too many ways, and the points it had no budget for. -/
def leftOpen (gs : List Con) : Nat → List (List Nat) → List (List (List Nat)) × List (List Nat)
  | _, [] => ([], [])
  | 0, xs => ([], xs)
  | k + 1, x :: xs => match look gs x with
    | .found _ => ([], [])
    | .step _ ys => leftOpen gs k (ys ++ xs)
    | .stuck _ ts =>
      let r := leftOpen gs k xs
      (if ts.isEmpty then r.1 else ts :: r.1, r.2)

/-- **The trial** (D5, D6): the lists take turns, one point each, with a budget of its own. The cases of a point go in
front of its own list, and a trial met on the way becomes a list of its own. **It gives numbers or nothing**: nothing
says only that none were found. -/
def trial (gs : List Con) : Nat → List (List (List Nat)) → Option (List Nat)
  | 0, _ | _, [] => none
  | k + 1, [] :: q => trial gs k q
  | k + 1, (x :: xs) :: q => match look gs x with
    | .found y => some y
    | .step _ ys => trial gs k (q ++ [ys ++ xs])
    | .stuck _ ts => trial gs k (q ++ [xs, ts])

theorem trial_found {gs : List Con} {k : Nat} {q : List (List (List Nat))} {y : List Nat} :
    trial gs k q = some y → Sol gs y := by
  fun_induction trial gs k q with
  | case1 | case2 => exact nofun
  | case4 _ _ _ _ _ hx => intro h; cases h; exact look_found hx
  | case3 _ _ ih | case5 _ _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih => exact ih

/-- The turns of a trial. -/
def trials : Nat := 200

/-- **The search over a system of `n` unknowns, from zero**, with its two budgets: `k` points for a witness or a
refutation; then, only where that is undecided and some constraint had too many ways, `t` turns of the trial. So the
trial takes nothing from the search, and changes no answer of it. -/
def searchWith (k t n : Nat) (gs : List Con) : Shared :=
  match search gs k [List.replicate n 0] with
  | .undecided w l => match leftOpen gs k [List.replicate n 0] with
    | ([], _) => .undecided w l
    | (ws, xs) => match trial gs t (ws ++ [xs]) with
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

/-- The search over a system of `n` unknowns, with the budgets of the library. -/
def searchFrom (n : Nat) (gs : List Con) : Shared := searchWith points trials n gs

/-- Whether some constraint can be shared out at all. -/
def shares (gs : List Con) : Bool := gs.any fun c => (pairs? c.cs).isSome

/-- **The refutation by cases**, where the search finds one. One that is a single leaf is left to the rules for a
clash and a cycle. -/
def refute? (n : Nat) (gs : List Con) : Option (List Step) :=
  if shares gs then
    match searchFrom n gs with
    | .refuted (.split i second :: ss) => some (.split i second :: ss)
    | _ => none
  else none

theorem refute?_ok {n : Nat} {gs : List Con} {ss : List Step} (h : refute? n gs = some ss) :
    refutes n gs ss = true := by
  unfold refute? at h
  split at h
  · split at h
    · rename_i hs; cases h
      exact search_refuted (searchWith_refuted.mp hs)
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
        exact refutes_sound hr (eq_of_beq h) hn (searchWith_found hq)
      | undecided _ _ => rw [hq] at h; cases h
      | refuted st =>
        rw [hq] at h h0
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
  if shares (valueSystem ρ e v).2 then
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
