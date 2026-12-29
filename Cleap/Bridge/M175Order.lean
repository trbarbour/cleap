import Cleap.Bridge.M155Again
import Cleap.Bridge.M175Round

/-!
# Cleap.Bridge.M175Order: easy facts are divided first (step M175, an experiment)

doc/TASK-LEAN-AFTER-1314.md M175; doc/reports/REPORT-M175.md. With 1,024 bits for the sums of the rounds, the divisions of one long guard can use up the trials or fill the places before a short guard has its
turn. So here each round divides the easy facts first.

* `findBy`: step M92's finder with an order of the divisions. `findBy_id`: in the order of the facts it is that finder.
* `firstBy_ends`, `laterBy_ends`: step M175's condition on the guards alone, for each half and each order.
* `firstOf`: some facts first. `easy`: the rows whose divisions all fit into the trials, with short sums.
* `first_reserved`: **what both budgets reach for an easy fact with short sums, they still reach with long ones**, if easy facts come first. So no other fact can use a trial or a place that the
  condition counts on.
* `first_kept`: for the first half: if the condition promises a contradiction with short sums, it does so with long sums too. **It speaks of contradictions that the first divisions show, and of no point**:
  `Cleap/Tests/M175Tests.lean` has a point that this order loses.
* `after`: the command's search first, and this order with long sums only without an answer. `after_keeps`: nothing is lost, by construction.

**Nothing here is trusted**: every answer brings its evidence, as in step M92. No rule, table or command reads this module.
-/

namespace Cleap.Bridge.M175Order

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M41Pair (directions)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M83Sums (cutBits)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M175Cut
open Cleap.Bridge.M175Place
open Cleap.Bridge.M175Round

abbrev Order := List (Src × Row) → List (Src × Row)

/-! ## The finder with an order -/

section Finder

variable {ν μ : Type} (ord : Order) (n : Nat) (gs : List Con) (lim : Limits) (w : Notes ν μ) (s : ν) (e : μ)

def firstBy : Part n gs M30Bound.State ν μ :=
  let E := M83Sums.firstHalf n gs lim.facts lim.early
  let x := roundsBy E n gs lim.caps.inner w ord lim.rounds lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, s, e⟩
  ⟨x.told E lim.caps, x⟩

def laterBy (a : Part n gs M30Bound.State ν μ) : Part n gs M51Retire.State ν μ :=
  let E := M83Sums.secondHalf n gs lim.toLimits lim.early
  let used := lim.pivots - a.ending.pivots
  let x := roundsBy E n gs lim.caps.inner w ord lim.rounds (lim.pivots - used) (lim.second.getD a.ending.divisors) none
    ⟨{ st := M51Retire.initial gs }, a.ending.last.tables, a.ending.last.events⟩
  ⟨x.told E lim.caps, x⟩

/-- **Step M92's finder with another order of the divisions.** -/
def findBy : Result n gs ν μ :=
  let a := firstBy ord n gs lim w s e
  if a.told.answers then ⟨one a, a, none⟩
  else
    let b := laterBy ord n gs lim w a
    ⟨two a b, a, some b⟩

theorem firstBy_id : firstBy id n gs lim w s e = firstPart n gs lim w s e := by unfold firstBy firstPart; dsimp only; rw [roundsBy_id]

theorem laterBy_id (a : Part n gs M30Bound.State ν μ) : laterBy id n gs lim w a = laterPart n gs lim w a := by unfold laterBy laterPart; dsimp only; rw [roundsBy_id]

theorem findBy_id : findBy id n gs lim w s e = M92Joint.find n gs lim w s e := by unfold findBy M92Joint.find; dsimp only; rw [firstBy_id, laterBy_id]

/-- Without notes. -/
def runBy : Result n gs Unit Unit := findBy ord n gs lim .none () ()

end Finder

/-! ## The condition on the guards alone -/

section Halves

variable {ν μ : Type} {ord : Order} (hord : ∀ fs, ∀ x ∈ ord fs, x ∈ fs) {n : Nat} {gs : List Con} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ} {k : Nat} {ds : List (Nat × Nat)}

/-- The guards as facts. -/
abbrev guards (gs : List Con) : List (Src × Row) := (M46Allow.initial gs).facts

/-- The guards and their divisions `ds` have no common solution, not even in fractions. -/
def Shows (gs : List Con) (fs : List (Src × Row)) (ds : List (Nat × Nat)) : Prop := Against ((guards gs).map (·.2) ++ ds.map (divided fs))

include hord

/-- **The first half**: one place is kept for the bound of each unknown. -/
theorem firstBy_ends (hn : ∀ c ∈ gs, c.cs.length = n) (hk : lim.rounds = k + 2)
    (hr : ∀ p ∈ ds, reserved lim.caps.rounds lim.divisors (lim.facts - gs.length - n) (guards gs) (ord (guards gs)) p = true) (ag : Shows gs (ord (guards gs)) ds) :
    (∃ x, arrive (M83Sums.firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w (k + 1) lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, s, e⟩ = .error x) ∨
      Way.shown (firstBy ord n gs lim w s e).ending.way := by
  have h : (M46Allow.initial gs).facts.length = gs.length := by unfold M46Allow.initial; rw [List.length_map, List.length_zipIdx]
  have := first_ends (c := lim.caps.inner) (w := w) (k := k) (fuel := lim.pivots) (allow := lim.divisors) (left := none) (a := ⟨{ st := M46Allow.initial gs }, s, e⟩)
    (first_shelf (n := n) (gs := gs) lim.facts lim.early) hord ⟨M97Rounds.initial_told hn, M162Found.initial_cover gs⟩ (ds := ds)
    (by intro p hp; have := hr p hp; rw [← h] at this; exact this) ag
  rw [← hk] at this; exact this

/-- **The second half too.** Its trials are those that the first half left, and it keeps a place also for each sum or difference of two unknowns. -/
theorem laterBy_ends (hn : ∀ c ∈ gs, c.cs.length = n) (hk : lim.rounds = k + 2) (he : lim.evict = false) (hc : lim.early ≠ .copied) (a : Part n gs M30Bound.State ν μ)
    (hr : ∀ p ∈ ds, reserved lim.caps.rounds (lim.second.getD a.ending.divisors) (left lim.toLimits (M51Retire.initial gs) - (n + (directions {} n).length)) (guards gs) (ord (guards gs)) p = true)
    (ag : Shows gs (ord (guards gs)) ds) :
    (∃ x, arrive (M83Sums.secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w (k + 1) (lim.pivots - (lim.pivots - a.ending.pivots)) (lim.second.getD a.ending.divisors) none
      ⟨{ st := M51Retire.initial gs }, a.ending.last.tables, a.ending.last.events⟩ = .error x) ∨ Way.shown (laterBy ord n gs lim w a).ending.way := by
  have h : M162Found.seen (M51Retire.initial gs) = M46Allow.initial gs := by
    unfold M162Found.seen M51Retire.initial M46Allow.initial; dsimp only; rw [List.map_map]; rfl
  have h' : (M83Sums.secondHalf n gs lim.toLimits lim.early).facts (M51Retire.initial gs) = guards gs := congrArg (·.facts) h
  have := first_ends (c := lim.caps.inner) (w := w) (k := k) (fuel := lim.pivots - (lim.pivots - a.ending.pivots)) (allow := lim.second.getD a.ending.divisors) (left := none)
    (a := ⟨{ st := M51Retire.initial gs }, a.ending.last.tables, a.ending.last.events⟩)
    (later_shelf (n := n) (gs := gs) (lim := lim.toLimits) he lim.early hc hn) hord (by rw [h]; exact ⟨M97Rounds.initial_told hn, M162Found.initial_cover gs⟩) (ds := ds)
    (by dsimp only; rw [h']; exact hr) (by dsimp only; rw [h']; exact ag)
  rw [← hk] at this; exact this

end Halves

/-! ## Some facts first -/

/-- **The facts whose row has `p`, then the others**, each group in its old order. -/
def firstOf (p : Row → Bool) : Order := fun fs => fs.filter (p ·.2) ++ fs.filter (! p ·.2)

theorem firstOf_mem (p : Row → Bool) (fs : List (Src × Row)) : ∀ x ∈ firstOf p fs, x ∈ fs := fun _ h =>
  (List.mem_append.mp h).elim (fun h => (List.mem_filter.mp h).1) fun h => (List.mem_filter.mp h).1

/-- It leaves no fact out, and takes none twice. -/
theorem firstOf_perm (p : Row → Bool) (fs : List (Src × Row)) : (firstOf p fs).Perm fs := List.filter_append_perm ..

/-- **An easy row**: all its divisions fit into the trials of one search, and their sums into `lo` bits. -/
def easy (lo trials : Nat) (r : Row) : Bool := decide (cutBits r ≤ lo) && decide (largest r ≤ trials)

theorem easy_short {lo trials : Nat} {r : Row} (h : easy lo trials r = true) : cutBits r ≤ lo := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem sum_filter (f : Src × Row → Nat) (p : Src × Row → Bool) : ∀ fs : List (Src × Row), ((fs.filter p).map f).sum ≤ (fs.map f).sum
  | [] => Nat.le_refl 0
  | x :: fs => by
    have ih := sum_filter f p fs
    rw [List.map_cons, List.sum_cons]
    cases h : p x with
    | true => rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons]; omega
    | false => rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]; omega

variable {lo hi allow m : Nat} {now : List (Src × Row)}

/-- For a short row the longer limit counts the same places. -/
theorem takesFrom_short (hl : lo ≤ hi) {r : Row} (hr : cutBits r ≤ lo) : ∀ todo d, takesFrom hi now r todo d = takesFrom lo now r todo d
  | 0, _ => rfl
  | todo + 1, d => by
    unfold takesFrom counts
    rw [takesFrom_short hl hr todo, decide_eq_true hr, decide_eq_true (Nat.le_trans hr hl)]

theorem takes_short (hl : lo ≤ hi) {p : Row → Bool} (hp : ∀ r, p r = true → cutBits r ≤ lo) (fs : List (Src × Row)) : takes hi now (fs.filter (p ·.2)) = takes lo now (fs.filter (p ·.2)) := by
  unfold takes
  refine congrArg _ (List.map_congr_left fun x hx => ?_)
  exact takesFrom_short hl (hp _ (List.mem_filter.mp hx).2) _ _

/-- What is reserved with short sums is reserved with long ones, if all facts before it are short. -/
theorem reserved_more (hl : lo ≤ hi) {fs : List (Src × Row)} {i d : Nat} (hs : ∀ x ∈ fs.take i, cutBits x.2 ≤ lo) (h : reserved lo allow m now fs (i, d) = true) : reserved hi allow m now fs (i, d) = true := by
  unfold reserved at h ⊢
  dsimp only at h ⊢
  cases e : fs[i]? with
  | none => rw [e] at h; cases h
  | some x =>
    rw [e] at h
    have f := fits_iff.mp h
    refine fits_iff.mpr ⟨f.least, f.most, Nat.le_trans f.short hl, f.tried, ?_⟩
    rw [takesFrom_short hl f.short, show takes hi now (fs.take i) = takes lo now (fs.take i) from congrArg _ (List.map_congr_left fun x hx => takesFrom_short hl (hs x hx) _ _)]
    exact f.placed

/-- Every division of the list is one of a fact with `p`. -/
def Of (p : Row → Bool) (fs : List (Src × Row)) (ds : List (Nat × Nat)) : Prop := ∀ q ∈ ds, ∀ x ∈ fs[q.1]?, p x.2 = true

instance {p : Row → Bool} {fs : List (Src × Row)} {ds : List (Nat × Nat)} : Decidable (Of p fs ds) := inferInstanceAs (Decidable (∀ q ∈ ds, ∀ x ∈ fs[q.1]?, p x.2 = true))

/-- **What both budgets reach with short sums, for a fact with `p`, they reach with long sums if those facts come first.** The fact `i` stands at another place then. -/
theorem first_reserved (hl : lo ≤ hi) {p : Row → Bool} (hp : ∀ r, p r = true → cutBits r ≤ lo) {fs : List (Src × Row)} {i d : Nat} (hx : ∀ x ∈ fs[i]?, p x.2 = true)
    (h : reserved lo allow m now fs (i, d) = true) :
    ∃ j, reserved hi allow m now (firstOf p fs) (j, d) = true ∧ divided (firstOf p fs) (j, d) = divided fs (i, d) := by
  unfold reserved at h
  dsimp only at h
  cases e : fs[i]? with
  | none => rw [e] at h; cases h
  | some x =>
    rw [e] at h
    have hx := hx x e
    have f := fits_iff.mp h
    obtain ⟨hi', e'⟩ := List.getElem?_eq_some_iff.mp e
    have split : firstOf p fs = (fs.take i).filter (p ·.2) ++ x :: ((fs.drop (i + 1)).filter (p ·.2) ++ fs.filter (! p ·.2)) := by
      show fs.filter (p ·.2) ++ _ = _
      conv => lhs; arg 1; rw [← List.take_append_drop i fs, ← List.getElem_cons_drop hi', e']
      rw [List.filter_append, List.filter_cons_of_pos (p := fun x : Src × Row => p x.2) hx, List.append_assoc]; rfl
    have at' : (firstOf p fs)[((fs.take i).filter (p ·.2)).length]? = some x := by
      rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have take : (firstOf p fs).take ((fs.take i).filter (p ·.2)).length = (fs.take i).filter (p ·.2) := by rw [split]; exact List.take_left
    refine ⟨((fs.take i).filter (p ·.2)).length, ?_, ?_⟩
    · unfold reserved
      dsimp only
      rw [at', take]
      refine fits_iff.mpr ⟨f.least, f.most, Nat.le_trans f.short hl, ?_, ?_⟩
      · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (sum_filter (fun x => largest x.2 - 1) _ _) _) f.tried
      · rw [takes_short hl hp, takesFrom_short hl f.short]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (sum_filter (fun x => takesFrom lo now x.2 (largest x.2 - 1) 2) _ _) _) f.placed
    · unfold divided; dsimp only; rw [at', e]

/-- All of them, in the order that they had. -/
theorem all_reserved (hl : lo ≤ hi) {p : Row → Bool} (hp : ∀ r, p r = true → cutBits r ≤ lo) {fs : List (Src × Row)} : ∀ {ds : List (Nat × Nat)}, Of p fs ds → (∀ q ∈ ds, reserved lo allow m now fs q = true) →
    ∃ ds' : List (Nat × Nat), (∀ q ∈ ds', reserved hi allow m now (firstOf p fs) q = true) ∧ ds'.map (divided (firstOf p fs)) = ds.map (divided fs)
  | [], _, _ => ⟨[], nofun, rfl⟩
  | (i, d) :: ds, hx, h => by
    obtain ⟨j, h1, h2⟩ := first_reserved hl hp (hx (i, d) (.head _)) (h (i, d) (.head _))
    obtain ⟨ds', h3, h4⟩ := all_reserved hl hp (fun q hq => hx q (.tail _ hq)) fun q hq => h q (.tail _ hq)
    exact ⟨(j, d) :: ds', fun q hq => by cases hq with | head => exact h1 | tail _ hq => exact h3 q hq, by rw [List.map_cons, List.map_cons, h2, h4]⟩

/-- **A contradiction that the condition promises with short sums, it promises with long ones too**, if the facts whose divisions show it come first. -/
theorem first_kept {ν μ : Type} {n : Nat} {gs : List Con} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ} {k : Nat} {ds : List (Nat × Nat)} (hl : lo ≤ lim.caps.rounds) {p : Row → Bool}
    (hp : ∀ r, p r = true → cutBits r ≤ lo) (hn : ∀ c ∈ gs, c.cs.length = n) (hk : lim.rounds = k + 2) (hx : Of p (guards gs) ds)
    (hr : ∀ q ∈ ds, reserved lo lim.divisors (lim.facts - gs.length - n) (guards gs) (guards gs) q = true) (ag : Shows gs (guards gs) ds) :
    (∃ x, arrive (M83Sums.firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w (k + 1) lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, s, e⟩ = .error x) ∨
      Way.shown (firstBy (firstOf p) n gs lim w s e).ending.way := by
  obtain ⟨ds', h1, h2⟩ := all_reserved hl hp hx hr
  exact firstBy_ends (firstOf_mem p) hn hk h1 (by unfold Shows; rw [h2]; exact ag)

/-! ## The command's search first -/

/-- What came of it. -/
structure Both (n : Nat) (gs : List Con) where
  usual : Result n gs Unit Unit
  /-- The search with the other order, if it ran. -/
  more : Option (Result n gs Unit Unit)

def Both.result {n : Nat} {gs : List Con} (b : Both n gs) : Result n gs Unit Unit := b.more.getD b.usual

/-- **The command's search, and only without an answer the one with another order**, with `hi` bits for the sums of its rounds. -/
def after (n : Nat) (gs : List Con) (lim : Limits) (ord : Order) (hi : Nat) : Both n gs :=
  let x := M113Look.run n gs lim
  ⟨x, if x.found.answers then none else some (runBy ord n gs (M145Equal.wider lim hi lim.caps.final))⟩

/-- **No answer is lost**: where the command's search has one, the reply is the same. -/
theorem after_keeps {n : Nat} {gs : List Con} {lim : Limits} {ord : Order} {hi : Nat} (h : (M113Look.run n gs lim).found.answers = true) : (after n gs lim ord hi).result = M113Look.run n gs lim := by
  unfold after Both.result
  dsimp only
  rw [ite_eq_left h]; rfl

end Cleap.Bridge.M175Order
