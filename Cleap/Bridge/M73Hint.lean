import Cleap.Bridge.M61Partial

/-!
# Cleap.Bridge.M73Hint: which unknown to take out and which remainder to try, from a point that fails (step M73, an experiment)

doc/TASK-LEAN-AFTER-726.md M73; doc/reports/REPORT-M73.md. Step M61 fixes the remainder of one unknown at a time, for a hidden unknown that is given, and
visits the remainders in the order `0, …, d - 1`. Here a point that satisfies the rows and fails a condition says where to look first. **It is a hint and no
evidence.** No rule and no table reads this module.

* `Hint`: such a point, with the check of both. `no_lift`: no hidden number completes it.
* `Order`: in which order the children are visited. `Rank`: in which order the hidden unknowns are tried. **Both are any functions**, and a wrong one can only cost
  work or the answer.
* `Good`: a tree with the proof that step M61's check accepts it. `kidsUp`: the children, put in the order `0, …, d - 1` whatever the order of the visits was, and
  only where none is missing.
* `solve`: all hidden unknowns under one limit. A look that leads nowhere is counted too.
* `Answer.unsolvable`, `Answer.solvable`: what the answers say of the original rows. `solve_excl`, `solve_result`: of the original term.
-/

namespace Cleap.Bridge.M73Hint

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop Reply
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M61Partial hiding explore search solve State End Why Halt Cover Reply Stop

/-! ## Hints -/

def isRow : Need → Bool
  | .row _ => true
  | .parity .. => false

/-- **A point that satisfies the rows and not all conditions.** Nothing follows from it for other points. -/
structure Hint (d n : Nat) (qs : List Need) where
  y : List Nat
  length : y.length = n
  rows : AllHold d (qs.filter isRow) y
  fails : ¬ AllHold d qs y

/-- **No hidden number completes the point.** -/
theorem no_lift {n i : Nat} {rows : List Row} {l : Left} (hl : takeOutAny n i rows = .ok l) (h : Hint l.magnitude (n - 1) l.needs) :
    ¬ ∃ t, Holds rows (insertAt i t h.y) := fun ht => h.fails ((takeOutAny_iff hl _).mpr ht)

/-! ## One class -/

/-- What the finder says of a class. An exclusion and a point come with their proofs. -/
inductive Seen (d n : Nat) (qs : List Need) (κ : Class) where
  | excluded (D : Derivation) (ok : M23Round.check n (partRows d κ qs) D = none)
  | point (y : List Nat) (length : y.length = n) (holds : AllHold d qs y)
  | hint (h : Hint d n qs)
  | nothing

/-- What was done, in all classes of all hidden unknowns. It is no evidence. -/
abbrev State : Type := Work

/-- **One look at a class**: one more class, and the steps of the finder. A class with a coefficient above the limit isn't given to the finder. -/
def look (lim : Limits) (d n : Nat) (qs : List Need) (κ : Class) (s : State) : Seen d n qs κ × State :=
  let gs := partRows d κ qs
  if lim.size < largest gs then (.nothing, ⟨s.classes + 1, s.pivots⟩)
  else
    let (r, w) := M30Bound.find { lim.one with pivots := min lim.one.pivots (lim.work - s.pivots) } n gs
    (match r with
    | .excluded D ok => .excluded D ok
    | .stopped _ => .nothing
    | .point z .. =>
      let y := unsqueeze d κ z
      if hl : y.length = n then
        if h : AllHold d qs y then .point y hl h
        else if hr : AllHold d (qs.filter isRow) y then .hint ⟨y, hl, hr, h⟩ else .nothing
      else .nothing, ⟨s.classes + 1, s.pivots + w.pivots⟩)

/-! ## Trees that are accepted -/

/-- **A tree for a class, with its acceptance.** The check is step M61's and knows nothing of the search. -/
def Good (d n : Nat) (qs : List Need) (κ : Class) : Type := { t : Tree // checkTree d n qs κ t = none }

/-- The trees that were found, each with its remainder, in the order of the visits. -/
abbrev Kin (d n : Nat) (qs : List Need) (κ : Class) (i : Nat) : Type := List ((c : Nat) × Good d n qs (Class.fix κ i c))

def pick {d n : Nat} {qs : List Need} {κ : Class} {i : Nat} (c : Nat) : Kin d n qs κ i → Option (Good d n qs (Class.fix κ i c))
  | [] => none
  | ⟨b, t⟩ :: rest => if h : b = c then some (h ▸ t) else pick c rest

/-- **The children in the order of step M61**, for the `k` remainders from `c` on. If one is missing, there are none. -/
def kidsUp {d n : Nat} {qs : List Need} {κ : Class} {i : Nat} (kin : Kin d n qs κ i) : (k c : Nat) → c + k = d → Option { ks : Kids // checkKids d n qs κ i c ks = none }
  | 0, c, h => some ⟨.nil, by rw [checkKids, ite_eq_right (by omega)]⟩
  | k + 1, c, h => match pick c kin, kidsUp kin k (c + 1) (by omega) with
    | some t, some ks => some ⟨.cons c t.1 ks.1, by rw [checkKids, ite_eq_left (by omega), ite_eq_left rfl, t.2]; exact ks.2⟩
    | _, _ => none

/-- A branching, where the unknown is open and no child is missing. -/
def join {d n : Nat} {qs : List Need} {κ : Class} (i : Nat) (kin : Kin d n qs κ i) : Option (Good d n qs κ) :=
  if h : κ[i]? = some none then (kidsUp kin d 0 (Nat.zero_add d)).map fun ks => ⟨.branch i ks.1, by rw [checkTree, ite_eq_left h]; exact ks.2⟩ else none

/-! ## Advice -/

/-- **The order in which the remainders of the unknown `i` are visited**, from the point that failed, if there is one. Any list: a remainder that isn't in it is never
visited, and then there is no exclusion. -/
abbrev Order : Type := (d : Nat) → (qs : List Need) → (point : Option (List Nat)) → (i : Nat) → List Nat

def insert (key : Nat → Nat) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insert key x ys

/-- Sorted by a key. Equal ones stay in their order. -/
def sorted (key : Nat → Nat) (xs : List Nat) : List Nat := xs.foldr (insert key) []

/-- Step M61's. -/
def upwards : Order := fun d _ _ _ => List.range d

/-- The remainder of the point first, and then its neighbours, around the circle. -/
def near : Order := fun d _ point i => match point with
  | none => List.range d
  | some y => let c := at0 y i % d; sorted (fun r => min ((r + d - c) % d) ((c + d - r) % d)) (List.range d)

/-- The number of needs that fail at a point. -/
def failing (d : Nat) (qs : List Need) (y : List Nat) : Nat := qs.countP fun q => !decide (q.Holds d y)

/-- The point is moved to each remainder, and the one with the fewest needs that fail comes first. -/
def moved : Order := fun d qs point i => match point with
  | none => List.range d
  | some y => sorted (fun r => failing d qs (y.set i (d * (at0 y i / d) + r))) (List.range d)

/-! ## The search for one hidden unknown -/

/-- **Why there is no answer.** None of these says anything about the rows. -/
inductive Halt where
  | classes
  | work
  /-- Not every class has an exclusion, and none gave a point. -/
  | open
  deriving DecidableEq, Repr

inductive End (d n : Nat) (qs : List Need) where
  | point (y : List Nat) (length : y.length = n) (holds : AllHold d qs y)
  | halt (why : Halt)

/-- The children one after another. A point or a limit ends it. -/
def visit {ε : Type} {d n : Nat} {qs : List Need} {κ : Class} {i : Nat} (f : (c : Nat) → State → Except ε (Option (Good d n qs (Class.fix κ i c)) × State)) :
    List Nat → Kin d n qs κ i → State → Except ε (Kin d n qs κ i × State)
  | [], kin, s => .ok (kin, s)
  | c :: cs, kin, s => match f c s with
    | .error e => .error e
    | .ok (none, s) => visit f cs kin s
    | .ok (some t, s) => visit f cs (⟨c, t⟩ :: kin) s

/-- What is done after a look at a class. `deeper` searches the class with one more remainder fixed, if there may be one. -/
def act (order : Order) {d n : Nat} {qs : List Need} {κ : Class}
    (deeper : Option ((i c : Nat) → State → Except (End d n qs × State) (Option (Good d n qs (Class.fix κ i c)) × State))) (seen : Seen d n qs κ) (s : State) :
    Except (End d n qs × State) (Option (Good d n qs κ) × State) :=
  let split (point : Option (List Nat)) := match deeper, next d κ qs point with
    | some f, some i => match visit (f i) (order d qs point i) [] s with
      | .error e => .error e
      | .ok (kin, s) => .ok (join i kin, s)
    | _, _ => .ok (none, s)
  match seen with
  | .excluded D ok => .ok (some ⟨.leaf D, by rw [checkTree, ok]; rfl⟩, s)
  | .point y hl hy => .error (.point y hl hy, s)
  | .hint h => split (some h.y)
  | .nothing => split none

/-- The limits, before one more class. -/
def over (lim : Limits) (s : State) : Option Halt := if lim.classes ≤ s.classes then some .classes else if lim.work ≤ s.pivots then some .work else none

/-- **The search in a class**, with at most `fuel` more remainders to fix. -/
def explore (lim : Limits) (order : Order) (d n : Nat) (qs : List Need) : (fuel : Nat) → (κ : Class) → State → Except (End d n qs × State) (Option (Good d n qs κ) × State)
  | 0, κ, s => match over lim s with
    | some why => .error (.halt why, s)
    | none => let (seen, s) := look lim d n qs κ s; act order none seen s
  | fuel + 1, κ, s => match over lim s with
    | some why => .error (.halt why, s)
    | none => let (seen, s) := look lim d n qs κ s; act order (some fun i c => explore lim order d n qs fuel (Class.fix κ i c)) seen s

/-! ## All hidden unknowns under one limit -/

/-- A hidden unknown that was taken out, with what step M44 leaves. -/
structure Column (n : Nat) (rows : List Row) where
  at_ : Nat
  left : Left
  ok : takeOutAny n at_ rows = .ok left

/-- The class where nothing is fixed. -/
abbrev top (n : Nat) : Class := List.replicate (n - 1) none

/-- The look at the class where nothing is fixed. -/
abbrev Column.Seen {n : Nat} {rows : List Row} (c : Column n rows) : Type := M73Hint.Seen c.left.magnitude (n - 1) c.left.needs (top n)

/-- **The answers.** A point is one of the original rows. An exclusion has a tree that step M61's check accepts. -/
inductive Answer (n : Nat) (rows : List Row) where
  | point (y : List Nat) (length : y.length = n) (holds : Holds rows y)
  | excluded (c : Column n rows) (t : Tree) (ok : check c.left.magnitude (n - 1) c.left.needs t = none)
  /-- For the hidden unknowns that were tried, in this order. -/
  | stopped (whys : List (Nat × Halt))

variable {n : Nat} {rows : List Row}

theorem magnitude_ne (c : Column n rows) : c.left.magnitude ≠ 0 := by
  rw [(takeOutAny_ok c.ok).1]; exact Nat.ne_of_gt (common_pos c.at_ rows)

/-- The hidden number put back. -/
def Column.point (c : Column n rows) (y : List Nat) (hl : y.length = n - 1) (hy : c.left.Holds y) : Answer n rows :=
  .point (insertAt c.at_ (c.left.witness y) y) (by have := (takeOutAny_ok c.ok).2.1; rw [length_insertAt (by omega)]; omega) (takeOutAny_witness c.ok hy).1

/-- **One hidden unknown**, from the look at the class where nothing is fixed. An answer, or why there is none. -/
def Column.go (lim : Limits) (order : Order) (c : Column n rows) (seen : c.Seen) (s : State) : (Answer n rows ⊕ Halt) × State :=
  match act order (some fun i b => explore lim order c.left.magnitude (n - 1) c.left.needs (n - 2) (Class.fix (top n) i b)) seen s with
  | .error (.point y hl hy, s) => (.inl (c.point y hl hy), s)
  | .error (.halt why, s) => (.inr why, s)
  | .ok (some t, s) => (.inl (.excluded c t.1 (by unfold check; rw [ite_eq_right (magnitude_ne c)]; exact t.2)), s)
  | .ok (none, s) => (.inr .open, s)

/-- **The order in which the hidden unknowns are tried**: the smallest score first. With `probe` each of them gets one look first, and the score can use the point
that failed. Any function. -/
structure Rank where
  probe : Bool
  score : (d n : Nat) → (qs : List Need) → (point : Option (List Nat)) → Nat

/-- As they are given. -/
def written : Rank := ⟨false, fun _ _ _ _ => 0⟩

/-- The smallest magnitude first: a branching has as many children. -/
def smallest : Rank := ⟨false, fun d _ _ _ => d⟩

/-- One look at each, and then as they are given. Beside `nearest` this shows what the looks do and what the score does. -/
def looked : Rank := ⟨true, fun _ _ _ _ => 0⟩

/-- **From the point that failed**: how many classes the condition that is nearest to an exact row can need, among those that fail. Without a point, as many as if
each remainder mattered. -/
def nearest : Rank := ⟨true, fun d n qs point => match point with
  | some y => d ^ (shortest ((qs.filter fun (q : Need) => !decide (q.Holds d y)).map (due d (List.replicate n none)))).length
  | none => d ^ n⟩

/-- A hidden unknown, and what was seen if there was a look. -/
abbrev Tried (n : Nat) (rows : List Row) : Type := (c : Column n rows) × Option c.Seen

def Seen.at? {d n : Nat} {qs : List Need} {κ : Class} : Seen d n qs κ → Option (List Nat)
  | .hint h => some h.y
  | _ => none

/-- One look at each, until one of them answers. -/
def probes (lim : Limits) (order : Order) : List (Column n rows) → State → (Answer n rows ⊕ List (Tried n rows)) × State
  | [], s => (.inr [], s)
  | c :: cs, s => match over lim s with
    | some _ => (.inr (⟨c, none⟩ :: cs.map (⟨·, none⟩)), s)
    | none =>
      let (seen, s) := look lim c.left.magnitude (n - 1) c.left.needs (top n) s
      match seen with
      | .excluded .. | .point .. => match c.go lim order seen s with
        | (.inl a, s) => (.inl a, s)
        | (.inr _, s) => (.inr (⟨c, none⟩ :: cs.map (⟨·, none⟩)), s)
      | seen => match probes lim order cs s with
        | (.inl a, s) => (.inl a, s)
        | (.inr ts, s) => (.inr (⟨c, some seen⟩ :: ts), s)

def put (key : Tried n rows → Nat) (x : Tried n rows) : List (Tried n rows) → List (Tried n rows)
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: put key x ys

/-- One hidden unknown after another, until one of them answers. At a limit none of the others is tried. -/
def tryAll (lim : Limits) (order : Order) : List (Tried n rows) → List (Nat × Halt) → State → Answer n rows × State
  | [], whys, s => (.stopped whys.reverse, s)
  | ⟨c, seen⟩ :: ts, whys, s =>
    let (r, s) := match seen with
      | some seen => c.go lim order seen s
      | none => match over lim s with
        | some why => (.inr why, s)
        | none => let (seen, s) := look lim c.left.magnitude (n - 1) c.left.needs (top n) s; c.go lim order seen s
    match r with
    | .inl a => (a, s)
    | .inr .open => tryAll lim order ts ((c.at_, .open) :: whys) s
    | .inr why => (.stopped (((c.at_, why) :: whys).reverse), s)

/-- The hidden unknowns that step M44 can take out: all that are there. -/
def columns (n : Nat) (rows : List Row) (hidden : List Nat) : List (Column n rows) :=
  hidden.filterMap fun i => match h : takeOutAny n i rows with
    | .ok l => some ⟨i, l, h⟩
    | .error _ => none

/-- **The hidden unknowns `hidden`, one after another, under one limit** on classes and steps, looks included. -/
def solve (rank : Rank) (order : Order) (lim : Limits) (n : Nat) (hidden : List Nat) (rows : List Row) : Answer n rows × State :=
  let key : Tried n rows → Nat := fun t => rank.score t.1.left.magnitude (n - 1) t.1.left.needs (t.2.bind Seen.at?)
  let cs := columns n rows hidden
  let (r, s) := if rank.probe then probes lim order cs ⟨0, 0⟩ else (.inr (cs.map (⟨·, none⟩)), ⟨0, 0⟩)
  match r with
  | .inl a => (a, s)
  | .inr ts => tryAll lim order (ts.foldr (put key) []) [] s

/-! ## What the answers say -/

def Answer.excludes : Answer n rows → Bool
  | .excluded .. => true
  | _ => false

def Answer.solves : Answer n rows → Bool
  | .point .. => true
  | _ => false

/-- **An exclusion says that the original rows have no solution**, whatever the advice was. Only the tree is used: this is step M61's `rows_sound`. -/
theorem Answer.unsolvable {a : Answer n rows} (h : a.excludes = true) : ¬ ∃ y : List Nat, y.length = n ∧ Holds rows y := by
  cases a with
  | excluded c t ok => exact rows_sound c.ok ok
  | point | stopped => cases h

theorem Answer.solvable {a : Answer n rows} (h : a.solves = true) : ∃ y : List Nat, y.length = n ∧ Holds rows y := by
  cases a with
  | point y hl hy => exact ⟨y, hl, hy⟩
  | excluded | stopped => cases h

/-- **Two pieces of advice can't lead to different answers.** One can lead to none. -/
theorem no_quarrel {a b : Answer n rows} (h : a.excludes = true) : b.solves = false :=
  Bool.eq_false_iff.mpr fun hb => Answer.unsolvable h (Answer.solvable hb)

/-- **The tree covers each point exactly once**, in the order of the visits or in another. -/
theorem excluded_once {c : Column n rows} {t : Tree} (ok : check c.left.magnitude (n - 1) c.left.needs t = none) {y : List Nat} (hy : y.length = n - 1) :
    times c.left.magnitude y (t.classes (top n)) = 1 := by
  unfold top
  rw [← hy]; exact one_leaf (qs := c.left.needs) (hy ▸ ok)

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

section Term

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **An exclusion is one of the original term**: it has no total value. -/
theorem solve_excl {r : Answer (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)} (h : r.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := by
  cases r with
  | excluded c t ok => exact term_excl c.ok ok
  | point | stopped => cases h

/-- **A point is a result of the original term**, in the grammar of step M26. -/
theorem solve_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) {r : Answer (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)}
    (h : r.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  let ⟨y, hl, hy⟩ := Answer.solvable h
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr ⟨y, hl, rowsOf_holds.mp hy⟩

end Term

end Cleap.Bridge.M73Hint
