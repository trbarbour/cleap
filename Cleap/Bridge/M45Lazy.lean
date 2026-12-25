import Cleap.Bridge.M30Bound
import Cleap.Bridge.M36Even

/-!
# Cleap.Bridge.M45Lazy: the cases of the remainders, one at a time (step M45, an experiment)

doc/TASK-LEAN-AFTER-625.md M45; doc/reports/REPORT-M45.md. Step M36 leaves conditions on remainders when it takes a hidden unknown out. With the remainder of
each other unknown fixed, a condition is a row, which makes `d ^ n` cases. Here the cases are made one after another, and step M30's finder gets the rows of
each. One case with a solution is enough for a point, and only all of them together exclude. **No rule and no table reads this module.**

* `walk`: a step for each case, made when it is asked for. `walk_eq`: it does what a pass through step M36's list `classes` does.
* `check`: **the only way to an exclusion.** It goes through the cases itself and wants an accepted derivation for each. `check_iff` says exactly when it
  accepts, `check_sound` what follows, by step M36's `empty_iff`. `class_sound` is all that one derivation says.
* `small`: the row of a need in one case, without the factor `d`. `caseRows_iff`: a case says what the needs say at its points.
* `product`: the number of cases, or none above a cap, without a larger number on the way.
* `cover`: the search, with limits on the cases and on the work. A point is tried on the needs, and `solve` tries it on the original rows.
* `solve_excl`, `solve_result`: the original term.
-/

namespace Cleap.Bridge.M45Lazy

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Derivation Refused)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Reply Stop
open Cleap.Bridge.M36Even hiding Stop

/-! ## The walk -/

section Walk

variable {α β σ ε : Type}

/-- Go on, unless there was an error. -/
@[inline] def next (r : Except ε σ) (f : σ → Except ε σ) : Except ε σ :=
  match r with
  | .error e => .error e
  | .ok s => f s

theorem next_ok (r : Except ε σ) : next r .ok = r := by cases r <;> rfl

theorem next_next (r : Except ε σ) (f g : σ → Except ε σ) : next (next r f) g = next r fun s => next (f s) g := by cases r <;> rfl

/-- The step for each element, up to the first error. -/
def pass (f : α → σ → Except ε σ) : List α → σ → Except ε σ
  | [], s => .ok s
  | a :: as, s => next (f a s) (pass f as)

/-- The step for the `k` numbers from `x` on, up to the first error. No list of them is made. -/
def count (f : Nat → σ → Except ε σ) : (k x : Nat) → σ → Except ε σ
  | 0, _, s => .ok s
  | k + 1, x, s => next (f x s) (count f k (x + 1))

/-- **The step for each list of `n` remainders by `d`**, the last remainder fastest, up to the first error. A list exists only while its step runs. -/
def walk (d : Nat) : (n : Nat) → (List Nat → σ → Except ε σ) → σ → Except ε σ
  | 0, f, s => f [] s
  | n + 1, f, s => count (fun x => walk d n fun c => f (x :: c)) d 0 s

theorem pass_append (f : α → σ → Except ε σ) : ∀ (as bs : List α) (s : σ), pass f (as ++ bs) s = next (pass f as s) (pass f bs)
  | [], _, _ => rfl
  | a :: as, bs, s => by
    rw [pass, next_next]
    exact congrArg (next (f a s)) (funext (pass_append f as bs))

theorem pass_map (f : β → σ → Except ε σ) (g : α → β) : ∀ (as : List α) (s : σ), pass f (as.map g) s = pass (fun a => f (g a)) as s
  | [], _ => rfl
  | a :: as, s => congrArg (next (f (g a) s)) (funext (pass_map f g as))

theorem count_eq {f : Nat → σ → Except ε σ} {g : Nat → List α} {h : α → σ → Except ε σ} (hf : ∀ x s, f x s = pass h (g x) s) :
    ∀ (k x : Nat) (s : σ), count f k x s = pass h ((List.range' x k).flatMap g) s
  | 0, _, _ => rfl
  | k + 1, x, s => by
    show next (f x s) (count f k (x + 1)) = pass h (g x ++ (List.range' (x + 1) k).flatMap g) s
    rw [pass_append, hf]
    exact congrArg (next _) (funext (count_eq hf k (x + 1)))

/-- **The walk does what a pass through the whole list of cases does**, and stops where that would. -/
theorem walk_eq (d : Nat) : ∀ (n : Nat) (f : List Nat → σ → Except ε σ) (s : σ), walk d n f s = pass f (classes d n) s
  | 0, f, s => (next_ok (f [] s)).symm
  | n + 1, f, s => by
    show count (fun x => walk d n fun c => f (x :: c)) d 0 s = pass f ((List.range d).flatMap fun x => (classes d n).map (x :: ·)) s
    rw [List.range_eq_range']
    exact count_eq (fun x s => by rw [walk_eq d n, pass_map]) d 0 s

end Walk

/-! ## Evidence for an exclusion -/

/-- **A need as a row about the quotients, for the remainders `c`.** It is step M36's `Need.fixed` divided by `d`, which divides all of its coefficients. So
the coefficients don't grow with `d`. Step M30's finder tries every divisor up to the largest one, and would run out of memory for a large `d`. -/
def small (d : Nat) (c : List Nat) : Need → Row
  | .row r => (r.1, ceil d (value r c))
  | .parity l u => (plus l.1 u.1, ceil d (value l c) + ceil d (value u c))

theorem small_iff {d : Nat} (hd : 0 < d) (c z : List Nat) (q : Need) : value (small d c q) z ≤ 0 ↔ value (q.fixed d c) z ≤ 0 := by
  have key : ∀ (x k : Int), x + ceil d k ≤ 0 ↔ d * x + k ≤ 0 := fun x k => by
    have h := ceil_le_iff (k := k) (t := -x) (Int.ofNat_lt.mpr hd)
    rw [Int.mul_neg] at h
    constructor
    · intro h1; have := h.mp (by omega); omega
    · intro h1; have := h.mpr (by omega); omega
  cases q with
  | row r =>
    show dot r.1 z + ceil d (value r c) ≤ 0 ↔ dot (r.1.map ((d : Int) * ·)) z + value r c ≤ 0
    rw [dot_scale]; exact key _ _
  | parity l u =>
    show dot (plus l.1 u.1) z + (ceil d (value l c) + ceil d (value u c)) ≤ 0 ↔
      dot (plus (l.1.map ((d : Int) * ·)) (u.1.map ((d : Int) * ·))) z + (d * ceil d (value l c) + value u c) ≤ 0
    rw [dot_plus, dot_plus, dot_scale, dot_scale, ← Int.add_assoc, key, ← Int.mul_add, ← Int.add_assoc, ← Int.mul_add]

/-- The rows of one case, for step M30. -/
def caseRows (d : Nat) (qs : List Need) (c : List Nat) : List Con := consOf (qs.map (small d c))

/-- **The rows of a case say what the needs say** at the points with its remainders, by step M36's `fixed_iff`. -/
theorem caseRows_iff {d : Nat} (hd : 0 < d) {c z : List Nat} (hl : c.length = z.length) (qs : List Need) :
    Sol (caseRows d qs c) z ↔ AllHold d qs (stretch d c z) := by
  rw [caseRows, consOf_holds]
  constructor
  · exact fun h q hq => (fixed_iff hd hl q).mpr ((small_iff hd c z q).mp (h _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  · intro h r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact (small_iff hd c z q).mpr ((fixed_iff hd hl q).mp (h q hq))

/-- **One case and why it has no solution.** The case is named, so an entry can't stand for another. -/
structure Entry where
  remainders : List Nat
  proof : Derivation
  deriving DecidableEq, Repr

/-- **Why evidence is refused.** The case is the first one that it fails for. -/
inductive Fault where
  | divisorZero
  /-- There is no entry for this case where one is due. -/
  | missing (remainders : List Nat)
  | wrong (remainders : List Nat) (why : Refused)
  /-- Entries are left after the last case. -/
  | extra (entries : Nat)
  deriving DecidableEq, Repr

/-- The entry that is due, for the case `c`. -/
def take (d n : Nat) (qs : List Need) (c : List Nat) : List Entry → Except Fault (List Entry)
  | [] => .error (.missing c)
  | e :: es => if e.remainders = c then (match M23Round.check n (caseRows d qs c) e.proof with
      | some why => .error (.wrong c why)
      | none => .ok es)
    else .error (.missing c)

/-- **The check of the evidence**, which must have the cases in the order of the walk. It ends at the first case without an entry, so it never does more
steps than there are entries, and one. -/
def check (d n : Nat) (qs : List Need) (es : List Entry) : Option Fault :=
  if d = 0 then some .divisorZero
  else match walk d n (take d n qs) es with
    | .error why => some why
    | .ok [] => none
    | .ok (e :: es) => some (.extra (e :: es).length)

/-- An entry whose derivation is accepted for its own case. -/
def Entry.Good (d n : Nat) (qs : List Need) (e : Entry) : Prop := M23Round.check n (caseRows d qs e.remainders) e.proof = none

theorem take_iff {d n : Nat} {qs : List Need} {c : List Nat} {es rest : List Entry} :
    take d n qs c es = .ok rest ↔ ∃ e, es = e :: rest ∧ e.remainders = c ∧ e.Good d n qs := by
  cases es with
  | nil => exact ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩
  | cons e es =>
    rw [take]
    constructor
    · intro h
      by_cases hc : e.remainders = c
      · subst hc
        rw [ite_eq_left rfl] at h
        cases hk : M23Round.check n (caseRows d qs e.remainders) e.proof with
        | some why => rw [hk] at h; cases h
        | none => rw [hk] at h; cases h; exact ⟨e, rfl, rfl, hk⟩
      · rw [ite_eq_right hc] at h; cases h
    · rintro ⟨e', h, rfl, hg⟩
      cases h
      unfold Entry.Good at hg
      rw [ite_eq_left rfl, hg]

theorem pass_take {d n : Nat} {qs : List Need} {rest : List Entry} : ∀ {cs : List (List Nat)} {es : List Entry},
    pass (take d n qs) cs es = .ok rest ↔ ∃ used, es = used ++ rest ∧ used.map (·.remainders) = cs ∧ ∀ e ∈ used, e.Good d n qs
  | [], es => by
    constructor
    · intro h; cases h; exact ⟨[], rfl, rfl, nofun⟩
    · rintro ⟨used, rfl, h, -⟩; cases List.map_eq_nil_iff.mp h; rfl
  | c :: cs, es => by
    rw [pass]
    constructor
    · intro h
      cases ht : take d n qs c es with
      | error why => rw [ht] at h; cases h
      | ok es' =>
        rw [ht] at h
        obtain ⟨e, rfl, h1, h2⟩ := take_iff.mp ht
        obtain ⟨used, rfl, h3, h4⟩ := pass_take.mp h
        exact ⟨e :: used, rfl, by rw [List.map_cons, h1, h3], List.forall_mem_cons.mpr ⟨h2, h4⟩⟩
    · rintro ⟨used, rfl, h, hg⟩
      cases used with
      | nil => cases h
      | cons e used =>
        injection h with h1 h2
        rw [List.cons_append, take_iff.mpr ⟨e, rfl, h1, hg e (.head _)⟩]
        exact pass_take.mpr ⟨used, rfl, h2, fun e he => hg e (.tail _ he)⟩

/-- **Exactly when evidence is accepted**: its cases are step M36's list, each once and in order, and each derivation is accepted for its own case. -/
theorem check_iff {d n : Nat} {qs : List Need} {es : List Entry} :
    check d n qs es = none ↔ 0 < d ∧ es.map (·.remainders) = classes d n ∧ ∀ e ∈ es, e.Good d n qs := by
  unfold check
  split
  · rename_i h; exact ⟨nofun, fun ⟨h1, _⟩ => by omega⟩
  · rename_i hd
    rw [walk_eq]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i hp
        obtain ⟨used, rfl, h1, h2⟩ := pass_take.mp hp
        rw [List.append_nil]
        exact ⟨by omega, h1, h2⟩
      · cases h
    · rintro ⟨-, h1, h2⟩
      rw [pass_take.mpr ⟨es, (List.append_nil es).symm, h1, h2⟩]

/-- As many entries as cases. **It follows from acceptance, and acceptance doesn't follow from it.** -/
theorem check_length {d n : Nat} {qs : List Need} {es : List Entry} (h : check d n qs es = none) : es.length = d ^ n := by
  rw [← classes_length, ← (check_iff.mp h).2.1, List.length_map]

/-- **What one derivation says**: nothing of the needs, only of the points with these remainders. -/
theorem class_sound {d n : Nat} (hd : 0 < d) {qs : List Need} {e : Entry} (hg : e.Good d n qs) {y : List Nat}
    (hc : y.map (· % d) = e.remainders) : ¬ AllHold d qs y := fun hy => by
  refine M23Round.check_sound hg (y := y.map (· / d)) ((caseRows_iff hd (by rw [← hc, List.length_map, List.length_map]) qs).mpr ?_)
  rw [← hc, stretch_self]; exact hy

/-- **Accepted evidence excludes**: the needs have no solution. Step M36's `empty_iff` says that no case is forgotten. -/
theorem check_sound {d n : Nat} {qs : List Need} {es : List Entry} (h : check d n qs es = none) : ¬ ∃ y : List Nat, y.length = n ∧ AllHold d qs y := by
  obtain ⟨hd, hc, hg⟩ := check_iff.mp h
  rw [empty_iff hd]
  rintro ⟨c, hm, z, -, hz⟩
  rw [← hc] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  refine M23Round.check_sound (hg e he) (y := z) (consOf_holds.mpr fun r hr => ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact (small_iff hd _ z q).mpr (hz _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-! ## The number of cases -/

/-- `d ^ n`, or none if it is above the cap. No number above `cap * d` is computed. -/
def product (d cap : Nat) : Nat → Option Nat
  | 0 => if 1 ≤ cap then some 1 else none
  | n + 1 => match product d cap n with
    | none => none
    | some p => if p * d ≤ cap then some (p * d) else none

theorem product_iff {d cap : Nat} (hd : 0 < d) : ∀ {n p : Nat}, product d cap n = some p ↔ p = d ^ n ∧ d ^ n ≤ cap
  | 0, p => by
    unfold product
    rw [Nat.pow_zero]
    split
    · rename_i h; exact ⟨fun hp => by cases hp; exact ⟨rfl, h⟩, fun hp => congrArg some hp.1.symm⟩
    · rename_i h; exact ⟨nofun, fun hp => absurd hp.2 h⟩
  | n + 1, p => by
    unfold product
    have hle : d ^ n ≤ d ^ (n + 1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hd
    cases hq : product d cap n with
    | none =>
      refine ⟨nofun, fun hp => ?_⟩
      have := (product_iff hd).mpr ⟨rfl, Nat.le_trans hle hp.2⟩
      rw [hq] at this; cases this
    | some q =>
      cases ((product_iff hd).mp hq).1
      show (if d ^ n * d ≤ cap then some (d ^ n * d) else none) = some p ↔ _
      rw [← Nat.pow_succ]
      split
      · rename_i h; exact ⟨fun hp => by cases hp; exact ⟨rfl, h⟩, fun hp => congrArg some hp.1.symm⟩
      · rename_i h; exact ⟨nofun, fun hp => absurd hp.2 h⟩

/-! ## The search -/

structure Limits where
  /-- The most cases that are looked at. -/
  cases : Nat := 256
  /-- Steps of the simplex method, in all cases together. -/
  work : Nat := 20000
  /-- The largest coefficient in the rows of a case. Step M30's finder makes a list as long as the largest one. -/
  size : Nat := 1000
  /-- The limits for one case. -/
  one : M30Bound.Limits := {}
  /-- Refuse before the first case if there are more than `cases` of them, since no exclusion could come out. Without it a point is still looked for. -/
  whole : Bool := false

/-- **Why there is no answer.** None of these says anything about the needs. -/
inductive Halt where
  | divisorZero
  /-- There are more cases than the limit, and the search wasn't started. -/
  | tooMany
  /-- A coefficient is above the limit, and the search wasn't started. -/
  | tooLarge (coefficient : Nat)
  | cases
  | work
  /-- Every case was looked at. This is the first without an answer, and no other has a solution. -/
  | open (remainders : List Nat) (why : M30Bound.Stop)
  /-- What was put together isn't accepted: an error in this module. -/
  | refused (why : Option Fault)
  deriving DecidableEq, Repr

/-- What was done. It is no evidence. -/
structure Work where
  cases : Nat
  pivots : Nat
  deriving DecidableEq, Repr

/-- The state between two cases. `entries` has the last one first. -/
structure State where
  work : Work
  first : Option (List Nat × M30Bound.Stop)
  entries : List Entry

/-- The end before the last case. -/
inductive End where
  | point (remainders quotients : List Nat)
  | halt (why : Halt)

/-- The largest coefficient in the rows of the cases, the same in each of them. -/
def coefficient (d : Nat) (qs : List Need) : Nat := qs.foldl (fun m q => (small d [] q).1.foldl (fun m c => max m c.natAbs) m) 0

/-- One case. -/
def step (lim : Limits) (d n : Nat) (qs : List Need) (c : List Nat) (s : State) : Except (End × Work) State :=
  if lim.cases ≤ s.work.cases then .error (.halt .cases, s.work)
  else if lim.work ≤ s.work.pivots then .error (.halt .work, s.work)
  else
    let (r, w) := M30Bound.find { lim.one with pivots := min lim.one.pivots (lim.work - s.work.pivots) } n (caseRows d qs c)
    let work := ⟨s.work.cases + 1, s.work.pivots + w.pivots⟩
    match r with
    | .point z .. => .error (.point c z, work)
    | .excluded D _ => .ok ⟨work, s.first, ⟨c, D⟩ :: s.entries⟩
    | .stopped why => .ok ⟨work, s.first <|> some (c, why), s.entries⟩

/-- The two answers, each with what was checked, or the reason why there is none. -/
inductive Cover (d n : Nat) (qs : List Need) where
  | point (y : List Nat) (length : y.length = n) (holds : AllHold d qs y)
  | excluded (es : List Entry) (ok : check d n qs es = none)
  | stopped (why : Halt)

/-- **The search through the cases.** Its answers don't rest on it: a point is tried on the needs, and the entries go through `check`. -/
def cover (lim : Limits) (d n : Nat) (qs : List Need) : Cover d n qs × Work :=
  if d = 0 then (.stopped .divisorZero, ⟨0, 0⟩)
  else if lim.whole && (product d lim.cases n).isNone then (.stopped .tooMany, ⟨0, 0⟩)
  else if lim.size < coefficient d qs then (.stopped (.tooLarge (coefficient d qs)), ⟨0, 0⟩)
  else match walk d n (step lim d n qs) ⟨⟨0, 0⟩, none, []⟩ with
    | .error (.halt why, w) => (.stopped why, w)
    | .error (.point c z, w) =>
      let y := stretch d c z
      if h : y.length = n ∧ AllHold d qs y then (.point y h.1 h.2, w) else (.stopped (.refused none), w)
    | .ok s => match s.first with
      | some (c, why) => (.stopped (.open c why), s.work)
      | none =>
        let es := s.entries.reverse
        match h : check d n qs es with
        | none => (.excluded es h, s.work)
        | some why => (.stopped (.refused (some why)), s.work)

/-! ## The original rows -/

/-- **Why there is no answer about the rows.** None of these says anything about them. -/
inductive Stop where
  /-- Step M36 doesn't take the unknown out. -/
  | takeOut (why : M36Even.Stop)
  | cases (why : Halt)
  /-- The point isn't one of the rows: an error in this module. -/
  | replay
  deriving DecidableEq, Repr

/-- The answers for the rows of `n` unknowns, where the one at `i` was taken out. -/
inductive Reply (d n i : Nat) (rows : List Row) where
  | point (y : List Nat) (length : y.length = n) (holds : Holds rows y)
  | excluded (p : Parts) (left : takeOut d n i rows = .ok p) (es : List Entry) (ok : check d (n - 1) (needs d p) es = none)
  | stopped (why : Stop)

instance (rows : List Row) (y : List Nat) : Decidable (Holds rows y) := inferInstanceAs (Decidable (∀ r ∈ rows, dot r.1 y + r.2 ≤ 0))

/-- **The unknown at `i` taken out, and the cases of the others searched.** A point gets its hidden number back and is tried on the rows as they were. -/
def solve (lim : Limits) (d n i : Nat) (rows : List Row) : Reply d n i rows × Work :=
  match h : takeOut d n i rows with
  | .error why => (.stopped (.takeOut why), ⟨0, 0⟩)
  | .ok p => match cover lim d (n - 1) (needs d p) with
    | (.stopped why, w) => (.stopped (.cases why), w)
    | (.excluded es ok, w) => (.excluded p h es ok, w)
    | (.point y .., w) =>
      let full := insertAt i (witness d p y) y
      if hy : full.length = n ∧ Holds rows full then (.point full hy.1 hy.2, w) else (.stopped .replay, w)

/-- **Accepted evidence excludes the rows**, whoever made it. -/
theorem rows_sound {d n i : Nat} {rows : List Row} {p : Parts} (hp : takeOut d n i rows = .ok p) {es : List Entry}
    (h : check d (n - 1) (needs d p) es = none) : ¬ ∃ y : List Nat, y.length = n ∧ Holds rows y := fun ⟨y, hl, hy⟩ => by
  have hi : i < y.length := by rw [hl]; exact (takeOut_ok hp).2.1
  refine check_sound h ⟨without i y, by rw [← hl, ← length_without hi, Nat.add_sub_cancel], (takeOut_iff hp _).mpr ⟨at0 y i, ?_⟩⟩
  rw [insertAt_without hi]; exact hy

def Reply.excludes {d n i : Nat} {rows : List Row} : Reply d n i rows → Bool
  | .excluded .. => true
  | _ => false

def Reply.solves {d n i : Nat} {rows : List Row} : Reply d n i rows → Bool
  | .point .. => true
  | _ => false

theorem Reply.unsolvable {d n i : Nat} {rows : List Row} {r : Reply d n i rows} (h : r.excludes = true) : ¬ ∃ y : List Nat, y.length = n ∧ Holds rows y := by
  cases r with
  | excluded p left es ok => exact rows_sound left ok
  | point | stopped => cases h

theorem Reply.solvable {d n i : Nat} {rows : List Row} {r : Reply d n i rows} (h : r.solves = true) : ∃ y : List Nat, y.length = n ∧ Holds rows y := by
  cases r with
  | point y hl hy => exact ⟨y, hl, hy⟩
  | excluded | stopped => cases h

/-! ## The original term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

section Term

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **Accepted evidence is an exclusion of the original term**: it has no total value. -/
theorem term_excl {d i : Nat} {p : Parts} (hp : takeOut d (system (numIx ρ) 0 e).1 i (rowsOf (system (numIx ρ) 0 e).2) = .ok p)
    {es : List Entry} (h : check d ((system (numIx ρ) 0 e).1 - 1) (needs d p) es = none) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  rows_sound hp h ⟨y, hl, rowsOf_holds.mpr hy⟩

/-- **A point is a result**, in the grammar of step M26. -/
theorem solve_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) {d i : Nat}
    {r : Reply d (system (numIx ρ) 0 e).1 i (rowsOf (system (numIx ρ) 0 e).2)} (h : r.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  let ⟨y, hl, hy⟩ := Reply.solvable h
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr ⟨y, hl, rowsOf_holds.mp hy⟩

end Term

end Cleap.Bridge.M45Lazy
