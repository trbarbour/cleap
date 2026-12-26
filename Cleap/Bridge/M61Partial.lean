import Cleap.Bridge.M30Bound
import Cleap.Bridge.M44Scale

/-!
# Cleap.Bridge.M61Partial: some remainders fixed, the others left open (step M61, an experiment)

doc/TASK-LEAN-AFTER-692.md M61; doc/reports/REPORT-M61.md. When a hidden unknown is taken out, steps M36 and M44 leave rows for the others and conditions that a multiple of
`d` lies between two bounds. Step M45 fixes the remainder by `d` of every other unknown, which makes `d ^ n` cases. Here the remainder of one unknown is fixed at a time, and
only where that is needed. **No rule and no table reads this module.**

* `Class`: for each unknown a remainder, or nothing where it is open. `In`: the points of a class.
* `partRow`: what a need says of the points of a class, as one row. A fixed unknown stands for its quotient, an open one for itself. `partRow_holds`: the points satisfy it.
  `partRow_exact`: it says all of the condition, where the open unknowns don't matter to the remainder of one of its bounds.
* `Tree`: a certificate. A leaf has a derivation of step M23 for the rows of its class, a branching the unknown whose remainder is fixed and a child for each remainder.
* `check`, `check_sound`: **an accepted tree leaves no point.** `leaf_sound`: one leaf leaves none in its class, whatever the open unknowns are.
* `one_leaf`: the leaves of a tree with all its children cover each point exactly once.
* `search`: from the class where all is open. It ends at the first point that satisfies the needs. It isn't trusted.
* `solve`: for the original rows, and `rows_excl`, `term_excl`, `solve_result` for the original term.
-/

namespace Cleap.Bridge.M61Partial

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Derivation Refused)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop Reply
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale

/-! ## Classes -/

/-- For each unknown the remainder that is fixed, or none. -/
abbrev Class : Type := List (Option Nat)

/-- The numbers that have these remainders by `d`. An open unknown may be any number. -/
def In (d : Nat) : Class → List Nat → Prop
  | [], [] => True
  | none :: κ, _ :: y => In d κ y
  | some c :: κ, x :: y => x % d = c ∧ In d κ y
  | _, _ => False

instance In.decide (d : Nat) : (κ : Class) → (y : List Nat) → Decidable (In d κ y)
  | [], [] => .isTrue trivial
  | none :: κ, _ :: y => In.decide d κ y
  | some c :: κ, x :: y => @instDecidableAnd (x % d = c) (In d κ y) _ (In.decide d κ y)
  | [], _ :: _ => .isFalse id
  | none :: _, [] => .isFalse id
  | some _ :: _, [] => .isFalse id

/-- The quotient for a fixed unknown, and the number itself for an open one. -/
def squeeze (d : Nat) : Class → List Nat → List Nat
  | none :: κ, x :: y => x :: squeeze d κ y
  | some _ :: κ, x :: y => x / d :: squeeze d κ y
  | _, _ => []

/-- The way back. -/
def unsqueeze (d : Nat) : Class → List Nat → List Nat
  | none :: κ, z :: zs => z :: unsqueeze d κ zs
  | some c :: κ, z :: zs => (d * z + c) :: unsqueeze d κ zs
  | _, _ => []

/-- The coefficients for these numbers: `d` times as large at a fixed unknown. -/
def widen (d : Nat) : Class → List Int → List Int
  | none :: κ, a :: cs => a :: widen d κ cs
  | some _ :: κ, a :: cs => (d : Int) * a :: widen d κ cs
  | _, _ => []

/-- What the fixed remainders add to the constant. -/
def shift : Class → List Int → Int
  | none :: κ, _ :: cs => shift κ cs
  | some c :: κ, a :: cs => a * c + shift κ cs
  | _, _ => 0

theorem dot_squeeze {d : Nat} : ∀ {κ : Class} {y : List Nat} (cs : List Int), In d κ y → dot cs y = dot (widen d κ cs) (squeeze d κ y) + shift κ cs
  | [], [], [], _ | [], [], _ :: _, _ => rfl
  | none :: _, _ :: _, [], _ | some _ :: _, _ :: _, [], _ => rfl
  | none :: κ, x :: y, a :: cs, h => by
    show a * x + dot cs y = a * x + dot (widen d κ cs) (squeeze d κ y) + shift κ cs
    rw [dot_squeeze cs (show In d κ y from h), Int.add_assoc]
  | some c :: κ, x :: y, a :: cs, h => by
    show a * x + dot cs y = d * a * ((x / d : Nat) : Int) + dot (widen d κ cs) (squeeze d κ y) + (a * c + shift κ cs)
    have hx : (x : Int) = d * ((x / d : Nat) : Int) + c := by
      have := Nat.div_add_mod x d
      rw [h.1] at this; omega
    have : a * (x : Int) = d * a * ((x / d : Nat) : Int) + a * c := by
      rw [hx, Int.mul_add, Int.mul_left_comm, Int.mul_assoc]
    rw [dot_squeeze cs h.2]; omega

/-! ## One row for a need -/

/-- The row in the numbers of a class. -/
def inClass (d : Nat) (κ : Class) (r : Row) : Row := (widen d κ r.1, r.2 + shift κ r.1)

theorem value_inClass {d : Nat} {κ : Class} {y : List Nat} (h : In d κ y) (r : Row) : value (inClass d κ r) (squeeze d κ y) = value r y := by
  show dot (widen d κ r.1) (squeeze d κ y) + (r.2 + shift κ r.1) = dot r.1 y + r.2
  rw [dot_squeeze r.1 h]; omega

/-- The largest divisor of `d` that divides all the coefficients. The value of the row has the remainder of its constant by it. -/
def grain (d : Nat) (cs : List Int) : Nat := cs.foldr (fun c g => Nat.gcd g c.natAbs) d

theorem grain_dvd (d : Nat) : ∀ cs : List Int, grain d cs ∣ d
  | [] => Nat.dvd_refl d
  | _ :: cs => Nat.dvd_trans (Nat.gcd_dvd_left _ _) (grain_dvd d cs)

theorem grain_pos {d : Nat} (hd : 0 < d) (cs : List Int) : 0 < grain d cs := Nat.pos_of_dvd_of_pos (grain_dvd d cs) hd

theorem mul_of_dvd {g : Nat} {c : Int} (h : g ∣ c.natAbs) : ∃ a : Int, c = g * a := by
  obtain ⟨k, hk⟩ := h
  rcases Int.natAbs_eq c with e | e
  · exact ⟨k, by rw [e, hk, Int.natCast_mul]⟩
  · exact ⟨-k, by rw [e, hk, Int.natCast_mul, Int.mul_neg]⟩

theorem dot_grain {g : Nat} : ∀ {cs : List Int}, (∀ c ∈ cs, g ∣ c.natAbs) → ∀ y : List Nat, ∃ a : Int, dot cs y = g * a
  | [], _, _ => ⟨0, (Int.mul_zero _).symm⟩
  | _ :: _, _, [] => ⟨0, (Int.mul_zero _).symm⟩
  | c :: cs, h, x :: y => by
    obtain ⟨a, ha⟩ := mul_of_dvd (h c (.head _))
    obtain ⟨b, hb⟩ := dot_grain (fun c hc => h c (.tail _ hc)) y
    exact ⟨a * x + b, by show c * x + dot cs y = _; rw [hb, ha, Int.mul_add, Int.mul_assoc]⟩

theorem grain_all (d : Nat) : ∀ cs : List Int, ∀ c ∈ cs, grain d cs ∣ c.natAbs
  | c :: cs, b, h => by
    cases h with
    | head => exact Nat.gcd_dvd_right _ _
    | tail _ h => exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (grain_all d cs b h)

/-- The constant rounded up to a multiple of the grain. -/
def up (d : Nat) (r : Row) : Int := grain d r.1 * ceil (grain d r.1) r.2

/-- **A multiple of `d` that isn't below the row isn't below the rounded row either.** -/
theorem up_le {d : Nat} (hd : 0 < d) {r : Row} {y : List Nat} {t : Int} (h : value r y ≤ d * t) : dot r.1 y + up d r ≤ d * t := by
  have hg : (0 : Int) < grain d r.1 := Int.ofNat_lt.mpr (grain_pos hd _)
  obtain ⟨a, ha⟩ := dot_grain (grain_all d r.1) y
  obtain ⟨k, hk⟩ := grain_dvd d r.1
  have hk' : (d : Int) = grain d r.1 * k := by
    have := congrArg (Nat.cast (R := Int)) hk
    rwa [Int.natCast_mul] at this
  have h : dot r.1 y + r.2 ≤ d * t := h
  unfold up
  rw [ha, hk', Int.mul_assoc] at h ⊢
  have h1 := (ceil_le_iff (k := r.2) (t := k * t - a) hg).mpr (by rw [Int.mul_sub]; omega)
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hg)
  rw [Int.mul_sub] at h2
  omega

theorem dot_div {g : Nat} (hg : 0 < g) (y : List Nat) : ∀ {cs : List Int}, (∀ c ∈ cs, g ∣ c.natAbs) → dot cs y = g * dot (cs.map (· / (g : Int))) y := by
  induction y with
  | nil => intro cs _; cases cs <;> exact (Int.mul_zero _).symm
  | cons x y ih =>
    intro cs h
    cases cs with
    | nil => exact (Int.mul_zero _).symm
    | cons c cs =>
      obtain ⟨a, ha⟩ := mul_of_dvd (h c (.head _))
      show c * x + dot cs y = g * (c / g * x + dot (cs.map (· / (g : Int))) y)
      rw [ih fun c hc => h c (.tail _ hc), Int.mul_add, ← Int.mul_assoc, ha, Int.mul_ediv_cancel_left _ (Int.ne_of_gt (Int.ofNat_lt.mpr hg))]

/-- A row divided by the largest divisor of all its coefficients, with the constant rounded up. Step M30's finder makes a list as long as the largest coefficient. -/
def reduce (r : Row) : Row := if grain 0 r.1 = 0 then r else (r.1.map (· / (grain 0 r.1 : Int)), ceil (grain 0 r.1) r.2)

/-- The divided row says the same of whole numbers. -/
theorem reduce_iff (r : Row) (y : List Nat) : value (reduce r) y ≤ 0 ↔ value r y ≤ 0 := by
  unfold reduce
  split
  · exact Iff.rfl
  · rename_i h
    have hg := Nat.pos_of_ne_zero h
    show dot (r.1.map (· / (grain 0 r.1 : Int))) y + ceil (grain 0 r.1) r.2 ≤ 0 ↔ dot r.1 y + r.2 ≤ 0
    rw [dot_div hg y (grain_all 0 r.1)]
    have := ceil_le_iff (k := r.2) (t := -dot (r.1.map (· / (grain 0 r.1 : Int))) y) (Int.ofNat_lt.mpr hg)
    rw [Int.mul_neg] at this
    constructor
    · intro h1; have := this.mp (by omega); omega
    · intro h1; have := this.mpr (by omega); omega

/-- What a need says of the points of a class, before the division. For a condition both constants are rounded as far as all points of the class allow. -/
def rawRow (d : Nat) (κ : Class) : Need → Row
  | .row r => inClass d κ r
  | .parity l u => (plus (widen d κ l.1) (widen d κ u.1), up d (inClass d κ l) + up d (inClass d κ u))

/-- **A need for the points of a class, as one row.** -/
def partRow (d : Nat) (κ : Class) (q : Need) : Row := reduce (rawRow d κ q)

/-- **Every point of the class that satisfies the need satisfies the row.** -/
theorem partRow_holds {d : Nat} (hd : 0 < d) {κ : Class} {y : List Nat} (hy : In d κ y) {q : Need} (h : q.Holds d y) : value (partRow d κ q) (squeeze d κ y) ≤ 0 := by
  refine (reduce_iff _ _).mpr ?_
  cases q with
  | row r => show value (inClass d κ r) _ ≤ 0; rw [value_inClass hy]; exact h
  | parity l u =>
    obtain ⟨t, h1, h2⟩ := (parity_iff hd).mp h
    have h1 := up_le hd (r := inClass d κ l) (y := squeeze d κ y) (t := t) (by rw [value_inClass hy]; exact h1)
    have h2 : dot (widen d κ u.1) (squeeze d κ y) + up d (inClass d κ u) ≤ d * -t :=
      up_le hd (r := inClass d κ u) (y := squeeze d κ y) (t := -t) (by rw [value_inClass hy, Int.mul_neg]; omega)
    have h1 : dot (widen d κ l.1) (squeeze d κ y) + up d (inClass d κ l) ≤ d * t := h1
    show dot (plus (widen d κ l.1) (widen d κ u.1)) (squeeze d κ y) + (up d (inClass d κ l) + up d (inClass d κ u)) ≤ 0
    rw [dot_plus]
    rw [Int.mul_neg] at h2
    omega

theorem le_up {d : Nat} (hd : 0 < d) (r : Row) : r.2 ≤ up d r := le_ceil (Int.ofNat_lt.mpr (grain_pos hd _)) _

/-- **Where the grain of one bound is `d`, nothing is lost**: the row says all that the condition says. That is so when every open unknown has a multiple of `d` there. -/
theorem partRow_exact {d : Nat} (hd : 0 < d) {κ : Class} {y : List Nat} (hy : In d κ y) {l u : Row}
    (hg : grain d (widen d κ l.1) = d ∨ grain d (widen d κ u.1) = d) (h : value (partRow d κ (.parity l u)) (squeeze d κ y) ≤ 0) :
    (Need.parity l u).Holds d y := by
  have h := (reduce_iff _ _).mp h
  have hl := value_inClass hy l
  have hu := value_inClass hy u
  have h : dot (plus (widen d κ l.1) (widen d κ u.1)) (squeeze d κ y) + (up d (inClass d κ l) + up d (inClass d κ u)) ≤ 0 := h
  rw [dot_plus] at h
  have h1 := le_up hd (inClass d κ l)
  have h2 := le_up hd (inClass d κ u)
  have hl : dot (widen d κ l.1) (squeeze d κ y) + (inClass d κ l).2 = value l y := hl
  have hu : dot (widen d κ u.1) (squeeze d κ y) + (inClass d κ u).2 = value u y := hu
  have key : ∀ r : Row, grain d (widen d κ r.1) = d → ∃ t : Int, dot (widen d κ r.1) (squeeze d κ y) + up d (inClass d κ r) = d * t := fun r hr => by
    obtain ⟨a, ha⟩ := dot_grain (grain_all d (widen d κ r.1)) (squeeze d κ y)
    refine ⟨a + ceil d (inClass d κ r).2, ?_⟩
    unfold up
    rw [ha, show grain d (inClass d κ r).1 = d from hr, hr, Int.mul_add]
  rcases hg with hg | hg
  · obtain ⟨t, ht⟩ := key l hg
    exact (parity_iff hd).mpr ⟨t, by omega, by omega⟩
  · obtain ⟨t, ht⟩ := key u hg
    exact (parity_iff hd).mpr ⟨-t, by rw [Int.mul_neg]; omega, by rw [Int.mul_neg]; omega⟩

/-- The rows of a class. -/
def partRows (d : Nat) (κ : Class) (qs : List Need) : List Con := consOf (qs.map (partRow d κ))

/-- **One derivation leaves no point in its class**, whatever numbers the open unknowns are. -/
theorem leaf_sound {d n : Nat} (hd : 0 < d) {κ : Class} {qs : List Need} {D : Derivation} (h : M23Round.check n (partRows d κ qs) D = none) {y : List Nat}
    (hy : In d κ y) : ¬ AllHold d qs y := fun hq => by
  refine M23Round.check_sound h (y := squeeze d κ y) (consOf_holds.mpr fun r hr => ?_)
  obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hr
  exact partRow_holds hd hy (hq q hq')

/-! ## Certificates -/

mutual
/-- **A certificate.** A leaf has a derivation for the rows of its class. A branching names an unknown and has a child for each of its remainders. -/
inductive Tree where
  | leaf (proof : Derivation)
  | branch (unknown : Nat) (kids : Kids)
/-- The children, each with its remainder. -/
inductive Kids where
  | nil
  | cons (remainder : Nat) (tree : Tree) (rest : Kids)
end

/-- **Why a certificate is refused**, with the class of the place. -/
inductive Fault where
  | divisorZero
  /-- The unknown isn't there or has its remainder already. -/
  | unknown (at_ : Class) (unknown : Nat)
  /-- The child for this remainder is due here, and it isn't the one that comes. -/
  | missing (at_ : Class) (unknown remainder : Nat)
  /-- A child after the last remainder. -/
  | extra (at_ : Class) (unknown : Nat)
  | wrong (at_ : Class) (why : Refused)
  deriving DecidableEq, Repr

/-- One more remainder fixed. -/
def Class.fix (κ : Class) (i c : Nat) : Class := κ.set i (some c)

mutual
/-- **The check of a tree** for the class `κ`: nothing where it is accepted. -/
def checkTree (d n : Nat) (qs : List Need) (κ : Class) : Tree → Option Fault
  | .leaf D => (M23Round.check n (partRows d κ qs) D).map (.wrong κ)
  | .branch i kids => if κ[i]? = some none then checkKids d n qs κ i 0 kids else some (.unknown κ i)
/-- The children for the remainders from `c` on, in their order. -/
def checkKids (d n : Nat) (qs : List Need) (κ : Class) (i c : Nat) : Kids → Option Fault
  | .nil => if c < d then some (.missing κ i c) else none
  | .cons r t rest => if c < d then
      (if r = c then (match checkTree d n qs (Class.fix κ i c) t with
        | some why => some why
        | none => checkKids d n qs κ i (c + 1) rest)
      else some (.missing κ i c))
    else some (.extra κ i)
end

/-- **The check**, from the class where nothing is fixed. -/
def check (d n : Nat) (qs : List Need) (t : Tree) : Option Fault := if d = 0 then some .divisorZero else checkTree d n qs (List.replicate n none) t

theorem in_open (d : Nat) : ∀ y : List Nat, In d (List.replicate y.length none) y
  | [] => trivial
  | _ :: y => in_open d y

/-- **A point of a class with an open unknown is in the class of exactly its own remainder.** -/
theorem in_fix {d : Nat} : ∀ {κ : Class} {i c : Nat} {y : List Nat}, κ[i]? = some none → In d κ y → (In d (Class.fix κ i c) y ↔ at0 y i % d = c)
  | none :: _, 0, _, _ :: _, _, h => ⟨And.left, fun e => ⟨e, h⟩⟩
  | none :: κ, _ + 1, _, _ :: y, hi, h => in_fix (κ := κ) (y := y) hi h
  | some _ :: κ, _ + 1, _, _ :: y, hi, h => ⟨fun e => (in_fix (κ := κ) (y := y) hi h.2).mp e.2, fun e => ⟨h.1, (in_fix (κ := κ) (y := y) hi h.2).mpr e⟩⟩

mutual
theorem checkTree_sound {d n : Nat} (hd : 0 < d) {qs : List Need} : ∀ {t : Tree} {κ : Class}, checkTree d n qs κ t = none → ∀ {y : List Nat}, In d κ y → ¬ AllHold d qs y
  | .leaf D, κ, h, y, hy => by
    rw [checkTree] at h; exact leaf_sound hd (Option.map_eq_none_iff.mp h) hy
  | .branch i kids, κ, h, y, hy => by
    rw [checkTree] at h
    split at h
    · rename_i hi
      exact checkKids_sound hd h (Nat.zero_le _) (Nat.mod_lt (at0 y i) hd) ((in_fix hi hy).mpr rfl)
    · cases h
theorem checkKids_sound {d n : Nat} (hd : 0 < d) {qs : List Need} : ∀ {kids : Kids} {κ : Class} {i c : Nat}, checkKids d n qs κ i c kids = none →
    ∀ {b : Nat}, c ≤ b → b < d → ∀ {y : List Nat}, In d (Class.fix κ i b) y → ¬ AllHold d qs y
  | .nil, κ, i, c, h, b, h1, h2, y, hy => by
    rw [checkKids] at h
    split at h
    · cases h
    · omega
  | .cons r t rest, κ, i, c, h, b, h1, h2, y, hy => by
    rw [checkKids] at h
    split at h
    · split at h
      · split at h
        · cases h
        · rename_i ht
          by_cases e : b = c
          · subst e; exact checkTree_sound hd ht hy
          · exact checkKids_sound hd h (by omega) h2 hy
      · cases h
    · cases h
end

/-- **An accepted tree leaves no point**: the needs have no solution in `n` numbers. -/
theorem check_sound {d n : Nat} {qs : List Need} {t : Tree} (h : check d n qs t = none) : ¬ ∃ y : List Nat, y.length = n ∧ AllHold d qs y := by
  rintro ⟨y, rfl, hy⟩
  unfold check at h
  split at h
  · cases h
  · rename_i hd; exact checkTree_sound (Nat.pos_of_ne_zero hd) h (in_open d y) hy

/-! ## Each point in exactly one leaf -/

mutual
/-- The classes of the leaves. -/
def Tree.classes (κ : Class) : Tree → List Class
  | .leaf _ => [κ]
  | .branch i kids => kids.classes κ i
def Kids.classes (κ : Class) (i : Nat) : Kids → List Class
  | .nil => []
  | .cons r t rest => t.classes (Class.fix κ i r) ++ rest.classes κ i
end

/-- How many of the classes have the point. -/
def times (d : Nat) (y : List Nat) (κs : List Class) : Nat := κs.countP fun κ => decide (In d κ y)

theorem times_append (d : Nat) (y : List Nat) (as bs : List Class) : times d y (as ++ bs) = times d y as + times d y bs := List.countP_append

/-- What is in a class with one more remainder is in the class. -/
theorem in_of_fix {d : Nat} : ∀ {κ : Class} {i c : Nat} {y : List Nat}, κ[i]? = some none → In d (Class.fix κ i c) y → In d κ y
  | none :: _, 0, _, _ :: _, _, h => h.2
  | none :: κ, _ + 1, _, _ :: y, hi, h => in_of_fix (κ := κ) (y := y) hi h
  | some _ :: κ, _ + 1, _, _ :: y, hi, h => ⟨h.1, in_of_fix (κ := κ) (y := y) hi h.2⟩

mutual
/-- No leaf has a point that isn't in the class of the tree. -/
theorem none_outside {d n : Nat} {qs : List Need} {y : List Nat} : ∀ {t : Tree} {κ : Class}, checkTree d n qs κ t = none → ¬ In d κ y → times d y (t.classes κ) = 0
  | .leaf _, κ, _, hy => by
    rw [Tree.classes, times, List.countP_cons, List.countP_nil, decide_eq_false hy]; rfl
  | .branch i kids, κ, h, hy => by
    rw [checkTree] at h
    split at h
    · rename_i hi; rw [Tree.classes]; exact none_outside_kids h fun b hb => hy (in_of_fix hi hb)
    · cases h
theorem none_outside_kids {d n : Nat} {qs : List Need} {y : List Nat} : ∀ {kids : Kids} {κ : Class} {i c : Nat}, checkKids d n qs κ i c kids = none →
    (∀ b, ¬ In d (Class.fix κ i b) y) → times d y (kids.classes κ i) = 0
  | .nil, _, _, _, _, _ => rfl
  | .cons r t rest, κ, i, c, h, hy => by
    rw [checkKids] at h
    split at h
    · split at h
      · rename_i hr
        split at h
        · cases h
        · rename_i ht
          cases hr
          rw [Kids.classes, times_append, none_outside ht (hy _), none_outside_kids h hy]
      · cases h
    · cases h
end

mutual
theorem one_tree {d n : Nat} (hd : 0 < d) {qs : List Need} {y : List Nat} : ∀ {t : Tree} {κ : Class}, checkTree d n qs κ t = none → In d κ y → times d y (t.classes κ) = 1
  | .leaf _, κ, _, hy => by
    rw [Tree.classes, times, List.countP_cons, List.countP_nil, decide_eq_true hy]; rfl
  | .branch i kids, κ, h, hy => by
    rw [checkTree] at h
    split at h
    · rename_i hi
      rw [Tree.classes, one_kids hd hi hy h, ite_eq_left (Nat.zero_le _)]
    · cases h
theorem one_kids {d n : Nat} (hd : 0 < d) {qs : List Need} {y : List Nat} : ∀ {kids : Kids} {κ : Class} {i c : Nat}, κ[i]? = some none → In d κ y →
    checkKids d n qs κ i c kids = none → times d y (kids.classes κ i) = if c ≤ at0 y i % d then 1 else 0
  | .nil, κ, i, c, hi, hy, h => by
    rw [checkKids] at h
    split at h
    · cases h
    · rename_i hc
      have := Nat.mod_lt (at0 y i) hd
      rw [ite_eq_right (by omega)]; rfl
  | .cons r t rest, κ, i, c, hi, hy, h => by
    rw [checkKids] at h
    split at h
    · split at h
      · rename_i hr
        split at h
        · cases h
        · rename_i ht
          cases hr
          rw [Kids.classes, times_append, one_kids hd hi hy h]
          by_cases e : at0 y i % d = r
          · rw [one_tree hd ht ((in_fix hi hy).mpr e), ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [none_outside ht fun hb => e ((in_fix hi hy).mp hb)]
            by_cases hl : r ≤ at0 y i % d
            · rw [ite_eq_left hl, ite_eq_left (by omega)]
            · rw [ite_eq_right hl, ite_eq_right (by omega)]
      · cases h
    · cases h
end

/-- **The coverage is exact**: each point of `n` numbers is in exactly one of the leaves of an accepted tree. -/
theorem one_leaf {d : Nat} {qs : List Need} {t : Tree} {y : List Nat} (h : check d y.length qs t = none) : times d y (t.classes (List.replicate y.length none)) = 1 := by
  unfold check at h
  split at h
  · cases h
  · rename_i hd; exact one_tree (Nat.pos_of_ne_zero hd) h (in_open d y)

/-! ## Which unknown is next -/

/-- The open unknowns, counted from `i`, whose coefficient isn't a multiple of `d`. -/
def loose (d i : Nat) : Class → List Int → List Nat
  | none :: κ, a :: cs => if d ∣ a.natAbs then loose d (i + 1) κ cs else i :: loose d (i + 1) κ cs
  | some _ :: κ, _ :: cs => loose d (i + 1) κ cs
  | _, _ => []

theorem grain_of_all {d : Nat} : ∀ {cs : List Int}, (∀ c ∈ cs, d ∣ c.natAbs) → grain d cs = d
  | [], _ => rfl
  | c :: cs, h => by
    show Nat.gcd (grain d cs) c.natAbs = d
    rw [grain_of_all fun c hc => h c (.tail _ hc)]; exact Nat.gcd_eq_left (h c (.head _))

theorem loose_nil {d : Nat} : ∀ {κ : Class} {i : Nat} {cs : List Int}, loose d i κ cs = [] → ∀ c ∈ widen d κ cs, d ∣ c.natAbs
  | none :: κ, i, a :: cs, h, c, hc => by
    rw [loose] at h
    split at h
    · rename_i ha
      cases hc with
      | head => exact ha
      | tail _ hc => exact loose_nil h c hc
    · cases h
  | some _ :: κ, i, a :: cs, h, c, hc => by
    rw [loose] at h
    cases hc with
    | head => exact ⟨a.natAbs, by rw [Int.natAbs_mul, Int.natAbs_natCast]⟩
    | tail _ hc => exact loose_nil h c hc
  | none :: _, _, [], _, _, hc | some _ :: _, _, [], _, _, hc | [], _, [], _, _, hc | [], _, _ :: _, _, _, hc => nomatch hc

/-- The unknowns to fix until the row of a condition says all of it: those of the bound with fewer of them. -/
def due (d : Nat) (κ : Class) : Need → List Nat
  | .row _ => []
  | .parity l u =>
    let ls := loose d 0 κ l.1
    let us := loose d 0 κ u.1
    if us.length < ls.length then us else ls

/-- **Where nothing is due, the row says exactly what the need says.** -/
theorem due_nil {d : Nat} (hd : 0 < d) {κ : Class} {y : List Nat} (hy : In d κ y) {q : Need} (h : due d κ q = []) :
    q.Holds d y ↔ value (partRow d κ q) (squeeze d κ y) ≤ 0 := by
  refine ⟨partRow_holds hd hy, fun hv => ?_⟩
  cases q with
  | row r => have hv : value (inClass d κ r) _ ≤ 0 := (reduce_iff _ _).mp hv; rw [value_inClass hy] at hv; exact hv
  | parity l u =>
    refine partRow_exact hd hy ?_ hv
    unfold due at h
    dsimp only at h
    split at h
    · exact .inr (grain_of_all (loose_nil h))
    · exact .inl (grain_of_all (loose_nil h))

/-- **A point of the rows that fails a need shows an unknown to fix.** So the search never has to give up at such a point. -/
theorem due_of_fail {d : Nat} (hd : 0 < d) {κ : Class} {qs : List Need} {y : List Nat} (hy : In d κ y) (hs : Sol (partRows d κ qs) (squeeze d κ y))
    (hf : ¬ AllHold d qs y) : ∃ q ∈ qs, ¬ q.Holds d y ∧ due d κ q ≠ [] :=
  Decidable.byContradiction fun hn => hf fun q hq => Decidable.byContradiction fun hq' => hn ⟨q, hq, hq', fun h =>
    hq' ((due_nil hd hy h).mpr (consOf_holds.mp hs _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))⟩

/-- The shortest list that isn't empty, the first of them. -/
def shortest : List (List Nat) → List Nat
  | [] => []
  | xs :: rest => let ys := shortest rest; if xs = [] ∨ (ys ≠ [] ∧ ys.length < xs.length) then ys else xs

/-- **The next unknown**: from the condition that is nearest to an exact row, among those that the point fails, or among all without a point. Where every row is
exact and there is no point, the first open unknown: a full class is easier for the finder. -/
def next (d : Nat) (κ : Class) (qs : List Need) (point : Option (List Nat)) : Option Nat :=
  let qs := match point with
    | some y => qs.filter fun (q : Need) => !decide (q.Holds d y)
    | none => qs
  (shortest (qs.map (due d κ))).head? <|> κ.findIdx? Option.isNone

/-! ## The search -/

structure Limits where
  /-- The most classes that are looked at, with some or all remainders fixed. -/
  classes : Nat := 256
  /-- Steps of the simplex method, in all classes together. -/
  work : Nat := 20000
  /-- The largest coefficient that step M30's finder gets. A class with a larger one is split without asking. -/
  size : Nat := 1000
  one : M30Bound.Limits := {}

/-- Why a class has no answer. -/
inductive Why where
  | finder (why : M30Bound.Stop)
  | tooLarge (coefficient : Nat)
  /-- A point of the rows that fails a need, where no unknown is open: an error in this module (`due_of_fail`). -/
  | point
  deriving DecidableEq, Repr

/-- **Why there is no answer.** None of these says anything about the needs. -/
inductive Halt where
  | divisorZero
  | classes
  | work
  /-- All was looked at. This is the first class without an answer, with every remainder fixed, and no other class gave a point. -/
  | open (at_ : Class) (why : Why)
  /-- The tree isn't accepted: an error in this module. -/
  | refused (why : Fault)
  deriving DecidableEq, Repr

/-- What was done. It is no evidence. -/
structure Work where
  classes : Nat
  pivots : Nat
  deriving DecidableEq, Repr

structure State where
  work : Work
  first : Option (Class × Why)

/-- The end before the last class. A point comes with the check of it on the needs. -/
inductive End (d n : Nat) (qs : List Need) where
  | point (y : List Nat) (length : y.length = n) (holds : AllHold d qs y)
  | halt (why : Halt)

/-- The children for `k` remainders from `c` on. There is no list of children if one of them has no tree. -/
def kidsFrom {ε : Type} (f : Nat → State → Except ε (Option Tree × State)) : (k c : Nat) → State → Except ε (Option Kids × State)
  | 0, _, s => .ok (some .nil, s)
  | k + 1, c, s => match f c s with
    | .error e => .error e
    | .ok (t, s) => match kidsFrom f k (c + 1) s with
      | .error e => .error e
      | .ok (ks, s) => .ok (match t, ks with
        | some t, some ks => some (.cons c t ks)
        | _, _ => none, s)

def largest (gs : List Con) : Nat := (rowsOf gs).foldl (fun m r => r.1.foldl (fun m c => max m c.natAbs) m) 0

/-- **The search in a class**, with at most `fuel` more remainders to fix. -/
def explore (lim : Limits) (d n : Nat) (qs : List Need) : (fuel : Nat) → Class → State → Except (End d n qs × Work) (Option Tree × State)
  | fuel, κ, s =>
    if lim.classes ≤ s.work.classes then .error (.halt .classes, s.work)
    else if lim.work ≤ s.work.pivots then .error (.halt .work, s.work)
    else
      let gs := partRows d κ qs
      let size := largest gs
      let split (s : State) (point : Option (List Nat)) (why : Why) : Except (End d n qs × Work) (Option Tree × State) :=
        match fuel, next d κ qs point with
        | fuel + 1, some i => match kidsFrom (fun c => explore lim d n qs fuel (Class.fix κ i c)) d 0 s with
          | .error e => .error e
          | .ok (ks, s) => .ok (ks.map (.branch i), s)
        | _, _ => .ok (none, ⟨s.work, s.first <|> some (κ, why)⟩)
      if lim.size < size then split ⟨⟨s.work.classes + 1, s.work.pivots⟩, s.first⟩ none (.tooLarge size)
      else
        let (r, w) := M30Bound.find { lim.one with pivots := min lim.one.pivots (lim.work - s.work.pivots) } n gs
        let s : State := ⟨⟨s.work.classes + 1, s.work.pivots + w.pivots⟩, s.first⟩
        match r with
        | .excluded D _ => .ok (some (.leaf D), s)
        | .stopped why => split s none (.finder why)
        | .point z .. =>
          let y := unsqueeze d κ z
          if h : y.length = n ∧ AllHold d qs y then .error (.point y h.1 h.2, s.work) else split s (some y) .point

/-- The two answers, each with what was checked, or the reason why there is none. -/
inductive Cover (d n : Nat) (qs : List Need) where
  | point (y : List Nat) (length : y.length = n) (holds : AllHold d qs y)
  | excluded (t : Tree) (ok : check d n qs t = none)
  | stopped (why : Halt)

/-- **The search from the class where all is open.** Its answers don't rest on it: a point is tried on the needs, and the tree goes through `check`. -/
def search (lim : Limits) (d n : Nat) (qs : List Need) : Cover d n qs × Work :=
  if d = 0 then (.stopped .divisorZero, ⟨0, 0⟩)
  else match explore lim d n qs n (List.replicate n none) ⟨⟨0, 0⟩, none⟩ with
    | .error (.point y hl hy, w) => (.point y hl hy, w)
    | .error (.halt why, w) => (.stopped why, w)
    | .ok (some t, s) => match h : check d n qs t with
      | none => (.excluded t h, s.work)
      | some why => (.stopped (.refused why), s.work)
    | .ok (none, s) => (.stopped (match s.first with
      | some (κ, why) => .open κ why
      | none => .classes), s.work)

/-! ## The original rows -/

/-- **Why there is no answer about the rows.** None of these says anything about them. -/
inductive Stop where
  /-- Step M44 doesn't take the unknown out. -/
  | takeOut (why : M36Even.Stop)
  | search (why : Halt)
  /-- The point isn't one of the rows: an error in this module. -/
  | replay
  deriving DecidableEq, Repr

/-- The answers for the rows of `n` unknowns, where the one at `i` was taken out. -/
inductive Reply (n i : Nat) (rows : List Row) where
  | point (y : List Nat) (length : y.length = n) (holds : Holds rows y)
  | excluded (l : Left) (left : takeOutAny n i rows = .ok l) (t : Tree) (ok : check l.magnitude (n - 1) l.needs t = none)
  | stopped (why : Stop)

instance (rows : List Row) (y : List Nat) : Decidable (Holds rows y) := inferInstanceAs (Decidable (∀ r ∈ rows, dot r.1 y + r.2 ≤ 0))

/-- **The unknown at `i` taken out, whatever its coefficients are, and the others searched.** A point gets its hidden number back and is tried on the original rows. -/
def solve (lim : Limits) (n i : Nat) (rows : List Row) : Reply n i rows × Work :=
  match h : takeOutAny n i rows with
  | .error why => (.stopped (.takeOut why), ⟨0, 0⟩)
  | .ok l => match search lim l.magnitude (n - 1) l.needs with
    | (.stopped why, w) => (.stopped (.search why), w)
    | (.excluded t ok, w) => (.excluded l h t ok, w)
    | (.point y .., w) =>
      let full := insertAt i (l.witness y) y
      if hy : full.length = n ∧ Holds rows full then (.point full hy.1 hy.2, w) else (.stopped .replay, w)

/-- **An accepted tree excludes the rows**, whoever made it. -/
theorem rows_sound {n i : Nat} {rows : List Row} {l : Left} (hl : takeOutAny n i rows = .ok l) {t : Tree} (h : check l.magnitude (n - 1) l.needs t = none) :
    ¬ ∃ y : List Nat, y.length = n ∧ Holds rows y := fun ⟨y, hn, hy⟩ => by
  have hi : i < y.length := by rw [hn]; exact (takeOutAny_ok hl).2.1
  refine check_sound h ⟨without i y, by rw [← hn, ← length_without hi, Nat.add_sub_cancel], (takeOutAny_iff hl _).mpr ⟨at0 y i, ?_⟩⟩
  rw [insertAt_without hi]; exact hy

def Reply.excludes {n i : Nat} {rows : List Row} : Reply n i rows → Bool
  | .excluded .. => true
  | _ => false

def Reply.solves {n i : Nat} {rows : List Row} : Reply n i rows → Bool
  | .point .. => true
  | _ => false

theorem Reply.unsolvable {n i : Nat} {rows : List Row} {r : Reply n i rows} (h : r.excludes = true) : ¬ ∃ y : List Nat, y.length = n ∧ Holds rows y := by
  cases r with
  | excluded l left t ok => exact rows_sound left ok
  | point | stopped => cases h

theorem Reply.solvable {n i : Nat} {rows : List Row} {r : Reply n i rows} (h : r.solves = true) : ∃ y : List Nat, y.length = n ∧ Holds rows y := by
  cases r with
  | point y hl hy => exact ⟨y, hl, hy⟩
  | excluded | stopped => cases h

/-! ## The original term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

section Term

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **An accepted tree is an exclusion of the original term**: it has no total value. -/
theorem term_excl {i : Nat} {l : Left} (hl : takeOutAny (system (numIx ρ) 0 e).1 i (rowsOf (system (numIx ρ) 0 e).2) = .ok l)
    {t : Tree} (h : check l.magnitude ((system (numIx ρ) 0 e).1 - 1) l.needs t = none) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, hn, hy⟩ := system_sol (Under.zero ρ) hv hd
  rows_sound hl h ⟨y, hn, rowsOf_holds.mpr hy⟩

/-- **A point is a result**, in the grammar of step M26. -/
theorem solve_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) {i : Nat}
    {r : Reply (system (numIx ρ) 0 e).1 i (rowsOf (system (numIx ρ) 0 e).2)} (h : r.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  let ⟨y, hl, hy⟩ := Reply.solvable h
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr ⟨y, hl, rowsOf_holds.mp hy⟩

end Term

end Cleap.Bridge.M61Partial
