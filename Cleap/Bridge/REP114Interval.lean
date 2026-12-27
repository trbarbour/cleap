import Cleap.Bridge.REP104Upper
import Cleap.Bridge.REP107Fail

/-!
# Cleap.Bridge.REP114Interval: intervals for a count, with the failures that are known (step REP114, an experiment)

doc/TASK-LEAN-AFTER-1033.md, "REP114"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP114.md. Step REP104 bounds a count
from above by what the other value leaves of the world. Step REP107 has assignments that never give a value. Here they are taken
off too.

* `high`: the world, less the other value's count, less the known failures. **`inside`**: the text's count lies between `low`
  and `high`, for any set of failures and any lower bounds, also from different runs.
* **`high_gap`**: what is too much is the failures that aren't known and what the other lower bound misses. `high_best`: nothing
  better follows from the same premises.
* `width`: both intervals are equally wide. **`meet_iff`**: they meet exactly if REP107's certificate holds, and then for both
  values. `Interval.exact?` returns the counts with their proof.
* **`high_none`**, **`high_search`**: REP104's bound is the one without failures. REP107's bound from a search is the one with the
  failures that the search has closed.
* `counted`, **`low_points`**, `counted_apart`, `counted_dead`: the counted assignments as a set. The sets of the two values and
  the failures are disjoint. **`high_points`**: so `high` is a number of assignments, those that are in neither of the two sets.
* **`or_and`**: two sets of failures may overlap. Joined, no assignment is taken off twice.

All numbers are numbers of assignments. An answer of the runtime can stand for many of them, or for none.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP114

open KicsLean Cleap.REP24 Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP107
open Cleap.REP96 (Setting low_below size_all)
open Cleap.REP37 (val val_coherent)
open Cleap.REP104 (Accounts Lower top upper_best)

/-! ## Lists of assignments -/

section Lists

variable {α : Type}

theorem countP_split (p q : α → Bool) (l : List α) :
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

theorem countP_apart {p q : α → Bool} {l : List α} (h : ∀ x, ¬ (p x = true ∧ q x = true)) :
    l.countP p + l.countP q + l.countP (fun x => !(p x || q x)) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := h x
    simp only [List.countP_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

end Lists

/-! ## A result with its proof -/

/-- **What is known of the counts of a text.** An exact result carries its proof, and an interval says that it is one. -/
inductive Interval (text : Bool → Nat) : Type
  | open (low high : Bool → Nat) (h : ∀ v, low v ≤ text v ∧ text v ≤ high v)
  | exact (low : Bool → Nat) (h : ∀ v, low v = text v)

namespace Interval

variable {text : Bool → Nat}

def low : Interval text → Bool → Nat
  | .open l .. | .exact l _ => l

def high : Interval text → Bool → Nat
  | .open _ u _ | .exact u _ => u

theorem holds : ∀ (i : Interval text) (v : Bool), i.low v ≤ text v ∧ text v ≤ i.high v
  | .open _ _ h, v => h v
  | .exact _ h, v => ⟨Nat.le_of_eq (h v), Nat.le_of_eq (h v).symm⟩

/-- **The counts, with the proof that they are right**, if the bounds meet. -/
def exact? : Interval text → Option { l : Bool → Nat // ∀ v, l v = text v }
  | .open .. => none
  | .exact l h => some ⟨l, h⟩

end Interval

section World

variable {W : REP51.World} {P : Refining Ref} {g : Answer Ref → Bool} {text low : Bool → Nat}

/-! ## The interval -/

/-- **The upper bound with known failures.** -/
def high (F : Dead W P) (low : Bool → Nat) (v : Bool) : Nat := REP51.size W [] - low (!v) - F.mass

/-- Assignments of which nothing is known: neither counted nor a known failure. -/
def unknown (F : Dead W P) (low : Bool → Nat) : Nat := REP51.size W [] - (low true + low false + F.mass)

/-- What the text gives for no value, less the failures that are known. -/
def missed (F : Dead W P) (text : Bool → Nat) : Nat := REP51.size W [] - (text true + text false) - F.mass

variable (S : Setting W g P text) (F : Dead W P)

section Bounds
include S

/-- What is counted and what is known to fail fit into the world together. -/
theorem fits (h : Lower text low) : low true + low false + F.mass ≤ REP51.size W [] := by
  have := books S F
  have := h true
  have := h false
  omega

/-- **The interval holds the text's count.** The lower bounds can come from one run and the failures from another. -/
theorem inside (h : Lower text low) (v : Bool) : low v ≤ text v ∧ text v ≤ high F low v :=
  ⟨h v, REP107.upper S F (h (!v))⟩

/-- **What is too much**, exactly: failures that aren't known, and assignments of the other value that weren't counted. -/
theorem high_gap (h : Lower text low) (v : Bool) : high F low v = text v + (missed F text + (text (!v) - low (!v))) := by
  have := books S F
  have := h (!v)
  unfold high missed
  cases v <;> simp only [Bool.not_true, Bool.not_false] at * <;> omega

/-- **Both intervals are equally wide**: by the assignments of which nothing is known. -/
theorem width (h : Lower text low) (v : Bool) : high F low v = low v + unknown F low := by
  have := fits S F h
  unfold high unknown
  cases v <;> simp only [Bool.not_true, Bool.not_false] <;> omega

/-- **The bounds of one value meet exactly if REP107's certificate holds.** So then they meet for the other value too. -/
theorem meet_iff (h : Lower text low) (v : Bool) : low v = high F low v ↔ low true + low false + F.mass = REP51.size W [] := by
  have := fits S F h
  rw [width S F h]
  unfold unknown
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- **Then the lower bounds are the counts**, of both values. -/
theorem met (h : Lower text low) {v : Bool} (hv : low v = high F low v) (w : Bool) : low w = text w :=
  certify S F h ((meet_iff S F h v).mp hv) w

omit S in
/-- More known failures and better lower bounds give a narrower interval. -/
theorem high_mono {F G : Dead W P} {low low' : Bool → Nat} (hF : F.mass ≤ G.mass) (h : ∀ v, low v ≤ low' v) (v : Bool) :
    high G low' v ≤ high F low v := by
  have := h (!v)
  unfold high; omega

/-- What a run counted is a lower bound, at any fuel and budget. -/
theorem lower_count (n budget : Nat) : Lower text (count W g P.run n budget).low := fun v =>
  (S.reached n).elim fun _ hm => hm.2 v ▸ low_below (S.typed n) (S.reads n) hm.1 v

end Bounds

/-- **Nothing better follows from the premises**: for lower bounds and failures that fit into the world, there are counts with
these lower bounds, and with no other failure, that meet the upper bound of `v`. -/
theorem high_best {low : Bool → Nat} (h : low true + low false + F.mass ≤ REP51.size W []) (v : Bool) :
    ∃ text, Accounts (REP51.size W []) text F.mass ∧ Lower text low ∧ text v = high F low v := by
  obtain ⟨text, hA, hL, ht⟩ := upper_best (mass := REP51.size W [] - F.mass) (low := low) (by omega) v
  refine ⟨text, ?_, hL, ht.trans ?_⟩
  · unfold Accounts at *; omega
  · unfold top high; omega

/-! ## The client -/

/-- **The client**: from lower bounds and a set of failures. One comparison decides whether the result is exact. -/
def interval (h : Lower text low) : Interval text :=
  if he : low true + low false + F.mass = REP51.size W [] then .exact low (certify S F h he)
  else .open low (REP114.high F low) (inside S F h)

theorem interval_bounds (h : Lower text low) (v : Bool) :
    (interval S F h).low v = low v ∧ (interval S F h).high v = REP114.high F low v := by
  unfold interval
  split
  · next he => exact ⟨rfl, (meet_iff S F h v).mpr he⟩
  · exact ⟨rfl, rfl⟩

/-- **It is exact exactly if the bounds of one value meet.** -/
theorem interval_exact (h : Lower text low) (v : Bool) :
    (interval S F h).exact?.isSome = true ↔ low v = REP114.high F low v := by
  rw [meet_iff S F h v]
  unfold interval
  split
  · next he => exact ⟨fun _ => he, fun _ => rfl⟩
  · next he => exact ⟨fun h => (nomatch h), fun h => absurd h he⟩

/-! ## The two earlier bounds -/

theorem mass_none : (Dead.none : Dead W P).mass = 0 := by
  unfold Dead.mass Dead.none; exact countP_zero fun _ _ h => nomatch h

/-- **Without failures it is REP104's bound.** -/
theorem high_none (low : Bool → Nat) (v : Bool) : high (Dead.none : Dead W P) low v = top (REP51.size W []) low v := by
  unfold high top; rw [mass_none]; rfl

/-- What a run counted, from the account of the search. -/
theorem low_round (n budget : Nat) (v : Bool) : (count W g P.run n budget).low v =
    REP51.shares W (occurrences g v (round (P.run n Supply.root) (count W g P.run n budget).reply.nodes).1.answers) := by
  obtain ⟨k, _, hr, hk, _⟩ := count_spec W g P.run n budget
  rw [hk]
  show REP51.shares W (occurrences g v (count W g P.run n budget).reply.answers) = _
  rw [hr, (searchAt_round P.run n k).1]
  unfold REP51.shares occurrences
  rw [List.filter_reverse, List.map_reverse, List.sum_reverse]

/-- **With the failures that the search has closed it is REP107's bound**: what was counted, the cut paths and the waiting ones.
-/
theorem high_search (n budget : Nat) (v : Bool) :
    let k := (count W g P.run n budget).reply.nodes
    high (Dead.search S.typed n k) (count W g P.run n budget).low v = (count W g P.run n budget).low v +
      mass W ((round (P.run n Supply.root) k).1.cut ++ (round (P.run n Supply.root) k).2) := by
  intro k
  have h := search_mass S.typed n k
  unfold openPaths at h
  rw [REP59.mass_append, ← shares_two g, ← low_round, ← low_round] at h
  unfold high
  cases v <;> simp only [Bool.not_true, Bool.not_false] <;> omega

/-! ## Sets of assignments -/

/-- **The assignments that a run has counted with `v`**: those of its answers. -/
def counted (g : Answer Ref → Bool) (P : Refining Ref) (n budget : Nat) (v : Bool) (x : Point W) : Bool :=
  ((occurrences g v (round (P.run n Supply.root) (count W g P.run n budget).reply.nodes).1.answers).map Answer.map).any
    (satB (val (assign x)))

include S in
/-- **`low` is their number.** No assignment has two answers, so none is counted twice. -/
theorem low_points (n budget : Nat) (v : Bool) :
    (count W g P.run n budget).low v = (REP41.all (record W)).countP (counted g P n budget v) := by
  rw [low_round, REP59.shares_mass, countP_sum]
  refine (mass_swap (S.typed n) (answers_nodes _ fun a => decide (g a = v))).trans ?_
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  have one := Nat.le_trans (List.Sublist.countP_le (p := satB (val (assign x)))
    (((List.filter_sublist (p := fun a => decide (g a = v))).map Answer.map).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))
    (at_most_one (P.run n Supply.root) (count W g P.run n budget).reply.nodes (val (assign x)))
  unfold counted
  cases ha : List.any _ _ with
  | true =>
    obtain ⟨D, hD, hs⟩ := List.any_eq_true.mp ha
    have : 0 < List.countP (satB (val (assign x))) _ := List.countP_pos_iff.mpr ⟨D, hD, hs⟩
    exact Nat.le_antisymm one this
  | false => exact countP_zero fun D hD hs => List.any_eq_false.mp ha D hD hs

include S in
/-- A counted assignment gives its value, at this fuel. -/
theorem counted_value {n budget : Nat} {v : Bool} {x : Point W} (h : counted g P n budget v x = true) :
    meaning P n x = .value v := by
  obtain ⟨D, hD, hs⟩ := List.any_eq_true.mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
  obtain ⟨ha, hv⟩ := List.mem_filter.mp ha
  unfold meaning
  exact (answer_sem (S.typed n).good _ ha (val_coherent _) ((satB_iff _ _).mp hs)).trans
    ((S.reads n _ a ha _).trans (congrArg _ (of_decide_eq_true hv)))

include S in
/-- **No assignment is counted with both values.** -/
theorem counted_apart (n budget : Nat) (x : Point W) :
    ¬ (counted g P n budget true x = true ∧ counted g P n budget false x = true) := fun ⟨h, h'⟩ =>
  nomatch (counted_value S h).symm.trans (counted_value S h')

include S in
/-- **No counted assignment is a known failure**, wherever the failure is known from: this search, another one, or a proof about
the term. So nothing is taken off twice. -/
theorem counted_dead (n budget : Nat) (v : Bool) (x : Point W) : ¬ (counted g P n budget v x = true ∧ F.has x = true) :=
  fun ⟨h, hF⟩ => F.apart n v x ⟨hF, counted_value S h⟩

include S in
/-- **`high` is a number of assignments**: those that weren't counted with the other value and aren't known to fail. -/
theorem high_points (n budget : Nat) (v : Bool) : high F (count W g P.run n budget).low v =
    (REP41.all (record W)).countP fun x => !(counted g P n budget (!v) x || F.has x) := by
  have h := countP_apart (p := counted g P n budget (!v)) (q := F.has) (l := REP41.all (record W))
    (counted_dead S F n budget (!v))
  unfold high Dead.mass
  rw [low_points S, size_all (S.typed 0).nodup]
  omega

/-! ## Two sets of failures -/

/-- The assignments that are in both. -/
def both (F G : Dead W P) : Dead W P := ⟨fun x => F.has x && G.has x, fun x h => F.never x (Bool.and_eq_true_iff.mp h).1⟩

/-- **The joined set has the sum, less what is in both.** -/
theorem or_and (F G : Dead W P) : (F.or G).mass + (both F G).mass = F.mass + G.mass := countP_split F.has G.has _

/-- To know more never widens the interval. -/
theorem or_left (F G : Dead W P) : F.mass ≤ (F.or G).mass :=
  List.countP_mono_left fun _ _ h => (Bool.or_eq_true _ _).mpr (.inl h)

theorem or_right (F G : Dead W P) : G.mass ≤ (F.or G).mass :=
  List.countP_mono_left fun _ _ h => (Bool.or_eq_true _ _).mpr (.inr h)

/-- Nothing is gained by a set that is known already. -/
theorem or_known {F G : Dead W P} (h : ∀ x, G.has x = true → F.has x = true) : (F.or G).mass = F.mass :=
  congrArg (List.countP · _) (funext fun x => by
    show (F.has x || G.has x) = F.has x
    cases hG : G.has x with
    | false => exact Bool.or_false _
    | true => rw [h x hG]; rfl)

/-- **An assignment that gives a value at some fuel is in no set of failures**, although it may be cut at a smaller one. -/
theorem later_kept {n : Nat} {v : Bool} {x : Point W} (h : meaning P n x = .value v) : F.has x = false :=
  Bool.eq_false_iff.mpr fun hF => F.apart n v x ⟨hF, h⟩

end World

end Cleap.REP114
