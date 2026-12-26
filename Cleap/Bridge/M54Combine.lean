import Cleap.Bridge.M42Thin

/-!
# Cleap.Bridge.M54Combine: a row that follows from several others is left out, with a certificate (step M54, an experiment)

doc/TASK-LEAN-AFTER-654.md M54; doc/reports/REPORT-M54.md. Step M42 leaves a row out beside one other row. Here a certificate names several, with multipliers. It comes
from anywhere and is checked. **No rule of the library and no table reads this module.**

* `Drop`: the place of the row that goes, a positive multiplier for it, and one multiplier for each row that stays. All are natural numbers, so no inequality can be
  turned round. `clear` makes whole numbers from fractions.
* `why?`: the check. The multiple of the row may have no larger coefficient than the sum of the others. That is where the natural lower bounds `0 ≤ x` are used, and what
  is missing in a coefficient is the multiplier of that bound. The constants are compared exactly, or with rounding.
* `why?_sound`: what an accepted certificate says. `thin`: **the deletions one after another**, each checked against the rows that are still there. So two rows can't
  both go because of each other. `thin_iff`: the same solutions, whatever the certificates are.
* `Chain`, `lift`, `run`: as in step M42, with a list of certificates for each link. `run_iff`: exact, with the original rows. `run_lift_same`: the same hidden numbers
  as step M35's. `run_of_run`: where step M35's driver comes to the end, this one does too.
* `contradicts`: with the multiplier 0 for the row the rest can only be a contradiction. That says that there is no solution, which is another claim than a deletion.
-/

namespace Cleap.Bridge.M54Combine

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M35Chain (Stop leaves)
open Cleap.Bridge.M42Thin (atMost dot_atMost holds_cons holds_of_sublist parts_same split_sublist project_sublist NoMore)

/-! ## Sums of rows -/

/-- `l · cs + ds`, where a missing coefficient is 0. -/
def addTimes (l : Nat) : List Int → List Int → List Int
  | [], ds => ds
  | cs, [] => cs.map ((l : Int) * ·)
  | c :: cs, d :: ds => ((l : Int) * c + d) :: addTimes l cs ds

/-- The rows added up, each with its multiplier. -/
def sum : List Nat → List Row → Row
  | l :: ls, r :: rows => let s := sum ls rows; (addTimes l r.1 s.1, (l : Int) * r.2 + s.2)
  | _, _ => ([], 0)

theorem dot_times (l : Int) : ∀ (cs : List Int) (y : List Nat), dot (cs.map (l * ·)) y = l * dot cs y
  | [], _ => (Int.mul_zero l).symm
  | _ :: _, [] => (Int.mul_zero l).symm
  | c :: cs, x :: y => by
    show l * c * (x : Int) + dot (cs.map (l * ·)) y = l * (c * (x : Int) + dot cs y)
    rw [dot_times l cs y, Int.mul_add, Int.mul_assoc]

theorem dot_addTimes (l : Nat) : ∀ (cs ds : List Int) (y : List Nat), dot (addTimes l cs ds) y = (l : Int) * dot cs y + dot ds y
  | [], ds, y => by show dot ds y = (l : Int) * 0 + dot ds y; omega
  | c :: cs, [], y => by
    show dot ((c :: cs).map ((l : Int) * ·)) y = (l : Int) * dot (c :: cs) y + 0
    rw [dot_times, Int.add_zero]
  | _ :: _, _ :: _, [] => by show (0 : Int) = (l : Int) * 0 + 0; omega
  | c :: cs, d :: ds, x :: y => by
    show ((l : Int) * c + d) * (x : Int) + dot (addTimes l cs ds) y = (l : Int) * (c * (x : Int) + dot cs y) + (d * (x : Int) + dot ds y)
    rw [dot_addTimes l cs ds y, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega

/-- **What satisfies the rows satisfies their sum.** -/
theorem sum_holds {y : List Nat} : ∀ {ls : List Nat} {rows : List Row}, Holds rows y → value (sum ls rows) y ≤ 0
  | [], _, _ | _ :: _, [], _ => Int.le_refl 0
  | l :: ls, r :: rows, h => by
    have h := holds_cons.mp h
    have h1 : (l : Int) * value r y ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg l) h.1
    have h2 := sum_holds (ls := ls) h.2
    show dot (addTimes l r.1 (sum ls rows).1) y + ((l : Int) * r.2 + (sum ls rows).2) ≤ 0
    rw [dot_addTimes]
    unfold value at h1 h2
    rw [Int.mul_add] at h1
    omega

/-! ## A certificate for one deletion -/

/-- **Why a row may go.** Rows are counted from 0. -/
structure Drop where
  /-- The place of the row that goes. -/
  place : Nat
  /-- Its multiplier. -/
  times : Nat
  /-- The multipliers of the other rows, in their order. -/
  others : List Nat
  deriving DecidableEq, Repr

inductive Why where
  /-- There is no such row. -/
  | noRow (rows : Nat)
  /-- One multiplier for each row that stays is needed. -/
  | multipliers (needed supplied : Nat)
  /-- The multiplier of the row is 0. The certificate then says nothing about it. -/
  | zero
  /-- The coefficient of this unknown in the multiple of the row is larger than in the sum. -/
  | coefficient (unknown : Nat) (row sum : Int)
  /-- The constants don't fit. -/
  | constant (row sum : Int)
  deriving DecidableEq, Repr

/-- The first place where a coefficient is larger than the other. It is read only where there is one. -/
def firstOver : (j : Nat) → List Int → List Int → Why
  | j, c :: cs, ds => if c ≤ ds.headD 0 then firstOver (j + 1) cs ds.tail else .coefficient j c (ds.headD 0)
  | j, [], ds => .coefficient (j + ds.findIdx (· < 0)) 0 ((ds.find? (· < 0)).getD 0)

/-- The constant of the multiple beside that of the sum. With `rounding` for whole numbers: `times · v < times` says `v ≤ 0`. -/
def fits (rounding : Bool) (times : Nat) (row sum : Int) : Bool := match rounding with
  | false => decide (row ≤ sum)
  | true => decide (row < sum + times)

theorem fits_spec {rounding : Bool} {times : Nat} {row sum : Int} (hm : 0 < times) (h : fits rounding times row sum = true) : row < sum + times := match rounding, h with
  | false, h => by have := of_decide_eq_true h; omega
  | true, h => of_decide_eq_true h

/-- **The check of one deletion**: nothing where it is accepted. -/
def why? (rounding : Bool) (rows : List Row) (d : Drop) : Option Why := match rows[d.place]? with
  | none => some (.noRow rows.length)
  | some r =>
    let stay := rows.eraseIdx d.place
    let s := sum d.others stay
    let cs := r.1.map ((d.times : Int) * ·)
    let k := (d.times : Int) * r.2
    if d.times = 0 then some .zero else
    if d.others.length ≠ stay.length then some (.multipliers stay.length d.others.length) else
    if !atMost cs s.1 then some (firstOver 0 cs s.1) else
    if fits rounding d.times k s.2 then none else some (.constant k s.2)

/-- **What is accepted**, in full. -/
theorem why?_none {rounding : Bool} {rows : List Row} {d : Drop} : why? rounding rows d = none ↔
    ∃ r, rows[d.place]? = some r ∧ 0 < d.times ∧ d.others.length = (rows.eraseIdx d.place).length ∧
      atMost (r.1.map ((d.times : Int) * ·)) (sum d.others (rows.eraseIdx d.place)).1 = true ∧
      fits rounding d.times ((d.times : Int) * r.2) (sum d.others (rows.eraseIdx d.place)).2 = true := by
  constructor
  · intro h
    unfold why? at h
    split at h
    · cases h
    · rename_i r hr
      dsimp only at h
      split at h
      · cases h
      · rename_i hm
        split at h
        · cases h
        · rename_i hl
          split at h
          · cases h
          · rename_i ha
            split at h
            · rename_i hk
              exact ⟨r, hr, Nat.pos_of_ne_zero hm, Decidable.not_not.mp hl, Bool.of_not_eq_false fun e => ha (by rw [e]; rfl), hk⟩
            · cases h
  · rintro ⟨r, hr, hm, hl, ha, hk⟩
    unfold why?
    rw [hr]
    dsimp only
    rw [ite_eq_right (Nat.ne_of_gt hm), ite_eq_right (fun h => h hl), ha, ite_eq_right (fun h => nomatch h), ite_eq_left hk]

/-- **An accepted certificate**: what satisfies the rows that stay satisfies the one that goes. -/
theorem why?_sound {rounding : Bool} {rows : List Row} {d : Drop} (h : why? rounding rows d = none) :
    ∃ r, rows[d.place]? = some r ∧ ∀ y : List Nat, Holds (rows.eraseIdx d.place) y → value r y ≤ 0 := by
  obtain ⟨r, hr, hm, -, ha, hk⟩ := why?_none.mp h
  refine ⟨r, hr, fun y hy => ?_⟩
  have ha := dot_atMost ha y
  rw [dot_times] at ha
  have hs := sum_holds (ls := d.others) hy
  have hk := fits_spec hm hk
  have hv : (d.times : Int) * value r y < d.times * 1 := by
    unfold value at hs ⊢; rw [Int.mul_add]; omega
  have := Int.lt_of_mul_lt_mul_left hv (Int.natCast_nonneg _)
  omega

/-- **An exact certificate is accepted with rounding too.** -/
theorem why?_rounding {rows : List Row} {d : Drop} (h : why? false rows d = none) : why? true rows d = none := by
  obtain ⟨r, hr, hm, hl, ha, hk⟩ := why?_none.mp h
  exact why?_none.mpr ⟨r, hr, hm, hl, ha, decide_eq_true (fits_spec hm hk)⟩

/-! ## Several deletions -/

theorem holds_erase {y : List Nat} : ∀ {rows : List Row} {i : Nat} {r : Row}, rows[i]? = some r → (Holds rows y ↔ value r y ≤ 0 ∧ Holds (rows.eraseIdx i) y)
  | [], _, _, h => nomatch h
  | s :: rows, 0, r, h => by cases h; exact holds_cons
  | s :: rows, i + 1, r, h => by
    show Holds (s :: rows) y ↔ value r y ≤ 0 ∧ Holds (s :: rows.eraseIdx i) y
    rw [holds_cons, holds_cons, holds_erase (rows := rows) (i := i) h]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩

/-- **The deletions one after another**, up to the first that isn't accepted. Each is about the rows that are there at that moment. -/
def thin (rounding : Bool) : List Drop → List Row → List Row
  | [], rows => rows
  | d :: ds, rows => if why? rounding rows d = none then thin rounding ds (rows.eraseIdx d.place) else rows

/-- The first that isn't accepted, with its number and the reason. -/
def refused? (rounding : Bool) : (after : Nat) → List Drop → List Row → Option (Nat × Why)
  | _, [], _ => none
  | after, d :: ds, rows => match why? rounding rows d with
    | some w => some (after, w)
    | none => refused? rounding (after + 1) ds (rows.eraseIdx d.place)

/-- **The same solutions**, in natural numbers, whatever the certificates are. -/
theorem thin_iff (rounding : Bool) : ∀ (ds : List Drop) (rows : List Row) (y : List Nat), Holds (thin rounding ds rows) y ↔ Holds rows y
  | [], _, _ => Iff.rfl
  | d :: ds, rows, y => by
    unfold thin
    split
    · rename_i h
      obtain ⟨r, hr, hs⟩ := why?_sound h
      rw [thin_iff rounding ds, holds_erase hr]
      exact ⟨fun h => ⟨hs y h, h⟩, fun h => h.2⟩
    · exact Iff.rfl

theorem erase_sublist : ∀ (rows : List Row) (i : Nat), (rows.eraseIdx i).Sublist rows
  | [], _ => .slnil
  | r :: rows, 0 => .cons r (List.Sublist.refl rows)
  | r :: rows, i + 1 => .cons_cons r (erase_sublist rows i)

/-- **What is left is some of the rows, as they were and in their order.** -/
theorem thin_sublist (rounding : Bool) : ∀ (ds : List Drop) (rows : List Row), (thin rounding ds rows).Sublist rows
  | [], rows => List.Sublist.refl rows
  | d :: ds, rows => by
    unfold thin
    split
    · exact (thin_sublist rounding ds _).trans (erase_sublist rows _)
    · exact List.Sublist.refl rows

/-- **Each row that went follows from those that are left at the end**, and not only from those that were there when it went. -/
theorem thin_support {rounding : Bool} {ds : List Drop} {rows : List Row} {y : List Nat} (h : Holds (thin rounding ds rows) y) : ∀ r ∈ rows, value r y ≤ 0 :=
  (thin_iff rounding ds rows y).mp h

theorem erase_length : ∀ {rows : List Row} {i : Nat} {r : Row}, rows[i]? = some r → (rows.eraseIdx i).length + 1 = rows.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => rfl
  | _ :: rows, _ + 1, _, h => congrArg (· + 1) (erase_length (rows := rows) h)

/-- **Where nothing is refused, each certificate took one row away.** -/
theorem thin_length {rounding : Bool} : ∀ {ds : List Drop} {rows : List Row} {after : Nat}, refused? rounding after ds rows = none →
    (thin rounding ds rows).length + ds.length = rows.length
  | [], _, _, _ => rfl
  | d :: ds, rows, after, h => by
    unfold refused? at h
    split at h
    · cases h
    · rename_i hw
      obtain ⟨r, hr, -⟩ := why?_sound hw
      unfold thin
      rw [ite_eq_left hw]
      have := thin_length h
      have := erase_length hr
      rw [List.length_cons]; omega

/-! ## Fractions -/

/-- A multiplier as a search over the rational numbers finds it. -/
structure Frac where
  num : Nat
  den : Nat
  pos : 0 < den

/-- **The denominators cleared**: for a row with the multiplier 1, its new multiplier and those of the others. -/
def clear (place : Nat) (fs : List Frac) : Drop :=
  let d := fs.foldr (fun f d => f.den * d) 1
  ⟨place, d, fs.map fun f => f.num * (d / f.den)⟩

theorem den_dvd : ∀ {fs : List Frac}, ∀ f ∈ fs, f.den ∣ fs.foldr (fun f d => f.den * d) 1
  | _ :: _, _, .head _ => Nat.dvd_mul_right _ _
  | _ :: _, f, .tail _ h => Nat.dvd_trans (den_dvd f h) (Nat.dvd_mul_left _ _)

/-- **They are the same proportions**: the new multiplier over that of the row is the fraction. And the multiplier of the row is positive. -/
theorem clear_spec (place : Nat) (fs : List Frac) :
    0 < (clear place fs).times ∧ ∀ f ∈ fs, f.num * ((clear place fs).times / f.den) * f.den = f.num * (clear place fs).times := by
  refine ⟨?_, fun f hf => by rw [Nat.mul_assoc]; exact congrArg _ (Nat.div_mul_cancel (den_dvd f hf))⟩
  show 0 < fs.foldr (fun f d => f.den * d) 1
  induction fs with
  | nil => exact Nat.one_pos
  | cons f fs ih => exact Nat.mul_pos f.pos ih

/-! ## The multiplier 0 -/

/-- The sum has no coefficient below 0, and a positive constant. -/
def contradicts (ls : List Nat) (rows : List Row) : Bool := atMost [] (sum ls rows).1 && decide (0 < (sum ls rows).2)

/-- **The rows have no solution.** This is no reason to leave one out: it answers the request. -/
theorem contradicts_sound {ls : List Nat} {rows : List Row} (h : contradicts ls rows = true) (y : List Nat) : ¬ Holds rows y := fun hy => by
  have h := Bool.and_eq_true_iff.mp h
  have h1 := dot_atMost h.1 y
  have h2 := of_decide_eq_true h.2
  have h3 := sum_holds (ls := ls) hy
  have h1 : 0 ≤ dot (sum ls rows).1 y := h1
  unfold value at h3; omega

/-! ## Chains with certified deletions -/

/-- **Eliminations one after another, with certified deletions after each.** As step M35's chain otherwise. -/
inductive Chain (R : Bool) : List Row → List Row → Type where
  | done {rows : List Row} : Chain R rows rows
  | take {rows out : List Row} (i : Nat) (p : Parts) (ok : split i 0 rows = .ok p) (ds : List Drop) (rest : Chain R (thin R ds p.project) out) : Chain R rows out

variable {R : Bool} {α β : Type} {rows out : List Row}

/-- The list without the places of the chain. -/
def Chain.forget : {rows out : List Row} → Chain R rows out → List α → List α
  | _, _, .done, xs => xs
  | _, _, .take i _ _ _ rest, xs => rest.forget (without i xs)

/-- **The hidden numbers put back.** The rows that were left out aren't needed: each number is the least for the rows before its elimination. -/
def Chain.lift : {rows out : List Row} → Chain R rows out → List Nat → List Nat
  | _, _, .done, y => y
  | _, _, .take i p _ _ rest, y => let z := rest.lift y; insertAt i (p.witness z) z

def Chain.places : {rows out : List Row} → Chain R rows out → List Nat
  | _, _, .done => []
  | _, _, .take i _ _ _ rest => i :: rest.places

/-- Each place is one of the unknowns of that moment, for `n` at the start and `m` at the end. -/
def Chain.Fits : {rows out : List Row} → Chain R rows out → Nat → Nat → Prop
  | _, _, .done, n, m => n = m
  | _, _, .take i _ _ _ rest, n, m => i < n ∧ rest.Fits (n - 1) m

def Chain.kept (c : Chain R rows out) (n : Nat) : List Nat := c.forget (List.range n)

/-- The numbers of rows after each link: as they are made, and as they are left. -/
def Chain.counts : {rows out : List Row} → Chain R rows out → List (Nat × Nat)
  | _, _, .done => []
  | _, _, .take _ p _ ds rest => (leaves p, (thin R ds p.project).length) :: rest.counts

theorem forget_map (f : α → β) : ∀ {rows out : List Row} (c : Chain R rows out) (xs : List α), c.forget (xs.map f) = (c.forget xs).map f
  | _, _, .done, _ => rfl
  | _, _, .take i _ _ _ rest, xs => by
    show rest.forget (without i (xs.map f)) = _
    rw [M35Chain.without_map, forget_map f rest]; rfl

theorem forget_length : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {xs : List α}, c.Fits n m → xs.length = n →
    (c.forget xs).length = m
  | _, _, .done, _, _, _, h, hl => hl.trans h
  | _, _, .take i _ _ _ rest, _, _, xs, h, hl => forget_length rest h.2 (by
      have := length_without (y := xs) (hl ▸ h.1); omega)

theorem forget_eq_kept (c : Chain R rows out) (y : List Nat) : c.forget y = (c.kept y.length).map (at0 y) := by
  unfold Chain.kept
  rw [← forget_map, M35Chain.at0_map]

theorem lift_length : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {y : List Nat}, c.Fits n m → y.length = m → (c.lift y).length = n
  | _, _, .done, _, _, _, h, hl => hl.trans h.symm
  | _, _, .take i p _ _ rest, n, _, y, h, hl => by
    have hi := h.1
    have := lift_length rest h.2 hl
    show (insertAt i (p.witness (rest.lift y)) (rest.lift y)).length = n
    rw [length_insertAt (by omega), this]; omega

theorem forget_lift : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {y : List Nat}, c.Fits n m → y.length = m → c.forget (c.lift y) = y
  | _, _, .done, _, _, _, _, _ => rfl
  | _, _, .take i p _ _ rest, _, _, y, h, hl => by
    have hi := h.1
    show rest.forget (without i (insertAt i (p.witness (rest.lift y)) (rest.lift y))) = y
    rw [M35Chain.without_insertAt (by rw [lift_length rest h.2 hl]; omega)]
    exact forget_lift rest h.2 hl

/-- **From the end to the start**: the rows that were left out hold as well, and then step M29's witness completes the point. -/
theorem lift_holds : ∀ {rows out : List Row} (c : Chain R rows out) {y : List Nat}, Holds out y → Holds rows (c.lift y)
  | _, _, .done, _, h => h
  | _, _, .take _ p ok _ rest, _, h => (split_iff ok).mpr (p.at_witness ((thin_iff _ _ _ _).mp (lift_holds rest h)))

theorem forget_holds : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {z : List Nat}, c.Fits n m → z.length = n → Holds rows z →
    Holds out (c.forget z)
  | _, _, .done, _, _, _, _, _, h => h
  | _, _, .take i _ ok ds rest, _, _, z, hf, hl, h => by
    have hi' : i < z.length := hl ▸ hf.1
    refine forget_holds rest hf.2 (by have := length_without hi'; omega) ((thin_iff _ _ _ _).mpr ((project_iff ok _).mpr ⟨at0 z i, ?_⟩))
    rw [insertAt_without hi']; exact h

/-! ## The driver -/

/-- There can be deletions before the first elimination too, by the first list. -/
structure Result (R : Bool) (first : List Drop) (rows : List Row) where
  out : List Row
  chain : Chain R (thin R first rows) out

/-- The numbers of rows at the start and after each link: as they are made, and as they are left. -/
def Result.counts {first : List Drop} (r : Result R first rows) : List (Nat × Nat) := (rows.length, (thin R first rows).length) :: r.chain.counts

/-- **Step M35's driver with certified deletions**: `plans` has a list for each elimination, and nothing goes where there is none. The limit is for the rows as they are
made, before any of them goes. -/
def go (R : Bool) (limit : Nat) : (names order : List Nat) → (plans : List (List Drop)) → (after : Nat) → (rows : List Row) → Except Stop ((out : List Row) × Chain R rows out)
  | _, [], _, _, rows => .ok ⟨rows, .done⟩
  | names, x :: order, plans, after, rows =>
    if x ∈ names then
      match ok : split (names.idxOf x) 0 rows with
      | .error why => .error (.unsupported x after why)
      | .ok p =>
        if leaves p ≤ limit then
          match go R limit (names.erase x) order plans.tail (after + 1) (thin R (plans.headD []) p.project) with
          | .error s => .error s
          | .ok r => .ok ⟨r.1, .take (names.idxOf x) p ok (plans.headD []) r.2⟩
        else .error (.rows x after (leaves p))
    else .error (.absent x after)

/-- For the rows of `n` unknowns. In a refusal, the number of the row is among those that are there at that moment. -/
def run (R : Bool) (limit n : Nat) (order : List Nat) (first : List Drop) (plans : List (List Drop)) (rows : List Row) : Except Stop (Result R first rows) :=
  match go R limit (List.range n) order plans 0 (thin R first rows) with
  | .error s => .error s
  | .ok r => .ok ⟨r.1, r.2⟩

variable {limit n : Nat} {order : List Nat} {first : List Drop} {plans : List (List Drop)}

theorem go_of_run {r : Result R first rows} (h : run R limit n order first plans rows = .ok r) : go R limit (List.range n) order plans 0 (thin R first rows) = .ok ⟨r.out, r.chain⟩ := by
  unfold run at h
  split at h
  · cases h
  · rename_i hg; cases h; exact hg

theorem go_spec {limit : Nat} : ∀ {order names : List Nat} {plans : List (List Drop)} {after : Nat} {rows : List Row} {r : (out : List Row) × Chain R rows out},
    go R limit names order plans after rows = .ok r →
    r.2.forget names = order.foldl List.erase names ∧ r.2.Fits names.length (names.length - order.length) ∧ order.length ≤ names.length ∧
      ∀ k ∈ r.2.counts, k.1 ≤ limit ∧ k.2 ≤ k.1
  | [], _, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, Nat.zero_le _, nofun⟩
  | x :: order, names, plans, after, rows, r, h => by
    unfold go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p _
        split at h
        · rename_i hp
          split at h
          · cases h
          · rename_i r' hr
            cases h
            obtain ⟨h1, h2, h3, h4⟩ := go_spec hr
            obtain ⟨hw, hl, hi⟩ := M35Chain.without_idxOf x names hx
            have hl : (names.erase x).length = names.length - 1 := by omega
            rw [hl] at h2 h3
            refine ⟨?_, ⟨hi, ?_⟩, by rw [List.length_cons]; omega, List.forall_mem_cons.mpr ⟨⟨hp, ?_⟩, h4⟩⟩
            · show r'.2.forget (without (names.idxOf x) names) = _
              rw [hw]; exact h1
            · rw [List.length_cons, show names.length - (order.length + 1) = names.length - 1 - order.length by omega]; exact h2
            · exact M35Chain.project_length p ▸ (thin_sublist _ _ _).length_le
        · cases h
    · cases h

/-- **The driver is exact, for the original rows**: the last rows hold for some visible numbers exactly when hidden numbers complete them. -/
theorem run_iff {r : Result R first rows} (h : run R limit n order first plans rows = .ok r) {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ (order.foldl List.erase (List.range n)).map (at0 z) = y := by
  obtain ⟨hk, hf, -⟩ := go_spec (go_of_run h)
  rw [List.length_range] at hf
  have hk : ∀ z : List Nat, z.length = n → r.chain.forget z = (order.foldl List.erase (List.range n)).map (at0 z) := fun z hz => by
    rw [forget_eq_kept, hz]; exact congrArg _ hk
  constructor
  · intro ho
    have hl := lift_length r.chain hf hy
    exact ⟨r.chain.lift y, hl, (thin_iff _ _ _ _).mp (lift_holds r.chain ho), by rw [← hk _ hl]; exact forget_lift r.chain hf hy⟩
  · rintro ⟨z, hl, hz, e⟩
    rw [← e, ← hk z hl]
    exact forget_holds r.chain hf hl ((thin_iff _ _ _ _).mpr hz)

/-- **The map from visible to complete solutions**: it gives a solution of the original rows, and it doesn't touch the visible numbers. -/
theorem run_lift {r : Result R first rows} (h : run R limit n order first plans rows = .ok r) {y : List Nat} (hy : y.length = n - order.length) (ho : Holds r.out y) :
    (r.chain.lift y).length = n ∧ Holds rows (r.chain.lift y) ∧ r.chain.forget (r.chain.lift y) = y := by
  have hf := (go_spec (go_of_run h)).2.1
  rw [List.length_range] at hf
  exact ⟨lift_length r.chain hf hy, (thin_iff _ _ _ _).mp (lift_holds r.chain ho), forget_lift r.chain hf hy⟩

/-- **The sizes**: no list of rows was longer than the limit when it was made. -/
theorem run_counts {r : Result R first rows} (h : run R limit n order first plans rows = .ok r) : ∀ k ∈ r.chain.counts, k.1 ≤ limit ∧ k.2 ≤ k.1 :=
  (go_spec (go_of_run h)).2.2.2

/-- **The same visible relation as step M35's**, where both come to the end, with orders that take out the same unknowns. -/
theorem run_same {limit' : Nat} {order' : List Nat} {r : Result R first rows} {r' : M35Chain.Result rows} (hp : order.Perm order')
    (h : run R limit n order first plans rows = .ok r) (h' : M35Chain.run limit' n order' rows = .ok r') {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ Holds r'.out y := by
  rw [run_iff h hy, M35Chain.run_iff h' (hp.length_eq ▸ hy), M35Chain.run_kept h', M35Chain.erase_all_perm hp]

/-- **Two orders, with any deletions, leave the same visible relation.** -/
theorem run_perm {R' : Bool} {limit' : Nat} {order' : List Nat} {first' : List Drop} {plans' : List (List Drop)} {r : Result R first rows} {r' : Result R' first' rows} (hp : order.Perm order')
    (h : run R limit n order first plans rows = .ok r) (h' : run R' limit' n order' first' plans' rows = .ok r') {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ Holds r'.out y := by
  rw [run_iff h hy, run_iff h' (hp.length_eq ▸ hy), M35Chain.erase_all_perm hp]

theorem go_lift {limit limit' : Nat} : ∀ {order names : List Nat} {plans : List (List Drop)} {after after' : Nat} {rows rows' : List Row} {r : M35Chain.Result rows}
    {r' : (out : List Row) × Chain R rows' out}, (∀ y, Holds rows' y ↔ Holds rows y) → M35Chain.go limit names order after rows = .ok r →
    go R limit' names order plans after' rows' = .ok r' → ∀ {y : List Nat}, Holds r.out y → r'.2.lift y = r.chain.lift y
  | [], _, _, _, _, _, _, _, _, _, h, h', _, _ => by cases h; cases h'; rfl
  | x :: order, names, plans, after, after', rows, rows', r, r', he, h, h', y, hy => by
    unfold M35Chain.go at h
    unfold go at h'
    split at h
    · rename_i hx
      rw [ite_eq_left hx] at h'
      split at h
      · cases h
      · rename_i p hp
        split at h
        · split at h
          · cases h
          · rename_i r₁ hr
            cases h
            split at h'
            · cases h'
            · rename_i p' hp'
              split at h'
              · split at h'
                · cases h'
                · rename_i r₂ hr'
                  cases h'
                  have hs := parts_same hp hp' he
                  have e := go_lift (fun y => (thin_iff _ _ _ y).trans (hs y).1) hr hr' hy
                  have hz := M35Chain.lift_holds r₁.chain hy
                  show insertAt _ (p'.witness (r₂.2.lift y)) (r₂.2.lift y) = insertAt _ (p.witness (r₁.chain.lift y)) (r₁.chain.lift y)
                  rw [e, (hs _).2 hz]
              · cases h'
        · cases h
    · cases h

/-- **The same map from visible to complete solutions as step M35's**, for the same order: not only some completion, but the same numbers. -/
theorem run_lift_same {limit' : Nat} {r : M35Chain.Result rows} {r' : Result R first rows} (h : M35Chain.run limit n order rows = .ok r)
    (h' : run R limit' n order first plans rows = .ok r') {y : List Nat} (hy : Holds r.out y) : r'.chain.lift y = r.chain.lift y :=
  go_lift (fun y => thin_iff _ _ rows y) h (go_of_run h') hy

/-! ## No order is lost -/

theorem go_take {limit x after : Nat} {names order : List Nat} {rows : List Row} {p : Parts} (hx : x ∈ names) (hp : split (names.idxOf x) 0 rows = .ok p)
    (hl : leaves p ≤ limit) {plans : List (List Drop)} {r : (out : List Row) × Chain R (thin R (plans.headD []) p.project) out}
    (h : go R limit (names.erase x) order plans.tail (after + 1) (thin R (plans.headD []) p.project) = .ok r) :
    go R limit names (x :: order) plans after rows = .ok ⟨r.1, .take (names.idxOf x) p hp (plans.headD []) r.2⟩ := by
  unfold go
  rw [ite_eq_left hx]
  split
  · rename_i he; rw [hp] at he; cases he
  · rename_i q hq
    have : p = q := Except.ok.inj (hp.symm.trans hq)
    subst this
    rw [ite_eq_left hl, h]

theorem go_of_go {limit : Nat} : ∀ {order names : List Nat} (plans : List (List Drop)) {after : Nat} {rows rows' : List Row} {r : M35Chain.Result rows}, rows'.Sublist rows →
    M35Chain.go limit names order after rows = .ok r → ∃ r' : (out : List Row) × Chain R rows' out, go R limit names order plans after rows' = .ok r' ∧
      NoMore (r'.2.counts.map Prod.fst) r.chain.counts ∧ r'.1.length ≤ r.out.length
  | [], _, _, _, _, _, _, hs, h => by cases h; exact ⟨⟨_, .done⟩, rfl, .nil, hs.length_le⟩
  | x :: order, names, plans, after, rows, rows', r, hs, h => by
    unfold M35Chain.go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i hl
          split at h
          · cases h
          · rename_i r₁ hr
            cases h
            obtain ⟨p', h1, h2, h3, h4⟩ := split_sublist (j' := 0) hs hp
            have hps := project_sublist h2 h3 h4
            have hle : leaves p' ≤ leaves p := by rw [← M35Chain.project_length, ← M35Chain.project_length]; exact hps.length_le
            obtain ⟨r', g1, g2, g3⟩ := go_of_go plans.tail ((thin_sublist _ (plans.headD []) _).trans hps) hr
            exact ⟨⟨r'.1, .take _ p' h1 _ r'.2⟩, go_take hx h1 (Nat.le_trans hle hl) g1, .cons hle g2, g3⟩
        · cases h
    · cases h

/-- **Where step M35's driver comes to the end, this one does too**, whatever goes, and with the same limit. After each link it has made at most as many rows,
and at most as many are left at the end. The other direction is false: a row that goes can be the one that stops step M35. -/
theorem run_of_run {r : M35Chain.Result rows} (h : M35Chain.run limit n order rows = .ok r) :
    ∃ r' : Result R first rows, run R limit n order first plans rows = .ok r' ∧ NoMore (r'.chain.counts.map Prod.fst) r.chain.counts ∧ r'.out.length ≤ r.out.length := by
  obtain ⟨r', h1, h2, h3⟩ := go_of_go (R := R) plans (thin_sublist _ first rows) h
  exact ⟨⟨r'.1, r'.2⟩, by unfold run; rw [h1], h2, h3⟩

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

/-- **The values of the term, from the last rows**, as in step M35: its result is the first unknown, and the order doesn't take that out. -/
theorem derives_iff_visible {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (hf : FirstResult ρ e = true)
    {r : Result R first (rowsOf (system (numIx ρ) 0 e).2)} (h : run R limit (system (numIx ρ) 0 e).1 order first plans (rowsOf (system (numIx ρ) 0 e).2) = .ok r)
    (hk : (order.foldl List.erase (List.range (system (numIx ρ) 0 e).1)).head? = some 0) {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) :
    Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 1 = (system (numIx ρ) 0 e).1 - order.length ∧ Holds r.out (m :: ys) := by
  obtain ⟨ks, hks⟩ : ∃ ks, order.foldl List.erase (List.range (system (numIx ρ) 0 e).1) = 0 :: ks := by
    cases hc : order.foldl List.erase (List.range (system (numIx ρ) 0 e).1) with
    | nil => rw [hc] at hk; cases hk
    | cons k ks => rw [hc] at hk; cases hk; exact ⟨ks, rfl⟩
  constructor
  · intro hd
    obtain ⟨y, m', h1, h2, -, h3, h4⟩ := equation_sol (Under.zero ρ) hv hd (first_result hf).2
    rw [hm] at h3; cases h3
    rw [dot_first_only] at h4
    have hl : ((0 :: ks).map (at0 y)).length = (system (numIx ρ) 0 e).1 - order.length := by
      have hs := go_spec (go_of_run h)
      rw [List.length_map, ← hks, ← hs.1, forget_length r.chain hs.2.1 rfl, List.length_range]
    refine ⟨ks.map (at0 y), hl, ?_⟩
    have := (run_iff h hl).mpr ⟨y, h1, rowsOf_holds.mpr h2, by rw [hks]⟩
    rwa [List.map_cons, show at0 y 0 = m by omega] at this
  · rintro ⟨ys, hl, h1⟩
    obtain ⟨z, hz, hh, he⟩ := (run_iff h (y := m :: ys) hl).mp h1
    rw [hks, List.map_cons] at he
    exact (reachOk_sound (reachOk_of_first hf hm hz (rowsOf_holds.mp hh) (List.cons.inj he).1)).derives

end Cleap.Bridge.M54Combine
