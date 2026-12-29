import Cleap.Tests.REP148Single

/-!
# Cleap.Tests.REP148Counts: how many three lists are left (step REP148)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP148.md. The three extra lists are those of `REP148Charge`, and
`candidate` of `REP148Single` is the check. Two of the lists may be equal, and also all three.

* `kept`: the 321 lists with a charge of 202 or more. `three kept`: each three of them once, whatever their order, also with
  repetition.
* **`Early.listed`**: the extra lists are, in some order, one of these that passes the check.
* **`charged`**: 268,729 of them have a charge of 4,242 or more together. **`candidates`**, **`by_size`**: 13,269 pass the
  check, and how many fields their lists have.
* The kernel counts in one run: `first` adds a number with one bit for each three, in one of 14 columns of 32 bits.
  `digit` reads a column. The entries are sorted, so that the innermost loop can stop early (`third_eq`).
* Controls. `repeated`: a word that comes twice passes, also read backwards. `bad_rank`: three lists with enough charge, of
  which only one is left without `0`, with places that are not among the 38. `light`: too little charge.
-/

namespace Cleap.Tests.REP148

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Absent (Word Upto)
open Cleap.Tests.REP141 (places)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## All choices of three -/

section
variable {β γ : Type}

/-- Each two members once, also one with itself. -/
def two : List β → List (β × β)
  | [] => []
  | y :: l => (y :: l).map (y, ·) ++ two l

/-- Each three members once. -/
def three : List β → List (β × β × β)
  | [] => []
  | x :: l => (two (x :: l)).map (x, ·) ++ three l

theorem two_mem {x y : β} : ∀ {l : List β}, x ∈ l → y ∈ l → (x, y) ∈ two l ∨ (y, x) ∈ two l
  | z :: l, hx, hy => by
    have here {y : β} (hy : y ∈ z :: l) : (z, y) ∈ two (z :: l) := List.mem_append_left _ (List.mem_map_of_mem hy)
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .inl (here hy)
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact .inr (here hx)
    · exact (two_mem hx' hy').imp (List.mem_append_right _) (List.mem_append_right _)

/-- **Any three members are there, in some order.** -/
theorem three_mem {x y z : β} : ∀ {l : List β}, x ∈ l → y ∈ l → z ∈ l →
    ∃ a b c, (a, b, c) ∈ three l ∧ [a, b, c].Perm [x, y, z]
  | w :: l, hx, hy, hz => by
    have here {x y : β} (hx : x ∈ w :: l) (hy : y ∈ w :: l) : ∃ a b c, (a, b, c) ∈ three (w :: l) ∧ [a, b, c].Perm [w, x, y] :=
      (two_mem hx hy).elim (fun h => ⟨w, x, y, List.mem_append_left _ (List.mem_map_of_mem h), .refl _⟩)
        fun h => ⟨w, y, x, List.mem_append_left _ (List.mem_map_of_mem h), (List.Perm.swap ..).cons w⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact here hy hz
    rcases List.mem_cons.mp hy with rfl | hy'
    · obtain ⟨a, b, c, h, p⟩ := here hx hz
      exact ⟨a, b, c, h, p.trans (.swap ..)⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · obtain ⟨a, b, c, h, p⟩ := here hx hy
      exact ⟨a, b, c, h, p.trans (List.perm_append_comm (l₁ := [_]) (l₂ := [x, y]))⟩
    · obtain ⟨a, b, c, h, p⟩ := three_mem hx' hy' hz'
      exact ⟨a, b, c, List.mem_append_right _ h, p⟩

theorem two_map {f : β → γ} : ∀ {l : List β}, two (l.map f) = (two l).map fun t => (f t.1, f t.2)
  | [] => rfl
  | y :: l => by
    show (f y :: l.map f).map (f y, ·) ++ two (l.map f) = ((y :: l).map (y, ·) ++ two l).map _
    rw [two_map, List.map_append, List.map_map, ← List.map_cons, List.map_map]; rfl

theorem three_map {f : β → γ} : ∀ {l : List β}, three (l.map f) = (three l).map fun t => (f t.1, f t.2.1, f t.2.2)
  | [] => rfl
  | x :: l => by
    show (two ((x :: l).map f)).map (f x, ·) ++ three (l.map f) = ((two (x :: l)).map (x, ·) ++ three l).map _
    rw [three_map, two_map, List.map_append, List.map_map, List.map_map]; rfl

theorem two_length : ∀ {l : List β}, (two l).length ≤ l.length * l.length
  | [] => Nat.le_refl 0
  | y :: l => by
    have := two_length (l := l)
    show ((y :: l).map (y, ·) ++ two l).length ≤ (l.length + 1) * (l.length + 1)
    rw [List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.mul_add]
    omega

theorem three_length : ∀ {l : List β} {n : Nat}, l.length ≤ n → (three l).length ≤ l.length * (n * n)
  | [], _, _ => Nat.zero_le _
  | x :: l, n, h => by
    have a := two_length (l := x :: l)
    have b := Nat.mul_le_mul h h
    have c := three_length (l := l) (n := n) (Nat.le_of_succ_le h)
    show ((two (x :: l)).map (x, ·) ++ three l).length ≤ (l.length + 1) * (n * n)
    rw [List.length_append, List.length_map, Nat.add_mul]
    omega

/-! ## Sums and their digits -/

/-- The sum of `f` over a list. -/
noncomputable def sum (f : β → Nat) (l : List β) : Nat := List.rec 0 (fun x _ n => Nat.add (f x) n) l

theorem sum_cons {f : β → Nat} {x : β} {l : List β} : sum f (x :: l) = f x + sum f l := rfl

theorem sum_append {f : β → Nat} : ∀ {l k : List β}, sum f (l ++ k) = sum f l + sum f k
  | [], _ => (Nat.zero_add _).symm
  | x :: l, k => by rw [List.cons_append, sum_cons, sum_cons, sum_append, Nat.add_assoc]

theorem sum_map {f : γ → Nat} {g : β → γ} : ∀ {l : List β}, sum f (l.map g) = sum (fun x => f (g x)) l
  | [] => rfl
  | x :: _ => congrArg (f (g x) + ·) sum_map

theorem sum_filter {f : β → Nat} {p : β → Bool} : ∀ {l : List β}, sum f (l.filter p) = sum (fun x => bif p x then f x else 0) l
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons, sum_cons, ← sum_filter]
    cases p x with
    | true => rfl
    | false => exact (Nat.zero_add _).symm

/-- How many members have the key `j`. -/
def times (key : β → Nat) (j : Nat) (l : List β) : Nat := (l.filter fun x => Nat.beq (key x) j).length

/-- A bit in the column of the key. -/
def bitOf (n : Nat) : Nat := 2 ^ (32 * n)

theorem parts {p q : β → Bool} (h : ∀ x, q x = !p x) : ∀ {l : List β}, (l.filter p).length + (l.filter q).length = l.length
  | [] => rfl
  | x :: l => by
    have := parts h (l := l)
    rw [List.filter_cons, List.filter_cons, List.length_cons, h x]
    cases p x with
    | true => exact (Nat.add_right_comm ..).trans (congrArg (· + 1) this)
    | false => exact congrArg (· + 1) this

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem columns {key : β → Nat} {j : Nat} : ∀ {l : List β}, ∃ low high, sum (fun x => bitOf (key x)) l =
    low + 2 ^ (32 * j) * (times key j l + 2 ^ 32 * high) ∧ low * 2 ^ 32 ≤ l.length * 2 ^ (32 * j)
  | [] => ⟨0, 0, by show 0 = _; simp [times], by simp⟩
  | x :: l => by
    obtain ⟨low, high, e, h⟩ := columns (key := key) (j := j) (l := l)
    rw [sum_cons, e]
    have t : times key j (x :: l) = (bif Nat.beq (key x) j then 1 else 0) + times key j l := by
      unfold times
      rw [List.filter_cons]
      cases Nat.beq (key x) j with
      | true => exact Nat.add_comm _ 1
      | false => exact (Nat.zero_add _).symm
    rw [t, List.length_cons, Nat.add_mul, Nat.one_mul]
    generalize times key j l = n
    generalize hB : 2 ^ (32 * j) = B at h ⊢
    rcases Nat.lt_trichotomy (key x) j with l₁ | e₁ | l₁
    · have ne : Nat.beq (key x) j = false := beq_ne (Nat.ne_of_lt l₁)
      refine ⟨bitOf (key x) + low, high, by rw [ne]; show _ = _ + B * (0 + n + _); rw [Nat.zero_add, Nat.add_assoc], ?_⟩
      have : bitOf (key x) * 2 ^ 32 ≤ B := by
        rw [← hB]; unfold bitOf; rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (Nat.le_succ 1) (by omega)
      rw [Nat.add_mul]; exact Nat.add_comm (l.length * B) B ▸ Nat.add_le_add this h
    · subst e₁
      refine ⟨low, high, ?_, by omega⟩
      rw [Nat.beq_refl]
      show bitOf (key x) + _ = _ + B * (1 + n + _)
      rw [Nat.add_assoc 1, Nat.mul_add B 1, Nat.mul_one, ← hB]; unfold bitOf; omega
    · have ne : Nat.beq (key x) j = false := beq_ne (Nat.ne_of_gt l₁)
      obtain ⟨d, hd⟩ : ∃ d, key x = j + 1 + d := ⟨key x - (j + 1), by omega⟩
      refine ⟨low, high + 2 ^ (32 * d), ?_, by omega⟩
      have : bitOf (key x) = B * (2 ^ 32 * 2 ^ (32 * d)) := by
        rw [← hB]; unfold bitOf; rw [hd, ← Nat.pow_add, ← Nat.pow_add]
        exact congrArg _ (by omega)
      rw [ne, this]
      show _ = low + B * (0 + n + _)
      rw [Nat.zero_add, Nat.mul_add (2 ^ 32), ← Nat.add_assoc n, Nat.mul_add B (n + _)]
      omega

/-- **A column says how many members have its key**, if there are fewer than `2 ^ 32` members. -/
theorem digit {key : β → Nat} {l : List β} (h : l.length < 2 ^ 32) (j : Nat) :
    times key j l = sum (fun x => bitOf (key x)) l / 2 ^ (32 * j) % 2 ^ 32 := by
  obtain ⟨low, high, e, b⟩ := columns (key := key) (j := j) (l := l)
  have p : 0 < 2 ^ (32 * j) := Nat.pow_pos (by decide)
  have hl : low < 2 ^ (32 * j) := by
    refine Nat.lt_of_not_le fun n => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right (2 ^ 32) n) b) ?_)
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_le h (Nat.le_refl _) p) (Nat.mul_comm ..)
  rw [e, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hl, Nat.zero_add, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (List.length_filter_le ..) h)).symm

end

/-! ## The entries -/

/-- What is counted about a list: its charge, its points for `0` and `6`, and `0`, `1` or `4` for four, five or six fields. -/
structure Entry where
  charge : Nat
  zero : Nat
  six : Nat
  size : Nat

/-- `0`, `1` or `4` for four, five or six fields. Sums of three such numbers are different for different lengths. -/
def code (n : Nat) : Nat := bif Nat.beq n 4 then 0 else bif Nat.beq n 5 then 1 else 4

/-- The entry of a list. -/
def entry (v : Word) : Entry := ⟨(charge v).toNat, points 0 v, points 6 v, code v.length⟩

/-- Puts a list before all with a smaller charge. -/
def insert (e : Entry × Word) : List (Entry × Word) → List (Entry × Word)
  | [] => [e]
  | x :: l => bif Nat.ble x.1.charge e.1.charge then e :: x :: l else x :: insert e l

/-- The lists with a charge of 202 or more and their entries, the greatest charge first. -/
def ranked : List (Entry × Word) := ((long.map fun v => (entry v, v)).filter fun e => Nat.ble 202 e.1.charge).foldr insert []

/-- These lists. -/
def kept : List Word := ranked.map (·.2)

theorem insert_perm {e : Entry × Word} : ∀ {l : List (Entry × Word)}, (insert e l).Perm (e :: l)
  | [] => .refl _
  | x :: l => by
    unfold insert
    cases Nat.ble x.1.charge e.1.charge with
    | true => exact .refl _
    | false => exact (insert_perm.cons x).trans (.swap ..)

theorem sort_perm : ∀ {l : List (Entry × Word)}, (l.foldr insert []).Perm l
  | [] => .refl _
  | _ :: _ => insert_perm.trans (sort_perm.cons _)

theorem mem_ranked {x : Entry × Word} : x ∈ ranked ↔ x.2 ∈ long ∧ x.1 = entry x.2 ∧ 202 ≤ charge x.2 := by
  unfold ranked
  rw [sort_perm.mem_iff, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, h⟩
    have := (charge_range hv).1
    have h : 202 ≤ (charge v).toNat := Nat.le_of_ble_eq_true h
    exact ⟨hv, rfl, by show 202 ≤ charge v; omega⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨x.2, h₁, Prod.ext h₂.symm rfl⟩, ?_⟩
    rw [h₂]
    exact Nat.ble_eq_true_of_le (show 202 ≤ (charge x.2).toNat by omega)

theorem mem_kept {v : Word} : v ∈ kept ↔ v ∈ long ∧ 202 ≤ charge v := by
  unfold kept
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(mem_ranked.mp hx).1, (mem_ranked.mp hx).2.2⟩
  · exact fun ⟨a, b⟩ => ⟨(entry v, v), mem_ranked.mpr ⟨a, rfl, b⟩, rfl⟩

/-- The greatest charge comes first. -/
def Sorted (l : List Entry) : Prop := l.Pairwise fun x y => y.charge ≤ x.charge

/-- A check of this. -/
def sorted : List Entry → Bool
  | x :: y :: l => Nat.ble y.charge x.charge && sorted (y :: l)
  | _ => true

theorem sorted_iff : ∀ {l : List Entry}, sorted l = true → Sorted l
  | [], _ => .nil
  | [_], _ => List.pairwise_cons.mpr ⟨nofun, .nil⟩
  | x :: y :: l, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    have ih := sorted_iff h₂
    have h₁ := Nat.le_of_ble_eq_true h₁
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h₁
    · exact Nat.le_trans ((List.pairwise_cons.mp ih).1 z hz) h₁

/-- The entries. -/
def entries : List Entry := ranked.map (·.1)

/-- **There are 321 such lists**, all different. -/
theorem kept_count : entries.length = 321 ∧ sorted entries = true := by decide +kernel

theorem kept_nodup : kept.Nodup := by
  have d : long.Nodup := (seqs_nodup 6 (by decide)).sublist List.filter_sublist
  refine List.pairwise_map.mpr ?_
  have P := (sort_perm (l := (long.map fun v => (entry v, v)).filter fun e => Nat.ble 202 e.1.charge))
  refine (P.symm.pairwise ?_ fun h => Ne.symm h)
  have q : (long.map fun v => (entry v, v)).Pairwise fun x y => x.2 ≠ y.2 := List.pairwise_map.mpr d
  exact q.sublist List.filter_sublist

/-! ## The count -/

/-- Whether three entries have enough charge. -/
def enough (t : Entry × Entry × Entry) : Bool := Nat.ble 4242 (t.1.charge + t.2.1.charge + t.2.2.charge)

/-- Whether they have enough points. -/
def fine (t : Entry × Entry × Entry) : Bool :=
  Nat.ble 2 (t.1.zero + t.2.1.zero + t.2.2.zero) && Nat.ble 2 (t.1.six + t.2.1.six + t.2.2.six)

/-- The column: the sum of the codes, or 13 without enough points. -/
def key (t : Entry × Entry × Entry) : Nat := bif fine t then t.1.size + t.2.1.size + t.2.2.size else 13

/-- What the third entry adds, if it comes with enough charge. -/
noncomputable def add (a b c : Nat) (x : Entry) : Nat :=
  Nat.pow 2 (Nat.mul 32 (when% (Nat.ble a x.zero) (when% (Nat.ble b x.six) (Nat.add c x.size) 13) 13))

/-- The innermost loop. It ends at the first entry that has too little charge. -/
noncomputable def third (a b c need : Nat) (l : List Entry) : Nat :=
  List.rec 0 (fun x _ n => when% (Nat.ble need x.charge) (Nat.add (add a b c x) n) 0) l

/-- For the second entry, and all that follow. -/
noncomputable def second (x : Entry) (l : List Entry) : Nat := List.rec 0 (fun y l n =>
  Nat.add (third (Nat.sub 2 (Nat.add x.zero y.zero)) (Nat.sub 2 (Nat.add x.six y.six)) (Nat.add x.size y.size)
    (Nat.sub 4242 (Nat.add x.charge y.charge)) (y :: l)) n) l

/-- **The count.** -/
noncomputable def first (l : List Entry) : Nat := List.rec 0 (fun x l n => Nat.add (second x (x :: l)) n) l

/-- What three entries add. -/
def value (t : Entry × Entry × Entry) : Nat := bif enough t then bitOf (key t) else 0

theorem ble_sub {a b n : Nat} : Nat.ble (n - a) b = Nat.ble n (a + b) := by
  cases e : Nat.ble n (a + b) with
  | true => exact Nat.ble_eq_true_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.le_of_ble_eq_true e))
  | false =>
    cases f : Nat.ble (n - a) b with
    | false => rfl
    | true => rw [Nat.ble_eq_true_of_le (Nat.sub_le_iff_le_add'.mp (Nat.le_of_ble_eq_true f))] at e; cases e

theorem third_eq {x y : Entry} : ∀ {l : List Entry}, Sorted l →
    third (2 - (x.zero + y.zero)) (2 - (x.six + y.six)) (x.size + y.size) (4242 - (x.charge + y.charge)) l =
      sum (fun z => value (x, y, z)) l
  | [], _ => rfl
  | z :: l, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    have ih := third_eq (x := x) (y := y) h₂
    show (when% (Nat.ble (4242 - (x.charge + y.charge)) z.charge) (Nat.add (add _ _ _ z) (third _ _ _ _ l)) 0 : Nat) = _
    rw [ih, sum_cons, ble_sub]
    have e : enough (x, y, z) = Nat.ble 4242 (x.charge + y.charge + z.charge) := rfl
    cases c : Nat.ble 4242 (x.charge + y.charge + z.charge) with
    | true =>
      refine congrArg (· + sum (fun z => value (x, y, z)) l) ?_
      unfold value
      rw [e, c]
      show Nat.pow 2 (Nat.mul 32 _) = 2 ^ (32 * _)
      refine congrArg (fun n => 2 ^ (32 * n)) ?_
      show (when% (Nat.ble (2 - (x.zero + y.zero)) z.zero) (when% (Nat.ble (2 - (x.six + y.six)) z.six) _ 13) 13 : Nat) =
        bif Nat.ble 2 (x.zero + y.zero + z.zero) && Nat.ble 2 (x.six + y.six + z.six) then _ else 13
      rw [ble_sub, ble_sub]
      cases Nat.ble 2 (x.zero + y.zero + z.zero) <;> cases Nat.ble 2 (x.six + y.six + z.six) <;> rfl
    | false =>
      have small {w : Entry} (hw : w.charge ≤ z.charge) : value (x, y, w) = 0 := by
        have : enough (x, y, w) = false := by
          cases d : enough (x, y, w) with
          | false => rfl
          | true =>
            have d : 4242 ≤ x.charge + y.charge + w.charge := Nat.le_of_ble_eq_true d
            rw [Nat.ble_eq_true_of_le (show 4242 ≤ x.charge + y.charge + z.charge by omega)] at c; cases c
        unfold value; rw [this]; rfl
      have rest : ∀ {l : List Entry}, (∀ w ∈ l, w.charge ≤ z.charge) → sum (fun w => value (x, y, w)) l = 0 := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons w l ih =>
          intro h
          rw [sum_cons, small (h w (.head _)), ih fun v hv => h v (.tail _ hv)]
      rw [small (Nat.le_refl _), rest h₁]

theorem second_eq {x : Entry} : ∀ {l : List Entry}, Sorted l → second x l = sum (fun t => value (x, t)) (two l)
  | [], _ => rfl
  | y :: l, h => by
    have ih := second_eq (x := x) (List.pairwise_cons.mp h).2
    show third _ _ _ _ (y :: l) + second x l = sum _ ((y :: l).map (y, ·) ++ two l)
    rw [sum_append, sum_map, ih]
    exact congrArg (· + _) (third_eq h)

theorem first_eq : ∀ {l : List Entry}, Sorted l → first l = sum value (three l)
  | [], _ => rfl
  | x :: l, h => by
    have ih := first_eq (List.pairwise_cons.mp h).2
    show second x (x :: l) + first l = sum _ ((two (x :: l)).map (x, ·) ++ three l)
    rw [sum_append, sum_map, ih, second_eq h]

/-- How many three lists have each key. The last number is for those without enough points. -/
def found : List Nat := [7, 94, 455, 78, 435, 3799, 0, 0, 8401, 0, 0, 0, 0, 255460]

/-- A number with these columns. -/
def written : List Nat → Nat
  | [] => 0
  | n :: l => n + 2 ^ 32 * written l

set_option maxRecDepth 100000 in
/-- **The kernel's count.** -/
theorem counted : first entries = written found := by decide +kernel

/-! ## What the count says -/

attribute [local irreducible] ranked kept entries long

/-- The entries of three lists. -/
def facts (t : Word × Word × Word) : Entry × Entry × Entry := (entry t.1, entry t.2.1, entry t.2.2)

theorem entries_eq : entries = kept.map entry := by
  unfold entries kept
  rw [List.map_map]
  exact List.map_congr_left fun _ h => (mem_ranked.mp h).2.1

section
variable {β : Type}

theorem mem_two {t : β × β} : ∀ {l : List β}, t ∈ two l → t.1 ∈ l ∧ t.2 ∈ l
  | _ :: _, h => (List.mem_append.mp h).elim
    (fun h => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact ⟨.head _, hy⟩)
    fun h => (mem_two h).imp (.tail _) (.tail _)

theorem mem_three {t : β × β × β} : ∀ {l : List β}, t ∈ three l → t.1 ∈ l ∧ t.2.1 ∈ l ∧ t.2.2 ∈ l
  | _ :: _, h => (List.mem_append.mp h).elim
    (fun h => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact ⟨.head _, mem_two hy⟩)
    fun h => (mem_three h).imp (.tail _) (.imp (.tail _) (.tail _))

end

/-- The three lists have a charge of 4,242 or more together. -/
def heavy (t : Word × Word × Word) : Bool := decide (4242 ≤ charge t.1 + charge t.2.1 + charge t.2.2)

/-- They pass the whole check. -/
def passes (t : Word × Word × Word) : Bool := candidate t.1 t.2.1 t.2.2

theorem enough_facts {t : Word × Word × Word} (h : t ∈ three kept) : enough (facts t) = heavy t := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_three h
  have a := (mem_kept.mp h₁).2
  have b := (mem_kept.mp h₂).2
  have c := (mem_kept.mp h₃).2
  unfold enough heavy
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  show 4242 ≤ (charge _).toNat + (charge _).toNat + (charge _).toNat ↔ _
  constructor <;> intro h <;> omega

theorem passes_facts {t : Word × Word × Word} : passes t = (heavy t && fine (facts t)) := by
  show (heavy t && (Nat.ble 2 _ && (Nat.ble 2 _ && true))) = _
  rw [Bool.and_true]; rfl

theorem key_least (t : Entry × Entry × Entry) (h : fine t = false) : key t = 13 := by unfold key; rw [h]; rfl

/-- The entries of the three lists with enough charge. -/
def pool : List (Entry × Entry × Entry) := ((three kept).filter heavy).map facts

theorem pool_eq : pool = (three entries).filter enough := by
  unfold pool
  rw [entries_eq, three_map, List.filter_map]
  exact congrArg _ (List.filter_congr fun _ h => (enough_facts h).symm)

theorem pool_sum : sum (fun t => bitOf (key t)) pool = written found := by
  rw [pool_eq, sum_filter, ← counted]
  exact (first_eq (sorted_iff kept_count.2)).symm

theorem pool_small : pool.length < 2 ^ 32 - 1 := by
  rw [pool_eq]
  refine Nat.lt_of_le_of_lt (List.length_filter_le ..) (Nat.lt_of_le_of_lt (three_length (Nat.le_refl _)) ?_)
  rw [kept_count.1]; decide

theorem bitOf_mod (n : Nat) : bitOf n % (2 ^ 32 - 1) = 1 := by
  unfold bitOf
  rw [Nat.pow_mul, Nat.pow_mod, show 2 ^ 32 % (2 ^ 32 - 1) = 1 by decide, Nat.one_pow]

/-- Each member adds one, also if the columns are not told apart. -/
theorem sum_mod {β : Type} {key : β → Nat} : ∀ {l : List β},
    sum (fun x => bitOf (key x)) l % (2 ^ 32 - 1) = l.length % (2 ^ 32 - 1)
  | [] => rfl
  | x :: l => by rw [sum_cons, Nat.add_mod, bitOf_mod, sum_mod, Nat.add_mod_mod, List.length_cons, Nat.add_comm]

/-- **268,729 choices of three have enough charge.** -/
theorem charged : ((three kept).filter heavy).length = 268729 := by
  have h := sum_mod (key := key) (l := pool)
  rw [pool_sum, Nat.mod_eq_of_lt pool_small] at h
  exact (List.length_map ..).symm.trans (h.symm.trans (by decide +kernel))

/-- The three lists that pass the check. -/
def picked : List (Word × Word × Word) := (three kept).filter passes

theorem picked_eq : picked = ((three kept).filter heavy).filter fun t => fine (facts t) := by
  unfold picked
  rw [List.filter_filter]
  exact List.filter_congr fun _ _ => passes_facts.trans (Bool.and_comm ..)

/-- The sum of the codes. -/
def codes (t : Word × Word × Word) : Nat := code t.1.length + code t.2.1.length + code t.2.2.length

theorem code_le (n : Nat) : code n ≤ 4 := by
  unfold code
  cases Nat.beq n 4 <;> cases Nat.beq n 5 <;> decide

theorem column (j : Nat) : (((three kept).filter heavy).filter fun t => Nat.beq (key (facts t)) j).length =
    written found / 2 ^ (32 * j) % 2 ^ 32 := by
  have h := digit (key := key) (l := pool) (Nat.lt_of_lt_of_le pool_small (Nat.sub_le ..)) j
  rw [pool_sum] at h
  rw [← h]
  unfold times pool
  rw [List.filter_map, List.length_map]; rfl

theorem sized {j : Nat} (hj : j < 13) : (picked.filter fun t => Nat.beq (codes t) j).length =
    written found / 2 ^ (32 * j) % 2 ^ 32 := by
  rw [picked_eq, List.filter_filter, ← column]
  refine congrArg _ (List.filter_congr fun t _ => ?_)
  cases f : fine (facts t) with
  | true =>
    have : key (facts t) = codes t := by unfold key; rw [f]; rfl
    rw [Bool.and_true, this]
  | false => rw [Bool.and_false, key_least _ f, beq_ne (Nat.ne_of_gt hj)]

/-- How many lists there are for each three lengths, with their codes. -/
def sizes : List (List Nat × Nat × Nat) := [([4, 4, 4], 0, 7), ([4, 4, 5], 1, 94), ([4, 4, 6], 4, 435), ([4, 5, 5], 2, 455),
  ([4, 5, 6], 5, 3799), ([4, 6, 6], 8, 8401), ([5, 5, 5], 3, 78), ([5, 5, 6], 6, 0), ([5, 6, 6], 9, 0), ([6, 6, 6], 12, 0)]

theorem sizes_found : ∀ e ∈ sizes, sum code e.1 = e.2.1 ∧ e.2.1 < 13 ∧ written found / 2 ^ (32 * e.2.1) % 2 ^ 32 = e.2.2 := by
  decide +kernel

/-- **How many of them have which lengths.** The sum of the codes gives the lengths (`code_sums`). -/
theorem by_size : ∀ e ∈ sizes, (picked.filter fun t => Nat.beq (codes t) (sum code e.1)).length = e.2.2 := by
  intro e he
  obtain ⟨h₁, h₂, h₃⟩ := sizes_found e he
  rw [h₁]
  exact (sized h₂).trans h₃

theorem key_most (t : Word × Word × Word) : Nat.beq (key (facts t)) 13 = !fine (facts t) := by
  cases f : fine (facts t) with
  | false => rw [key_least _ f]; rfl
  | true =>
    refine beq_ne ?_
    have : key (facts t) = codes t := by unfold key; rw [f]; rfl
    have a := code_le t.1.length; have b := code_le t.2.1.length; have c := code_le t.2.2.length
    rw [this]; unfold codes; omega

/-- The rest, for any list. The kernel would try to evaluate the numbers of the actual one. -/
theorem rest {β : Type} {l k : List β} {p q : β → Bool} {a b c : Nat} (h : ∀ x, q x = !p x) (e : k = l.filter p)
    (hl : l.length = a + b) (hq : (l.filter q).length = c) (hc : c = b) : k.length = a := by
  have := parts h (l := l)
  rw [← e, hl, hq, hc] at this
  exact Nat.add_right_cancel this

/-- **13,269 pass the check.** -/
theorem candidates : picked.length = 13269 :=
  rest (b := 255460) key_most picked_eq charged (column 13) (by decide +kernel)

/-- The number of times that `n` is among three lengths. -/
def among (n : Nat) (l : List Nat) : Nat := (l.filter (Nat.beq n)).length

/-- **The codes tell the lengths**, up to their order. -/
theorem code_sums : ∀ a ∈ [4, 5, 6], ∀ b ∈ [4, 5, 6], ∀ c ∈ [4, 5, 6], ∀ x ∈ [4, 5, 6], ∀ y ∈ [4, 5, 6], ∀ z ∈ [4, 5, 6],
    code a + code b + code c = code x + code y + code z → ∀ n ∈ [4, 5, 6], among n [a, b, c] = among n [x, y, z] := by
  decide +kernel

/-! ## The extra lists of a table -/

theorem sum_perm {β : Type} {f : β → Nat} {l k : List β} (h : l.Perm k) : sum f l = sum f k := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (f x + ·) ih
  | swap x y l => exact Nat.add_left_comm ..
  | trans _ _ a b => exact a.trans b

theorem candidate_perm {a b c p q r : Word} (h : [a, b, c].Perm [p, q, r]) : candidate a b c = candidate p q r := by
  have hc := total_perm (f := charge) h
  have e : charge a + charge b + charge c = charge p + charge q + charge r := by
    have t (x y z : Word) : total charge [x, y, z] = charge x + charge y + charge z := by
      show charge x + (charge y + (charge z + 0)) = _
      omega
    rw [← t, ← t, hc]
  have pt (n : Nat) : points n a + points n b + points n c = points n p + points n q + points n r :=
    (Nat.add_assoc ..).trans ((sum_perm (f := points n) h).trans (Nat.add_assoc ..).symm)
  unfold candidate
  rw [e]
  refine congrArg _ ?_
  show (Nat.ble 2 _ && (Nat.ble 2 _ && true)) = (Nat.ble 2 _ && (Nat.ble 2 _ && true))
  rw [pt, pt]

/-- **The three extra lists are among the 13,269**, in some order. -/
theorem Early.listed {ws : List Word} {p q r : Word} (h : Early ws p q r) :
    ∃ a b c, (a, b, c) ∈ picked ∧ [a, b, c].Perm [p, q, r] := by
  have k {a : Word} (ha : a ∈ [p, q, r]) : a ∈ kept := mem_kept.mpr ⟨h.in_long ha, (h.charges.2 a ha).1⟩
  obtain ⟨a, b, c, m, e⟩ := three_mem (k (.head _)) (k (.tail _ (.head _))) (k (.tail _ (.tail _ (.head _))))
  exact ⟨a, b, c, List.mem_filter.mpr ⟨m, (candidate_perm e).trans h.candidate⟩, e⟩

/-- **For the other template, read backwards.** -/
theorem Late.listed {ws : List Word} {p q r : Word} (h : Late ws p q r) :
    ∃ a b c, (a, b, c) ∈ picked ∧ [a, b, c].Perm [REP94.flip p, REP94.flip q, REP94.flip r] := h.flip.listed

/-! ## Controls -/

/-- Two equal lists can pass, as here for the first template and for the other one. -/
theorem repeated : candidate [0, 1, 2, 3, 6, 4] [0, 1, 2, 3, 6, 4] [4, 3, 2, 1] = true ∧
    candidate (REP94.flip [2, 0, 3, 4, 5, 6]) (REP94.flip [2, 0, 3, 4, 5, 6]) (REP94.flip [5, 4, 3, 2]) = true := by decide +kernel

/-- **One bad rank refuses.** The charge 5,579 is enough. Without `0` only `24316` is left, with the places `13205`, which are
not among the 38. For the field `6` all is well. -/
theorem bad_rank : charge [0, 1, 2, 3, 6, 4] + charge [2, 4, 3, 1, 6] + charge [3, 4, 0, 1, 2] = 5579 ∧
    [2, 4, 3, 1, 6].map (rank 0) = [1, 3, 2, 0, 5] ∧ [1, 3, 2, 0, 5] ∉ places ∧
    points 6 [0, 1, 2, 3, 6, 4] + points 6 [2, 4, 3, 1, 6] + points 6 [3, 4, 0, 1, 2] = 2 ∧
    candidate [0, 1, 2, 3, 6, 4] [2, 4, 3, 1, 6] [3, 4, 0, 1, 2] = false := by decide +kernel

/-- Enough places don't help without enough charge: only one of these three has any. -/
theorem light : candidate [0, 1, 2, 3, 6, 4] [1, 2, 3, 4] [1, 2, 3, 4] = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP148.gap' depends on axioms: [propext] -/
#guard_msgs in #print axioms gap
/-- info: 'Cleap.Tests.REP148.gap_late' depends on axioms: [propext] -/
#guard_msgs in #print axioms gap_late
/-- info: 'Cleap.Tests.REP148.range' depends on axioms: [propext] -/
#guard_msgs in #print axioms range
/-- info: 'Cleap.Tests.REP148.mem_long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_long
/-- info: 'Cleap.Tests.REP148.charge_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms charge_range
/-- info: 'Cleap.Tests.REP148.balance_charge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms balance_charge
/-- info: 'Cleap.Tests.REP148.Early.in_long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.in_long
/-- info: 'Cleap.Tests.REP148.Early.tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.tight
/-- info: 'Cleap.Tests.REP148.Early.sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.sum
/-- info: 'Cleap.Tests.REP148.Early.charges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.charges
/-- info: 'Cleap.Tests.REP148.rank_eq' does not depend on any axioms -/
#guard_msgs in #print axioms rank_eq
/-- info: 'Cleap.Tests.REP148.points_with' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms points_with
/-- info: 'Cleap.Tests.REP148.points_without' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms points_without
/-- info: 'Cleap.Tests.REP148.points_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms points_place
/-- info: 'Cleap.Tests.REP148.template_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms template_runs
/-- info: 'Cleap.Tests.REP148.Early.four_long' depends on axioms: [propext] -/
#guard_msgs in #print axioms Early.four_long
/-- info: 'Cleap.Tests.REP148.Early.order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.order
/-- info: 'Cleap.Tests.REP148.Early.some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.some
/-- info: 'Cleap.Tests.REP148.Early.alone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.alone
/-- info: 'Cleap.Tests.REP148.Early.points' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.points
/-- info: 'Cleap.Tests.REP148.Early.candidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.candidate
/-- info: 'Cleap.Tests.REP148.surplus_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms surplus_back
/-- info: 'Cleap.Tests.REP148.mem_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_flip
/-- info: 'Cleap.Tests.REP148.flip_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flip_flip
/-- info: 'Cleap.Tests.REP148.Late.flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Late.flip
/-- info: 'Cleap.Tests.REP148.Late.candidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Late.candidate
/-- info: 'Cleap.Tests.REP148.two_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_mem
/-- info: 'Cleap.Tests.REP148.three_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_mem
/-- info: 'Cleap.Tests.REP148.two_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms two_map
/-- info: 'Cleap.Tests.REP148.three_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms three_map
/-- info: 'Cleap.Tests.REP148.two_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_length
/-- info: 'Cleap.Tests.REP148.three_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_length
/-- info: 'Cleap.Tests.REP148.sum_cons' does not depend on any axioms -/
#guard_msgs in #print axioms sum_cons
/-- info: 'Cleap.Tests.REP148.sum_append' does not depend on any axioms -/
#guard_msgs in #print axioms sum_append
/-- info: 'Cleap.Tests.REP148.sum_map' does not depend on any axioms -/
#guard_msgs in #print axioms sum_map
/-- info: 'Cleap.Tests.REP148.sum_filter' depends on axioms: [propext] -/
#guard_msgs in #print axioms sum_filter
/-- info: 'Cleap.Tests.REP148.parts' depends on axioms: [propext] -/
#guard_msgs in #print axioms parts
/-- info: 'Cleap.Tests.REP148.beq_ne' does not depend on any axioms -/
#guard_msgs in #print axioms beq_ne
/-- info: 'Cleap.Tests.REP148.columns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms columns
/-- info: 'Cleap.Tests.REP148.digit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms digit
/-- info: 'Cleap.Tests.REP148.insert_perm' does not depend on any axioms -/
#guard_msgs in #print axioms insert_perm
/-- info: 'Cleap.Tests.REP148.sort_perm' does not depend on any axioms -/
#guard_msgs in #print axioms sort_perm
/-- info: 'Cleap.Tests.REP148.mem_ranked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_ranked
/-- info: 'Cleap.Tests.REP148.mem_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_kept
/-- info: 'Cleap.Tests.REP148.sorted_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms sorted_iff
/-- info: 'Cleap.Tests.REP148.kept_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms kept_count
/-- info: 'Cleap.Tests.REP148.kept_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kept_nodup
/-- info: 'Cleap.Tests.REP148.ble_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms ble_sub
/-- info: 'Cleap.Tests.REP148.third_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms third_eq
/-- info: 'Cleap.Tests.REP148.second_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms second_eq
/-- info: 'Cleap.Tests.REP148.first_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms first_eq
/-- info: 'Cleap.Tests.REP148.counted' depends on axioms: [propext] -/
#guard_msgs in #print axioms counted
/-- info: 'Cleap.Tests.REP148.entries_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms entries_eq
/-- info: 'Cleap.Tests.REP148.mem_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_two
/-- info: 'Cleap.Tests.REP148.mem_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_three
/-- info: 'Cleap.Tests.REP148.enough_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms enough_facts
/-- info: 'Cleap.Tests.REP148.passes_facts' depends on axioms: [propext] -/
#guard_msgs in #print axioms passes_facts
/-- info: 'Cleap.Tests.REP148.key_least' does not depend on any axioms -/
#guard_msgs in #print axioms key_least
/-- info: 'Cleap.Tests.REP148.pool_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pool_eq
/-- info: 'Cleap.Tests.REP148.pool_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pool_sum
/-- info: 'Cleap.Tests.REP148.pool_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pool_small
/-- info: 'Cleap.Tests.REP148.bitOf_mod' depends on axioms: [propext] -/
#guard_msgs in #print axioms bitOf_mod
/-- info: 'Cleap.Tests.REP148.sum_mod' depends on axioms: [propext] -/
#guard_msgs in #print axioms sum_mod
/-- info: 'Cleap.Tests.REP148.charged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms charged
/-- info: 'Cleap.Tests.REP148.picked_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms picked_eq
/-- info: 'Cleap.Tests.REP148.code_le' does not depend on any axioms -/
#guard_msgs in #print axioms code_le
/-- info: 'Cleap.Tests.REP148.column' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms column
/-- info: 'Cleap.Tests.REP148.sized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sized
/-- info: 'Cleap.Tests.REP148.sizes_found' does not depend on any axioms -/
#guard_msgs in #print axioms sizes_found
/-- info: 'Cleap.Tests.REP148.by_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms by_size
/-- info: 'Cleap.Tests.REP148.key_most' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms key_most
/-- info: 'Cleap.Tests.REP148.rest' depends on axioms: [propext] -/
#guard_msgs in #print axioms rest
/-- info: 'Cleap.Tests.REP148.candidates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms candidates
/-- info: 'Cleap.Tests.REP148.code_sums' does not depend on any axioms -/
#guard_msgs in #print axioms code_sums
/-- info: 'Cleap.Tests.REP148.sum_perm' does not depend on any axioms -/
#guard_msgs in #print axioms sum_perm
/-- info: 'Cleap.Tests.REP148.candidate_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms candidate_perm
/-- info: 'Cleap.Tests.REP148.Early.listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Early.listed
/-- info: 'Cleap.Tests.REP148.Late.listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Late.listed
/-- info: 'Cleap.Tests.REP148.repeated' depends on axioms: [propext] -/
#guard_msgs in #print axioms repeated
/-- info: 'Cleap.Tests.REP148.bad_rank' depends on axioms: [propext] -/
#guard_msgs in #print axioms bad_rank
/-- info: 'Cleap.Tests.REP148.light' depends on axioms: [propext] -/
#guard_msgs in #print axioms light

end Cleap.Tests.REP148
