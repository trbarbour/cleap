import Cleap.Tests.REP141Sizes
import Cleap.Tests.REP150Five

/-!
# Cleap.Tests.REP150Six: one absent list of three fields (step REP150)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP150.md. This module uses `Cleap.Bridge.REP150Learn` and
`Cleap.Bridge.REP150Kinds` as another study would.

* **`no_near`**: a table for six fields doesn't lack a list `p` of three fields and another list of three or four, if one or two
  fields of this other list aren't in `p`. The kernel checks certificates for 42 lists, and `four_none` for two more.
* **`with_three`**: so if one of three absent lists for seven fields has three fields, the two others have five each: these three and
  the four others, two in each. **`sizes`**: six more triples of lengths are out, and 17 of the 23 of step REP141 are left.
* `kinds`: 175 pairs of `0, 1, 2` and another list, up to names, reading backwards and exchange. `counted`: 44 are refuted here,
  11 are possible (**`possible`**), and 120 are open.
* Controls. **`five_possible`**: with five fields two of the refuted pairs are possible. `lost_step`, `wrong_step`:
  certificates with a mistake are refused. `wrong_turn`: a renaming that moves an absent list is refused.
-/

namespace Cleap.Tests.REP150

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Open.Learn Pairs
open Absent (Word)
open REP141 (face_length three_sizes)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false

/-! ## The lists that are refuted -/

/-- The lists of the certificates. -/
def searched : List Word := [
  [0, 1, 3], [0, 2, 3], [0, 3, 2], [0, 3, 4], [1, 0, 3], [1, 2, 3], [1, 3, 0], [1, 3, 4], [2, 1, 3],
  [2, 3, 0], [2, 3, 4], [3, 1, 4], [0, 1, 3, 4], [0, 2, 1, 3], [0, 2, 3, 1], [0, 2, 3, 4], [0, 3, 1, 4], [0, 3, 2, 1],
  [0, 3, 2, 4], [0, 3, 4, 1], [0, 3, 4, 2], [1, 0, 2, 3], [1, 0, 3, 4], [1, 2, 0, 3], [1, 2, 3, 0], [1, 2, 3, 4], [1, 3, 0, 4],
  [1, 3, 2, 0], [1, 3, 2, 4], [1, 3, 4, 0], [2, 0, 1, 3], [2, 0, 3, 4], [2, 1, 0, 3], [2, 1, 3, 0], [2, 1, 3, 4], [2, 3, 0, 4],
  [2, 3, 1, 4], [2, 3, 4, 0], [3, 0, 1, 4], [3, 0, 2, 4], [3, 1, 0, 4], [3, 2, 0, 4]]

theorem searched_none : ∀ u ∈ searched, ∀ ws, ¬ Lacks ws [[0, 1, 2], u] (List.range 6) := by
  simp only [searched, List.forall_mem_cons]
  exact ⟨no013, no023, no032, no034, no103, no123, no130, no134, no213, no230, no234, no314, no0134,
    no0213, no0231, no0234, no0314, no0321, no0324, no0341, no0342, no1023, no1034, no1203, no1230, no1234,
    no1304, no1320, no1324, no1340, no2013, no2034, no2103, no2130, no2134, no2304, no2314, no2340, no3014,
    no3024, no3104, no3204, nofun⟩

/-- The other two have the three fields in their order and one more. -/
def longer : List Word := [[0, 1, 2, 3], [0, 1, 3, 2]]

/-- For these, four fields are enough. The kernel tries all choices for the demands of the two lists. -/
theorem four_none : ∀ u ∈ longer, contexts (List.range 4) [[0, 1, 2], u] [[0, 1, 2], u]
    (asked (List.range 4) [[0, 1, 2], u]) [[[]]] = [] := by decide +kernel

theorem longer_none (u : Word) (hu : u ∈ longer) (ws : List Word) : ¬ Lacks ws [[0, 1, 2], u] (List.range 6) := fun S => by
  have W := S.within (ys := List.range 4) (by decide)
  exact none_of W ((by decide : ∀ u ∈ longer, ∀ g ∈ [[0, 1, 2], u], g.Nodup ∧ ∀ x ∈ g, x ∈ List.range 4) u hu)
    ⟨List.pairwise_singleton _ _, fun v hv => List.mem_singleton.mp hv ▸ W.empty⟩ (four_none u hu)

/-- Three or four fields, one or two of them new. -/
def close (n new : Nat) : Bool := (Nat.beq n 3 || Nat.beq n 4) && (Nat.beq new 1 || Nat.beq new 2)

/-- **The names reduce all lists to these.** There are 87. -/
theorem covered : (neat 6 close).length = 87 ∧ ((neat 6 close).all fun r => decide r.Nodup && r.all (Nat.blt · 6) &&
    (turns 6 r).any fun u => searched.contains u || longer.contains u) = true := by decide +kernel

/-- **With six fields, an absent list `p` of three fields has no absent list near it**: none of three or four fields of which one or
two aren't in `p`. -/
theorem no_near {α : Type} [DecidableEq α] {ws : List (List α)} {xs p r : List α} (S : Lacks ws [p, r] xs) (hx : xs.Nodup)
    (h₆ : xs.length = 6) (hp : p.Nodup) (hr : r.Nodup) (op : ∀ x ∈ p, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs) (h₃ : p.length = 3)
    {f : α → Nat} (hf : ∀ x y, f x = f y → x = y) : close r.length (r.filter fun x => !decide (x ∈ p)).length = false := by
  cases c : close r.length (r.filter fun x => !decide (x ∈ p)).length with
  | false => rfl
  | true =>
  have nd {a : List α} (ha : a.Nodup) : (a.map f).Nodup := nodup_map ha fun x _ y _ => hf x y
  have ov {a : List α} (ha : ∀ x ∈ a, x ∈ xs) : ∀ x ∈ a.map f, x ∈ xs.map f := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (ha y hy)
  have l₃ : (p.map f).length = 3 := (List.length_map _).trans h₃
  have e : ((r.map f).filter fun x => !decide (x ∈ p.map f)).length = (r.filter fun x => !decide (x ∈ p)).length := by
    rw [List.filter_map, List.length_map]
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    show (!decide (f x ∈ p.map f)) = _
    exact congrArg _ (decide_eq_decide.mpr ⟨fun h => by
      obtain ⟨y, hy, e⟩ := List.mem_map.mp h
      exact hf _ _ e ▸ hy, List.mem_map_of_mem⟩)
  obtain ⟨ws', S'⟩ := to_renamed (S.map hf) (nd hx) (nd hp) (nd hr) (ov op) (ov or) l₃
  have m := renamed_neat (nd hx) (nd hp) (nd hr) (ov op) (ov or) l₃ (ok := close) (by rw [e, List.length_map]; exact c)
  rw [List.length_map, h₆] at S' m
  obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp covered.2 _ m)
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨u, hu, h'⟩ := List.any_eq_true.mp h'
  refine (reduce (by decide) (of_decide_eq_true h₁) (fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp h₂ x hx)))
    hu (fun ws => ?_) ws' S').elim
  rcases Bool.or_eq_true_iff.mp h' with h | h
  · exact searched_none u (List.contains_iff_mem.mp h) ws
  · exact longer_none u (List.contains_iff_mem.mp h) ws

/-! ## Seven fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α}

theorem outside (hr : r.Nodup) : r.length ≤ p.length + (r.filter fun x => !decide (x ∈ p)).length := by
  rw [← List.length_append]
  refine length_le_of_nodup hr fun x hx => List.mem_append.mpr ?_
  by_cases c : x ∈ p
  · exact .inl c
  · exact .inr (List.mem_filter.mpr ⟨hx, by rw [decide_eq_false c]; rfl⟩)

/-- One of the others: at least two of its fields are new, and if they are two, it has all of the three. -/
theorem one_side (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h₃ : p.length = 3) :
    2 ≤ (r.filter fun x => !decide (x ∈ p)).length ∧ ((r.filter fun x => !decide (x ∈ p)).length = 2 → 5 ≤ r.length) := by
  have mp : p ∈ [p, q, r] := .head _
  have mr : r ∈ [p, q, r] := .tail _ (.tail _ (.head _))
  obtain ⟨sub, ⟨x, hq, no⟩, ⟨y, hy, no'⟩, _⟩ := three_sizes h hx (by omega) all h₃
  have L := h.at_ hx x
  rw [left_cons_of no, left_cons_not hq, left_cons_of fun hr => no (sub x hq hr)] at L
  have o {a : List α} (hn : x ∉ a) : ∀ z ∈ a, z ∈ without x xs := fun z hz => mem_without.mpr ⟨all z, fun e => hn (e ▸ hz)⟩
  have c := no_near L (hx.sublist List.filter_sublist) (by have := face_length hx all x; exact show (without x xs).length = 6 by omega)
    (h.clean p mp).1 (h.clean r mr).1 (o no) (o fun hr => no (sub x hq hr)) h₃ (f := fun x => Absent.pos x xs)
    fun x y => Absent.pos_inj (all x) (all y)
  have a := outside (p := p) (h.clean r mr).1
  have b := h.three hx mr
  have d : 0 < (r.filter fun x => !decide (x ∈ p)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hy, by rw [decide_eq_false no']; rfl⟩)
  have key : ∀ n ∈ List.range 8, ∀ m ∈ List.range 8, close n m = false → 3 ≤ n → n ≤ 3 + m → 0 < m →
      2 ≤ m ∧ (m = 2 → 5 ≤ n) := by decide
  have u := length_le_of_nodup (h.clean r mr).1 (h.clean r mr).2
  have v := (List.filter_sublist (l := r) (p := fun x => !decide (x ∈ p))).length_le
  exact key _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) c b (h₃ ▸ a) d

/-- **If one of three absent lists has three fields, the two others have five each**: the three, and two of the four others. No
other field is in both. -/
theorem with_three (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h₃ : p.length = 3) :
    q.length = 5 ∧ r.length = 5 ∧ (∀ x ∈ p, x ∈ q ∧ x ∈ r) ∧ ∀ x ∈ q, x ∈ r → x ∈ p := by
  have mp : p ∈ [p, q, r] := .head _
  have mq : q ∈ [p, q, r] := .tail _ (.head _)
  have mr : r ∈ [p, q, r] := .tail _ (.tail _ (.head _))
  have sub := (three_sizes h hx (by omega) all h₃).1
  obtain ⟨a₂, a₅⟩ := one_side h hx h₇ all h₃
  obtain ⟨b₂, b₅⟩ := one_side (h.perm (.cons _ (.swap ..))) hx h₇ all h₃
  have new {a : List α} {x : α} (hx : x ∈ a.filter fun x => !decide (x ∈ p)) : x ∈ a ∧ x ∉ p :=
    ⟨(List.mem_filter.mp hx).1, by
      have h := (List.mem_filter.mp hx).2
      rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h⟩
  have t : (p ++ ((q.filter fun x => !decide (x ∈ p)) ++ r.filter fun x => !decide (x ∈ p))).length ≤ xs.length :=
    length_le_of_nodup (List.nodup_append.mpr ⟨(h.clean p mp).1, List.nodup_append.mpr ⟨(h.clean q mq).1.sublist
      List.filter_sublist, (h.clean r mr).1.sublist List.filter_sublist, fun x hx y hy e =>
        (new hx).2 (sub x (new hx).1 (e ▸ (new hy).1))⟩, fun x hx y hy e => (List.mem_append.mp hy).elim
        (fun hy => (new hy).2 (e ▸ hx)) fun hy => (new hy).2 (e ▸ hx)⟩) fun x _ => all x
  rw [List.length_append, List.length_append] at t
  have side {a : List α} (ha : a.Nodup) (h₅ : 5 ≤ a.length) (e : (a.filter fun x => !decide (x ∈ p)).length = 2) :
      a.length = 5 ∧ ∀ x ∈ p, x ∈ a := by
    have s : a.length = (a.filter fun x => decide (x ∈ p)).length + (a.filter fun x => !decide (x ∈ p)).length :=
      (Rest.split_length _ _).symm
    have n : (a.filter fun x => decide (x ∈ p)).Nodup := ha.sublist List.filter_sublist
    have o : ∀ x ∈ a.filter fun x => decide (x ∈ p), x ∈ p := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have l := length_le_of_nodup n o
    refine ⟨by omega, fun x hx => (List.mem_filter.mp ((same_fields n o (by omega) x).mp hx)).1⟩
  obtain ⟨q₁, q₂⟩ := side (h.clean q mq).1 (b₅ (by omega)) (by omega)
  obtain ⟨r₁, r₂⟩ := side (h.clean r mr).1 (a₅ (by omega)) (by omega)
  exact ⟨q₁, r₁, fun x hx => ⟨q₂ x hx, r₂ x hx⟩, sub⟩

/-- The lengths that are left, the longest first. -/
def sizeList : List (Nat × Nat × Nat) := (5, 5, 3) :: REP141.sizeList.filter fun s => Nat.ble 4 s.2.2

theorem sizeList_eq : sizeList = [(5, 5, 3), (4, 4, 4), (5, 4, 4), (6, 4, 4), (7, 4, 4), (5, 5, 4), (6, 5, 4), (7, 5, 4), (6, 6, 4),
    (7, 6, 4), (7, 7, 4), (5, 5, 5), (6, 5, 5), (7, 5, 5), (6, 6, 5), (7, 6, 5), (6, 6, 6)] := by decide

/-- **The lengths of three absent lists**, if the longest comes first: 17 triples of 23. -/
theorem sizes (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (pq : q.length ≤ p.length)
    (qr : r.length ≤ q.length) : (p.length, q.length, r.length) ∈ sizeList := by
  have m := REP141.sizes h hx h₇ all pq qr
  by_cases c : r.length = 3
  · obtain ⟨a, b, _⟩ := with_three h.turn.turn hx h₇ all c
    rw [a, b, c]; exact List.mem_cons_self
  · have := h.three hx (.tail _ (.tail _ (.head _)))
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m, Nat.ble_eq_true_of_le (by show 4 ≤ r.length; omega)⟩)

end

/-! ## All kinds for six fields -/

/-- Whether the first of two words comes first: the shorter one, or else in alphabetic order. -/
def before (u v : Word) : Bool := Nat.blt u.length v.length || Nat.beq u.length v.length && Nat.ble (Z u) (Z v)
where
  /-- The digits as a number. -/
  Z (u : Word) : Nat := u.foldl (fun n x => 6 * n + x) 0

/-- Another list than `0, 1, 2`, with three fields or more and with a new one: the first of those that names and reading backwards
turn into each other. -/
def kinds : List Word := (neat 6 fun n new => Nat.ble 3 n && Nat.ble 1 new).filter fun r => (turns 6 r).all (before r)

/-- The words whose numbers are the bits of `n`. -/
def words (n : Nat) : List Word := S₆.words.filter fun w => n.testBit (S₆.code w)

/-- Three sets of numbers `f w`: those that are there, those that are there twice, and those that are there three times. -/
def tally (f : Word → Nat) : List Word → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | w :: l => match tally f l with
    | (a, b, c) => (a ||| Open.bit (f w), b ||| (a &&& Open.bit (f w)), c ||| (b &&& Open.bit (f w)))

theorem tally_bits {f : Word → Nat} {i : Nat} : ∀ {l : List Word},
    ((tally f l).1.testBit i = true ↔ 1 ≤ (l.map f).count i) ∧ ((tally f l).2.1.testBit i = true ↔ 2 ≤ (l.map f).count i) ∧
      ((tally f l).2.2.testBit i = true ↔ 3 ≤ (l.map f).count i)
  | [] => by
    show ((0 : Nat).testBit i = true ↔ 1 ≤ 0) ∧ ((0 : Nat).testBit i = true ↔ 2 ≤ 0) ∧ ((0 : Nat).testBit i = true ↔ 3 ≤ 0)
    rw [Nat.zero_testBit]; decide
  | w :: l => by
    obtain ⟨h₁, h₂, h₃⟩ := tally_bits (f := f) (i := i) (l := l)
    show ((_ ||| _ : Nat).testBit i = true ↔ _) ∧ ((_ ||| (_ &&& _) : Nat).testBit i = true ↔ _) ∧
      ((_ ||| (_ &&& _) : Nat).testBit i = true ↔ _)
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true, Bool.or_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, h₁, h₂, h₃, Open.bit_iff, List.map_cons, List.count_cons]
    by_cases e : i = f w
    · rw [ite_eq_left (beq_iff_eq.mpr e.symm)]
      exact ⟨⟨fun _ => Nat.succ_pos _, fun _ => .inr e⟩,
        ⟨fun h => h.elim Nat.le_succ_of_le fun h => Nat.succ_le_succ h.1, fun h => .inr ⟨Nat.le_of_succ_le_succ h, e⟩⟩,
        ⟨fun h => h.elim Nat.le_succ_of_le fun h => Nat.succ_le_succ h.1, fun h => .inr ⟨Nat.le_of_succ_le_succ h, e⟩⟩⟩
    · rw [ite_eq_right fun h => e (beq_iff_eq.mp h).symm]
      exact ⟨⟨fun h => h.elim id (absurd · e), .inl⟩, ⟨fun h => h.elim id (absurd ·.2 e), .inl⟩,
        ⟨fun h => h.elim id (absurd ·.2 e), .inl⟩⟩

/-- What a table is checked for: it lacks exactly these lists. For each field, each word without it comes from one word of the
table, or from two if it also comes from one of the lists, but never from three. -/
def lacksAll (n k : Nat) (gone : List Word) : Bool := n.testBit 0 && Nat.ble k 6 &&
  (S₆.words.all fun w => !n.testBit (S₆.code w) || w.all (Nat.blt · k)) &&
  (gone.all fun g => S₆.words.contains g && !n.testBit (S₆.code g)) &&
  (List.range k).all fun m =>
    match tally (fun w => S₆.code (without m w)) (words n), tally (fun w => S₆.code (without m w)) gone with
    | (a, b, c), (a', b', _) => decide (c = 0 ∧ b = a' ∧ b' = 0) &&
      S₆.words.all fun u => u.contains m || !u.all (Nat.blt · k) || a.testBit (S₆.code u)

theorem lacksAll_iff {n k : Nat} {gone : List Word} (h : lacksAll n k gone = true) : Lacks (words n) gone (List.range k) := by
  unfold lacksAll at h
  obtain ⟨h, h₅⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h₄⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have hk := Nat.le_of_ble_eq_true h₂
  have G := good₆
  have nd : S₆.words.Nodup := (List.pairwise_map.mp (show (S₆.words.map S₆.code).Nodup from
    G.apart ▸ Reuse.nodup_range _)).imp fun h e => h (congrArg _ e)
  have hw {v : Word} (hv : v ∈ words n) : v ∈ S₆.words ∧ n.testBit (S₆.code v) = true := List.mem_filter.mp hv
  have small {x : Nat} (hx : x ∈ List.range k) : x ∈ List.range 6 :=
    List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hx) hk)
  have inw {u : Word} (hu : u.Nodup) (hs : ∀ x ∈ u, x ∈ List.range k) : u ∈ S₆.words :=
    G.all u hu (fun x hx => small (hs x hx)) (length_le_of_nodup hu fun x hx => small (hs x hx))
  refine ⟨List.mem_filter.mpr ⟨inw List.nodup_nil nofun, h₁⟩, nd.sublist List.filter_sublist, fun v hv => (G.only v (hw hv).1).1,
    fun v hv x hx => ?_, fun g hg hv => ?_, fun m hm u hu hs => ?_⟩
  · have := List.all_eq_true.mp h₃ v (hw hv).1
    rw [(hw hv).2] at this
    exact List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp this x hx))
  · have := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₄ g hg)).2
    rw [(hw hv).2] at this; cases this
  · have mu := inw hu fun x hx => (hs x hx).1
    have key {l : List Word} (hl : ∀ v ∈ l, v ∈ S₆.words) :
        (l.map fun w => S₆.code (without m w)).count (S₆.code u) = serving m u l := by
      rw [List.count, List.countP_map, List.countP_eq_length_filter]
      refine congrArg _ (List.filter_congr fun v hv => ?_)
      obtain ⟨a, b, _⟩ := G.only v (hl v hv)
      have mv : without m v ∈ S₆.words := G.all _ (without_nodup a) (fun x hx => b x (mem_without.mp hx).1)
        (length_le_of_nodup (without_nodup a) fun x hx => b x (mem_without.mp hx).1)
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact ⟨fun e => code_inj G mv mu (beq_iff_eq.mp e), fun e => beq_iff_eq.mpr (congrArg _ e)⟩
    have t := List.all_eq_true.mp h₅ m hm
    obtain ⟨t₁, t₂⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨c₀, b₀, b₁⟩ := of_decide_eq_true t₁
    have t₂ := List.all_eq_true.mp t₂ u mu
    have no : u.contains m = false := by
      cases c : u.contains m with
      | false => rfl
      | true => exact ((hs m (List.contains_iff_mem.mp c)).2 rfl).elim
    have al : u.all (Nat.blt · k) = true := List.all_eq_true.mpr fun x hx => Nat.blt_eq.mpr (List.mem_range.mp (hs x hx).1)
    rw [no, al] at t₂
    have A := tally_bits (f := fun w => S₆.code (without m w)) (i := S₆.code u) (l := words n)
    have B := tally_bits (f := fun w => S₆.code (without m w)) (i := S₆.code u) (l := gone)
    rw [key fun v hv => (hw hv).1] at A
    rw [key fun g hg => List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₄ g hg)).1] at B
    have a₁ := A.1.mp t₂
    have a₂ := A.2.1
    have a₃ := A.2.2
    have b₂ := B.2.1
    rw [b₀, B.1] at a₂
    rw [c₀, Nat.zero_testBit] at a₃
    rw [b₁, Nat.zero_testBit] at b₂
    have h₃ : ¬ 3 ≤ _ := fun h => Bool.false_ne_true (a₃.mpr h)
    have g₂ : ¬ 2 ≤ _ := fun h => Bool.false_ne_true (b₂.mpr h)
    by_cases c : 1 ≤ serving m u gone
    · have := a₂.mp c
      clear a₂ A B a₃ b₂
      omega
    · have : ¬ 2 ≤ serving m u (words n) := fun h => c (a₂.mpr h)
      clear a₂ A B a₃ b₂
      omega

/-- Eleven lists, and a table for each that lacks it and `0, 1, 2`. -/
def models : List (Word × Nat) := [
  ([3, 4, 5], 0x11084000804080420042100040204021002310231011001004118811880050080208c408c40028004528440444040404004108400100810084008c408c404400401046204620014020082310231000a00114a110111010101001021408880808080082310231011001004118811880050080208c408c4002800451080a880a00120040001144050009002000091008800480100015801580150008000ac00ac00ac00084202a202800480100004510140024008000244022001200404200a200a5008402002b002b002b00021080a880a001200400011440500090020000910088004801010802880294021008840144014a004215),
  ([0, 1, 2, 3, 4], 0x42001200188018c5508009000c400c62804010404100c10a80200820100020854010041008000801400002800a880a880a0025400544054404410001008802882a2080008002004415104000400100011100000a002a202a202210009000c400c62904000402200a20a8820002000801105441000100040004442800000014a014a0620100010a500a5031008a00052805281040202020002508802010101000102100a0000000528052818804000429402940c402280014a014a044a0010000202085608040404000408402800000014a014a0620100010a500a5031008a00052805281128004000080821589400200004004655),
  ([1, 2, 0, 3, 4], 0x10000500052805285508008200c600942a84000400210810a94200020008000854a100010008000844000401108210810884a84088410840844a10001000842042a50800080020002152840004002000211000004402420244228000280029402942a84000400210810a94200020008000854a1000100080008440000100014a014a0620100010a500a5031008a0005280528182020202000202142840020000400210800004000528052818804000429402940c402280014a014a05420010000200a32aa1000800010008420000100014a014a0620100010a500a5031008a000528052818202020200025088c10101010001010a5),
  ([2, 0, 1, 3, 4], 0x40011000528052850000821180098015000028004004c00a800014001420142040000a000a101001001489148c004c00a800020846002600540000a0010013002a000050005080508100002800284040040a1005100528052850000288029402942800028004004c00a800014001420142040000a000a10100102840144014a014a140000a200a500a50a0001000052805285000050005080884200002800284010440a10051005280528500002880294029428000400014a014a14000200020801441600010001040045202840144014a014a140000a200a500a50a0001000052805285000080008200510580002800284044215),
  ([2, 1, 0, 3, 4], 0x10012a002a202a2020000500151015101004014404004c00a80200a201000200540100510080008014108001080228023140001400544054404110041010013002a0880208002008015044010400100011104200042008a008c58842021004500462844010404004c00a8220082000802005411004100040004440002400214a014a0540022010a500a502a00000005280528140001000128028c22000080009400210800090008528052815000880429402940a800000014a014a06080800081009441280002000250008420002400214a014a0540022010a500a502a0000000528052818202000204025104c1010001020101485),
  ([0, 1, 3, 4, 5], 0x4522020001000110500401000080008802310631000000114118831890021005208c418c48010000104a101480000000a410800a400000005008c418c40000004504620c6240084014823106312004000041284052000000029229001000080008882310631000000114118831890021005208c418c4801000010108c1088001000a08401440400080050420004200004002880095009508950804004a804a844800000422442200280004800850090014000240040108000a000104280228031800007001220422542020001089108800a000120021402400500009001004200028000410a008a00c60000188502444262414215),
  ([1, 0, 3, 4, 5], 0x4520020001000111094202900000001486310231000000054318811880880085218c408c404400001021001480000000a025080a400000005218c408c4000000150c6204620220021486310231011000004a008020001000110229101000080008806310231000000054318811880880085218c408c404400001010810800001000a14404840000080051042204220004002812a102a104210214095081508210800000421001000280004500980080014000211088108800a000122120412042200006254205420812004001084004000a00011402600200050000844220422002800048848104810880001c4240824095006215),
  ([0, 1, 2, 3, 4, 5], 0x10012042800280000021402140014000002310631000400004118831890050000208c418c48028801506310044000400004085008500050000008c418c40010000104620c624014000082310631200a2005418c4011000100001508800880008000082310631001000004118831890050000208c418c4802880152804c004801100000085200240088000004280428001400000215821580150000010ac10ac00ac0048a0130012004400000214800900220000010a010a0005000004220222031800002042b042b002b00122804c00480110000008520024008800000428042800140000108808880c60000088440444063006215),
  ([0, 2, 1, 3, 4, 5], 0x10012a002a202a2020000500151015101004010404100c10a802008201000208540100410080008014108004800620063140001400544054404010041010403042a00802080400082150040104020002005042001200188018c5508009000c400c62804010404100c10a8020082010002085401004100800080140002440214a014a0540022010a500a502a00000005280528140020002040250882000080008401080800091008528052815000880429402940a800000014a014a06000040004a00318a80002000210042020002440214a014a0540022010a500a502a0000000528052818002000206020634c0010001030128405),
  ([1, 0, 2, 3, 4, 5], 0x40011000528052850000821180098015000028004004c00a800014001420142040000a000a101001001489148c004c00a800020846002600540000a0010013002a000050005080508100002800284040040a1005100528052850000288029402942800028004004c00a800014001420142040000a000a10100102840144014a014a140000a200a500a50a0001000052805285000050005080884200002800284010800a10051005280528500002880294029428000400014a014a14000200020801422600010001040046282840144014a014a140000a200a500a50a0001000052805285000080008200508980002800284044215),
  ([2, 1, 0, 3, 4, 5], 0x842a202a002a0120000510150015009004010402000c10a8020082020802085401004100801080041080060004a0063140001440540054024010041008003042a00802080820082150040104020042001042001800128018c550800c0009400c62804010402000c10a8020082020802085401004100801080040002440214a014a0540022010a500a502a00000005280528180020002060223142001000102010210000091008528052815000880429402940a800000014a014a05000040004201422680040004080408400002440214a014a0540022010a500a502a0000000528052818000100012805081c0000800094014a15)]

theorem models_good : (models.all fun m => lacksAll m.2 6 [[0, 1, 2], m.1]) = true := by decide +kernel

/-- **These eleven are possible.** -/
theorem possible : ∀ m ∈ models, Lacks (words m.2) [[0, 1, 2], m.1] (List.range 6) := fun m hm =>
  lacksAll_iff (List.all_eq_true.mp models_good m hm)

/-- **175 kinds**: 44 are refuted, 11 are possible, and 120 are open. -/
theorem counted : kinds.length = 175 ∧ (kinds.filter fun r => searched.contains r || longer.contains r).length = 44 ∧
    (kinds.filter fun r => models.any fun m => decide (m.1 = r)).length = 11 ∧ searched.length + longer.length = 44 := by
  decide +kernel

/-! ## Controls -/

/-- **Five fields are too few**: two of the refuted lists, and a table for each. -/
theorem five_possible : Lacks (words 0x402040200000000000102010200000000004000810000000000200020000000000000000000000000000000005800000400000800280000010000000014000000840000000000000000000000000000000080000000a000000800100000500000040000000420000000200200000000000000000000000000000200000002800000400020000140000001000100006000000080080000000000000000000000000000040000000a0000010000800085000000800000000580000040000000215) [[0, 1, 2], [0, 3, 4]] (List.range 5) ∧
    Lacks (words 0x202000000840004000100000042000400008000002100000001400000000000000000000000400040000000000210001000040000010800100002000000840000000500000000000000000000002000000001000000002000000080000000100810080000000010021000040000000000000000000000800000000400000000800000020000001080008000200000002010200020000000000000000000000010001000000000000200080000000000410081000100000021000100025) [[0, 1, 2], [0, 2, 3, 4]] (List.range 5) :=
  ⟨lacksAll_iff (by decide +kernel), lacksAll_iff (by decide +kernel)⟩

/-- The certificate for `2, 1, 3`, with other steps. -/
noncomputable def trial (steps : List Nat) : Bool := right { c213 with steps := [steps ++ [0]] } 0

/-- **Mistakes are refused**: one step less, another demand, and a lesson that isn't known yet. -/
theorem lost_step : trial [786, 1472, 1472, 1310, 1310] = true ∧ trial [786, 1472, 1472, 1310] = false := by decide +kernel

theorem wrong_step : trial [786, 1472, 1472, 1310, 1312] = false ∧ trial [786, 1472, 1472, 1310, 1] = false := by decide +kernel

/-- **A renaming must only exchange the absent lists**: `4` and `5` may change places here, `3` and `4` may not. -/
theorem wrong_turn : fair (List.range 6) c213.gone [(4, 5)] = true ∧ fair (List.range 6) c213.gone [(3, 4)] = false := by
  decide +kernel

/-- **Two absent lists that serve the same demand** aren't for this search, but for `four_none`. -/
theorem same_demand : apart (List.range 6) [[0, 1, 2], [0, 1, 3, 2]] = false := by decide +kernel

end Cleap.Tests.REP150

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.swap_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.swap_swap
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.turn_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.turn_append
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.turn_back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.turn_back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.turn_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.turn_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.code_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.code_at
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.one_quota' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.one_quota
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.ownBit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.ownBit_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.both_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.both_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.single_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.single_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.Holds.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.Holds.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.start
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.fits_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.fits_push
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.branch_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.branch_old
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.load_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.load_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.at_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.at_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.lesson_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.lesson_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.lessons_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.lessons_at
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.teach_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.teach_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.Course.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.Course.sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.none_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.none_left
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.order_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.order_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.mem_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.mem_order
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.order_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.order_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.name_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.name_first
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.to_renamed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.to_renamed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.renamed_neat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.renamed_neat
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.reduce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.reduce
/-- info: 'Cleap.Tests.REP150.good₆' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.good₆
/-- info: 'Cleap.Tests.REP150.refuted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.refuted
/-- info: 'Cleap.Tests.REP150.doneOne0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne0
/-- info: 'Cleap.Tests.REP150.doneOne1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne1
/-- info: 'Cleap.Tests.REP150.doneOne2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne2
/-- info: 'Cleap.Tests.REP150.doneOne3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne3
/-- info: 'Cleap.Tests.REP150.doneOne4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne4
/-- info: 'Cleap.Tests.REP150.doneOne5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne5
/-- info: 'Cleap.Tests.REP150.doneOne6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne6
/-- info: 'Cleap.Tests.REP150.doneOne7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne7
/-- info: 'Cleap.Tests.REP150.doneOne8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneOne8
/-- info: 'Cleap.Tests.REP150.no013' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no013
/-- info: 'Cleap.Tests.REP150.no023' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no023
/-- info: 'Cleap.Tests.REP150.no032' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no032
/-- info: 'Cleap.Tests.REP150.no034' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no034
/-- info: 'Cleap.Tests.REP150.no103' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no103
/-- info: 'Cleap.Tests.REP150.no123' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no123
/-- info: 'Cleap.Tests.REP150.no130' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no130
/-- info: 'Cleap.Tests.REP150.no134' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no134
/-- info: 'Cleap.Tests.REP150.no213' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no213
/-- info: 'Cleap.Tests.REP150.no230' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no230
/-- info: 'Cleap.Tests.REP150.no234' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no234
/-- info: 'Cleap.Tests.REP150.no314' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no314
/-- info: 'Cleap.Tests.REP150.no0134' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0134
/-- info: 'Cleap.Tests.REP150.doneTwo0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo0
/-- info: 'Cleap.Tests.REP150.doneTwo1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo1
/-- info: 'Cleap.Tests.REP150.doneTwo2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo2
/-- info: 'Cleap.Tests.REP150.doneTwo3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo3
/-- info: 'Cleap.Tests.REP150.doneTwo4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo4
/-- info: 'Cleap.Tests.REP150.doneTwo5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo5
/-- info: 'Cleap.Tests.REP150.doneTwo6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo6
/-- info: 'Cleap.Tests.REP150.doneTwo7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo7
/-- info: 'Cleap.Tests.REP150.doneTwo8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo8
/-- info: 'Cleap.Tests.REP150.doneTwo9' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneTwo9
/-- info: 'Cleap.Tests.REP150.no0213' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0213
/-- info: 'Cleap.Tests.REP150.no0231' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0231
/-- info: 'Cleap.Tests.REP150.no0234' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0234
/-- info: 'Cleap.Tests.REP150.no0314' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0314
/-- info: 'Cleap.Tests.REP150.no0321' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0321
/-- info: 'Cleap.Tests.REP150.no0324' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0324
/-- info: 'Cleap.Tests.REP150.no0341' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0341
/-- info: 'Cleap.Tests.REP150.no0342' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no0342
/-- info: 'Cleap.Tests.REP150.doneThree0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree0
/-- info: 'Cleap.Tests.REP150.doneThree1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree1
/-- info: 'Cleap.Tests.REP150.doneThree2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree2
/-- info: 'Cleap.Tests.REP150.doneThree3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree3
/-- info: 'Cleap.Tests.REP150.doneThree4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree4
/-- info: 'Cleap.Tests.REP150.doneThree5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree5
/-- info: 'Cleap.Tests.REP150.doneThree6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree6
/-- info: 'Cleap.Tests.REP150.doneThree7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree7
/-- info: 'Cleap.Tests.REP150.doneThree8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneThree8
/-- info: 'Cleap.Tests.REP150.no1023' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1023
/-- info: 'Cleap.Tests.REP150.no1034' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1034
/-- info: 'Cleap.Tests.REP150.no1203' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1203
/-- info: 'Cleap.Tests.REP150.no1230' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1230
/-- info: 'Cleap.Tests.REP150.no1234' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1234
/-- info: 'Cleap.Tests.REP150.no1304' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1304
/-- info: 'Cleap.Tests.REP150.no1320' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1320
/-- info: 'Cleap.Tests.REP150.no1324' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1324
/-- info: 'Cleap.Tests.REP150.no1340' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no1340
/-- info: 'Cleap.Tests.REP150.doneFour0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour0
/-- info: 'Cleap.Tests.REP150.doneFour1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour1
/-- info: 'Cleap.Tests.REP150.doneFour2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour2
/-- info: 'Cleap.Tests.REP150.doneFour3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour3
/-- info: 'Cleap.Tests.REP150.doneFour4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour4
/-- info: 'Cleap.Tests.REP150.doneFour5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour5
/-- info: 'Cleap.Tests.REP150.doneFour6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour6
/-- info: 'Cleap.Tests.REP150.doneFour7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour7
/-- info: 'Cleap.Tests.REP150.doneFour8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFour8
/-- info: 'Cleap.Tests.REP150.no2013' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no2013
/-- info: 'Cleap.Tests.REP150.no2034' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no2034
/-- info: 'Cleap.Tests.REP150.no2103' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no2103
/-- info: 'Cleap.Tests.REP150.no2130' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no2130
/-- info: 'Cleap.Tests.REP150.no2134' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no2134
/-- info: 'Cleap.Tests.REP150.doneFive0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive0
/-- info: 'Cleap.Tests.REP150.doneFive1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive1
/-- info: 'Cleap.Tests.REP150.doneFive2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive2
/-- info: 'Cleap.Tests.REP150.doneFive3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive3
/-- info: 'Cleap.Tests.REP150.doneFive4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive4
/-- info: 'Cleap.Tests.REP150.doneFive5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive5
/-- info: 'Cleap.Tests.REP150.doneFive6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive6
/-- info: 'Cleap.Tests.REP150.doneFive7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive7
/-- info: 'Cleap.Tests.REP150.doneFive8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive8
/-- info: 'Cleap.Tests.REP150.doneFive9' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive9
/-- info: 'Cleap.Tests.REP150.doneFive10' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.doneFive10
/-- info: 'Cleap.Tests.REP150.no2304' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no2304
/-- info: 'Cleap.Tests.REP150.no2314' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no2314
/-- info: 'Cleap.Tests.REP150.no2340' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no2340
/-- info: 'Cleap.Tests.REP150.no3014' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no3014
/-- info: 'Cleap.Tests.REP150.no3024' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no3024
/-- info: 'Cleap.Tests.REP150.no3104' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no3104
/-- info: 'Cleap.Tests.REP150.no3204' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no3204
/-- info: 'Cleap.Tests.REP150.searched_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.searched_none
/-- info: 'Cleap.Tests.REP150.four_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.four_none
/-- info: 'Cleap.Tests.REP150.longer_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.longer_none
/-- info: 'Cleap.Tests.REP150.covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.covered
/-- info: 'Cleap.Tests.REP150.no_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.no_near
/-- info: 'Cleap.Tests.REP150.outside' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.outside
/-- info: 'Cleap.Tests.REP150.one_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.one_side
/-- info: 'Cleap.Tests.REP150.with_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.with_three
/-- info: 'Cleap.Tests.REP150.sizeList_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.sizeList_eq
/-- info: 'Cleap.Tests.REP150.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.sizes
/-- info: 'Cleap.Tests.REP150.tally_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.tally_bits
/-- info: 'Cleap.Tests.REP150.lacksAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.lacksAll_iff
/-- info: 'Cleap.Tests.REP150.models_good' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.models_good
/-- info: 'Cleap.Tests.REP150.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.possible
/-- info: 'Cleap.Tests.REP150.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.counted
/-- info: 'Cleap.Tests.REP150.five_possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.five_possible
/-- info: 'Cleap.Tests.REP150.lost_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.lost_step
/-- info: 'Cleap.Tests.REP150.wrong_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.wrong_step
/-- info: 'Cleap.Tests.REP150.wrong_turn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.wrong_turn
/-- info: 'Cleap.Tests.REP150.same_demand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP150.same_demand
