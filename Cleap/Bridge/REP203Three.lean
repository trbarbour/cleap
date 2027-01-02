import Cleap.Bridge.REP185AStates
import Cleap.Bridge.REP191Pair

/-!
# Cleap.Bridge.REP203Three: the face of a field that three absent lists lack (step REP203)

doc/trace/REP203.md; results in doc/reports/REPORT-REP203.md. Step REP191 has the names and the turns for two absent lists, and this is the
same for three.

* `shape`: how many fields the lists have, alone and together. **`Never sh`**: no table for six fields lacks just three lists of this shape.
* **`to_names`**: the table with the names that the first list gives, then the second, then the third.
* `turns`: the lists in another order, read forwards or backwards, in these names. **`Refuted.of_turn`**: they are refuted too.
* **`never_of`**: so `Never` follows from finitely many refutations, one of each class (`covered`).
-/

namespace Cleap.Trace.Obs.FieldsEnv.Three

open Absent (pos pos_inj pos_list Word)
open Two (common common_map mem_map_on pos_append)

section
variable {α : Type} [DecidableEq α]

/-- The fields of `q` that `p` has too. -/
def both (p q : List α) : List α := q.filter fun x => decide (x ∈ p)

/-- **How many fields** three lists have, each two share, and all three share. -/
def shape (p q r : List α) : List Nat :=
  [p.length, q.length, r.length, common p q, common p r, common q r, common p (both q r)]

/-- The list, and then what is new in the other one. -/
def more (l m : List α) : List α := l ++ m.filter fun y => !decide (y ∈ l)

/-- The fields in the order of their names: those of `p`, of `q`, of `r`, and all others. -/
def names (xs p q r : List α) : List α := more (more (more p q) r) xs

end

/-- **No table for six fields lacks just three lists of this shape**, whatever the fields are. -/
def Never (sh : List Nat) : Prop :=
  ∀ (α : Type) [DecidableEq α] (ws : List (List α)) (xs p q r : List α), xs.Nodup → xs.length = 6 → p.Nodup → q.Nodup → r.Nodup →
    (∀ x ∈ p, x ∈ xs) → (∀ x ∈ q, x ∈ xs) → (∀ x ∈ r, x ∈ xs) → Lacks ws [p, q, r] xs → shape p q r ≠ sh

section
variable {α β : Type} [DecidableEq α] [DecidableEq β] {ws : List (List α)} {xs p q r : List α} {f : α → β}

/-! ## Shapes don't depend on orders and names -/

theorem common_perm {p' q' : List α} (hp : p.Perm p') (hq : q.Perm q') : common p q = common p' q' := by
  unfold common
  rw [(hq.filter _).length_eq]
  exact congrArg _ (List.filter_congr fun x _ => decide_eq_decide.mpr hp.mem_iff)

theorem both_perm {p' q' : List α} (hp : p.Perm p') (hq : q.Perm q') : (both p q).Perm (both p' q') := by
  unfold both
  rw [show (fun x => decide (x ∈ p)) = fun x => decide (x ∈ p') from funext fun x => decide_eq_decide.mpr hp.mem_iff]
  exact hq.filter _

theorem shape_perm {p' q' r' : List α} (hp : p.Perm p') (hq : q.Perm q') (hr : r.Perm r') : shape p q r = shape p' q' r' := by
  unfold shape
  rw [hp.length_eq, hq.length_eq, hr.length_eq, common_perm hp hq, common_perm hp hr, common_perm hq hr,
    common_perm hp (both_perm hq hr)]

theorem shape_map (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs) :
    shape (p.map f) (q.map f) (r.map f) = shape p q r := by
  have e : both (q.map f) (r.map f) = (both q r).map f := by
    unfold both
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun x hx => decide_eq_decide.mpr (mem_map_on hf oq (or x hx)))
  unfold shape
  rw [e, List.length_map, List.length_map, List.length_map, common_map hf op oq, common_map hf op or, common_map hf oq or,
    common_map (q := both q r) hf op fun x hx => or x (List.mem_filter.mp hx).1]

/-! ## Names -/

theorem mem_more {l m : List α} {x : α} : x ∈ more l m ↔ x ∈ l ∨ x ∈ m := by
  unfold more
  rw [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases c : x ∈ l
  · exact ⟨fun _ => .inl c, fun _ => .inl c⟩
  · exact ⟨fun h => h.imp_right And.left, fun h => h.imp_right fun h => ⟨h, c⟩⟩

theorem nodup_more {l m : List α} (hl : l.Nodup) (hm : m.Nodup) : (more l m).Nodup :=
  List.nodup_append.mpr ⟨hl, hm.sublist List.filter_sublist, fun x hx y hy e => by
    have h := (List.mem_filter.mp hy).2
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (e ▸ hx)⟩

theorem pos_all {l : List α} (h : l.Nodup) : l.map (pos · l) = List.range l.length :=
  ((List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (pos_list h)).trans List.range_eq_range'.symm

theorem pos_lt {l : List α} (h : l.Nodup) {x : α} (hx : x ∈ l) : pos x l < l.length :=
  List.mem_range.mp (pos_all h ▸ List.mem_map_of_mem hx)

/-- The names of the fields: each field has one, and they are the numbers below the number of fields. -/
theorem names_mem (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs) {x : α} : x ∈ names xs p q r ↔ x ∈ xs := by
  unfold names
  rw [mem_more, mem_more, mem_more]
  exact ⟨fun h => h.elim (fun h => h.elim (fun h => h.elim (op x) (oq x)) (or x)) id, .inr⟩

theorem names_nodup (hx : xs.Nodup) (hp : p.Nodup) (hq : q.Nodup) (hr : r.Nodup) : (names xs p q r).Nodup :=
  nodup_more (nodup_more (nodup_more hp hq) hr) hx

theorem names_length (hx : xs.Nodup) (hp : p.Nodup) (hq : q.Nodup) (hr : r.Nodup)
    (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs) : (names xs p q r).length = xs.length :=
  (Extra.same_perm hx (names_nodup hx hp hq hr) fun _ => names_mem op oq or).length_eq

/-- Whether the fields that the lists have beside `0, 1, …` come first among the others. Here they are sets. -/
def neat (a : Nat) (B C : Word) : Bool :=
  (fun u : List Nat => (B ++ C).all (Nat.blt · u.length)) ((List.range 6).filter fun x => Nat.blt x a || decide (x ∈ B ++ C))

/-- **The table with the names that the lists give.** -/
theorem to_names (S : Lacks ws [p, q, r] xs) (hx : xs.Nodup) (hp : p.Nodup) (hq : q.Nodup) (hr : r.Nodup)
    (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs) :
    let f := fun x => pos x (names xs p q r)
    (∃ ws', Lacks ws' [List.range p.length, q.map f, r.map f] (List.range xs.length)) ∧ p.map f = List.range p.length ∧
      (q.map f).Nodup ∧ (r.map f).Nodup ∧ (∀ x ∈ q.map f ++ r.map f, x < xs.length) ∧
      shape (List.range p.length) (q.map f) (r.map f) = shape p q r ∧ (xs.length = 6 → neat p.length (q.map f) (r.map f) = true) := by
  intro f
  have ho := names_nodup hx hp hq hr
  have mo : ∀ x, x ∈ names xs p q r ↔ x ∈ xs := fun _ => names_mem op oq or
  have hl := names_length hx hp hq hr op oq or
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := fun x hx y hy e => pos_inj ((mo x).mpr hx) ((mo y).mpr hy) e
  have T := S.rename (f := f) hf (List.forall_mem_cons.mpr ⟨op, List.forall_mem_cons.mpr ⟨oq, List.forall_mem_singleton.mpr or⟩⟩)
  have ep : p.map f = List.range p.length := (List.map_congr_left fun x hx => by
    show pos x (((p ++ _) ++ _) ++ _) = _
    rw [pos_append _ (List.mem_append_left _ (List.mem_append_left _ hx)), pos_append _ (List.mem_append_left _ hx),
      pos_append _ hx]).trans (pos_all hp)
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, ep] at T
  have all : ∀ x, x ∈ xs.map f ↔ x ∈ List.range xs.length := fun x => by
    rw [← hl, ← pos_all ho, List.mem_map, List.mem_map]
    exact exists_congr fun y => and_congr_left' (mo y).symm
  have nd {l : List α} (h : l.Nodup) (o : ∀ x ∈ l, x ∈ xs) : (l.map f).Nodup :=
    List.pairwise_map.mpr (h.imp_of_mem fun ha hb ne e => ne (hf _ (o _ ha) _ (o _ hb) e))
  have lt : ∀ x ∈ q.map f ++ r.map f, x < xs.length := fun x h => List.mem_range.mp ((all x).mp (by
    rw [← List.map_append] at h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem ((List.mem_append.mp hy).elim (oq y) (or y))))
  refine ⟨⟨_, T.congr all⟩, ep, nd hq oq, nd hr or, lt, ?_, fun h₆ => ?_⟩
  · rw [← ep]; exact shape_map hf op oq or
  · -- the fields of the lists, in the order of their names
    let u := more (more p q) r
    have hu : u.Nodup := nodup_more (nodup_more hp hq) hr
    have mu {x : α} : x ∈ u ↔ (x ∈ p ∨ x ∈ q) ∨ x ∈ r := by rw [mem_more, mem_more]
    have fu {x : α} (h : x ∈ u) : f x = pos x u := pos_append _ h
    have ou {x : α} (h : x ∈ u) : x ∈ xs := (mu.mp h).elim (fun h => h.elim (op x) (oq x)) (or x)
    have len : u.length ≤ ((List.range 6).filter fun x => Nat.blt x p.length || decide (x ∈ q.map f ++ r.map f)).length := by
      have n : (u.map f).Nodup := nd hu fun _ => ou
      refine List.length_map f ▸ length_le_of_nodup n fun x h => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      refine List.mem_filter.mpr ⟨h₆ ▸ (all _).mp (List.mem_map_of_mem (ou hy)), Bool.or_eq_true_iff.mpr ?_⟩
      rcases mu.mp hy with (h | h) | h
      · exact .inl (Nat.blt_eq.mpr (List.mem_range.mp (ep ▸ List.mem_map_of_mem h)))
      · exact .inr (decide_eq_true (List.mem_append_left _ (List.mem_map_of_mem h)))
      · exact .inr (decide_eq_true (List.mem_append_right _ (List.mem_map_of_mem h)))
    refine List.all_eq_true.mpr fun x h => Nat.blt_eq.mpr (Nat.lt_of_lt_of_le ?_ len)
    rw [← List.map_append] at h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    have hy : y ∈ u := mu.mpr ((List.mem_append.mp hy).elim (.inl ∘ .inr) .inr)
    exact fu hy ▸ pos_lt hu hy

end

/-! ## Turns -/

/-- No table for six fields lacks just `0, 1, …` with `a` fields, and `q`, and `r`. -/
def Refuted (a : Nat) (q r : Word) : Prop := ∀ ws, ¬ Lacks ws [List.range a, q, r] (List.range 6)

/-- Three lists in all orders. -/
def orders (p q r : Word) : List (Word × Word × Word) := [(p, q, r), (p, r, q), (q, p, r), (q, r, p), (r, p, q), (r, q, p)]

/-- The second and the third list, in the names that the three lists give. -/
def label (t : Word × Word × Word) : Word × Word :=
  (fun l => (t.2.1.map (pos · l), t.2.2.map (pos · l))) (names (List.range 6) t.1 t.2.1 t.2.2)

/-- **What a refuted choice of lists turns into**: the lists in another order, all tails read backwards, and both. The first list has still
`a` fields. -/
def turns (a : Nat) (k : Word × Word) : List (Word × Word) :=
  ((orders (List.range a) k.1 k.2 ++ orders (List.range a).reverse k.1.reverse k.2.reverse).filter fun t => Nat.beq t.1.length a).map label

theorem orders_perm {p q r : Word} {t : Word × Word × Word} (h : t ∈ orders p q r) : [t.1, t.2.1, t.2.2].Perm [p, q, r] := by
  rcases List.mem_cons.mp h with rfl | h
  · exact .refl _
  rcases List.mem_cons.mp h with rfl | h
  · exact .cons _ (.swap ..)
  rcases List.mem_cons.mp h with rfl | h
  · exact .swap ..
  rcases List.mem_cons.mp h with rfl | h
  · exact (List.Perm.cons _ (.swap ..)).trans (.swap ..)
  rcases List.mem_cons.mp h with rfl | h
  · exact (List.Perm.swap ..).trans (.cons _ (.swap ..))
  · obtain rfl := List.mem_singleton.mp h
    exact ((List.Perm.swap ..).trans (.cons _ (.swap ..))).trans (.swap ..)

/-- **All turns of a refuted choice are refuted.** -/
theorem Refuted.of_turn {a : Nat} (ha : a ≤ 6) {k t : Word × Word} (hq : k.1.Nodup) (hr : k.2.Nodup) (oq : ∀ x ∈ k.1, x < 6)
    (or : ∀ x ∈ k.2, x < 6) (no : Refuted a k.1 k.2) (ht : t ∈ turns a k) : Refuted a t.1 t.2 := fun ws S => by
  obtain ⟨⟨p, q, r⟩, ho, rfl⟩ := List.mem_map.mp ht
  obtain ⟨ho, l⟩ := List.mem_filter.mp ho
  have l : p.length = a := Nat.eq_of_beq_eq_true l
  -- `k` is refuted in this order too
  have good : ∀ l ∈ [List.range a, k.1, k.2], l.Nodup ∧ ∀ x ∈ l, x ∈ List.range 6 :=
    List.forall_mem_cons.mpr ⟨⟨Absent.range_nodup a, fun x h => List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp h) ha)⟩,
      List.forall_mem_cons.mpr ⟨⟨hq, fun x h => List.mem_range.mpr (oq x h)⟩,
        List.forall_mem_singleton.mpr ⟨hr, fun x h => List.mem_range.mpr (or x h)⟩⟩⟩
  obtain ⟨good, no⟩ : (∀ l ∈ [p, q, r], l.Nodup ∧ ∀ x ∈ l, x ∈ List.range 6) ∧ ∀ ws, ¬ Lacks ws [p, q, r] (List.range 6) := by
    rcases List.mem_append.mp ho with h | h
    · have e := orders_perm h
      exact ⟨fun l hl => good l (e.mem_iff.mp hl), fun ws S => no _ (S.perm e)⟩
    · have e := orders_perm h
      refine ⟨fun l hl => ?_, fun ws S => no (ws.map List.reverse) ?_⟩
      · have hl : l ∈ [List.range a, k.1, k.2].map List.reverse := e.mem_iff.mp hl
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
        exact ⟨Bij.nodup_back.mpr (good m hm).1, fun x h => (good m hm).2 x (List.mem_reverse.mp h)⟩
      · have := (S.perm e).mirror
        rwa [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.reverse_reverse, List.reverse_reverse,
          List.reverse_reverse] at this
  obtain ⟨hp, op⟩ := good p (.head _)
  obtain ⟨hq, oq⟩ := good q (.tail _ (.head _))
  obtain ⟨hr, or⟩ := good r (.tail _ (.tail _ (.head _)))
  -- the field with a name
  let n := names (List.range 6) p q r
  have hn : n.Nodup := names_nodup (Absent.range_nodup 6) hp hq hr
  have mn : ∀ x, x ∈ n ↔ x ∈ List.range 6 := fun x => names_mem op oq or
  have ln : n.length = 6 := names_length (Absent.range_nodup 6) hp hq hr op oq or
  have back : n.map ((fun i => n.getD i 0) ∘ (pos · n)) = n := by
    rw [← List.map_map, pos_all hn]
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    by_cases hi : i < n.length
    · rw [List.getElem?_range hi, List.getElem?_eq_getElem hi]
      show some (n.getD i 0) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]; rfl
  have at_ {x : Nat} (h : x ∈ n) : n.getD (pos x n) 0 = x :=
    (List.map_inj_left.mp (back.trans (List.map_id n).symm)) x h
  have list {l : Word} (o : ∀ x ∈ l, x ∈ List.range 6) : (l.map (pos · n)).map (fun i => n.getD i 0) = l := by
    rw [List.map_map]
    exact (List.map_congr_left fun x h => at_ ((mn x).mpr (o x h))).trans (List.map_id l)
  have six : (List.range 6).map (fun i => n.getD i 0) = n := by
    rw [← ln, ← pos_all hn, List.map_map]; exact back
  have inj : ∀ i ∈ List.range 6, ∀ j ∈ List.range 6, n.getD i 0 = n.getD j 0 → i = j := fun i hi j hj e => by
    have hi : i ∈ n.map (pos · n) := by rw [pos_all hn, ln]; exact hi
    have hj : j ∈ n.map (pos · n) := by rw [pos_all hn, ln]; exact hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
    rw [at_ hx, at_ hy] at e; rw [e]
  have first : List.range a = p.map (pos · n) := l ▸ ((List.map_congr_left fun x hx => by
    show pos x (((p ++ _) ++ _) ++ _) = _
    rw [pos_append _ (List.mem_append_left _ (List.mem_append_left _ hx)), pos_append _ (List.mem_append_left _ hx),
      pos_append _ hx]).trans (pos_all hp)).symm
  have small {l : Word} (o : ∀ x ∈ l, x ∈ List.range 6) : ∀ x ∈ l.map (pos · n), x ∈ List.range 6 := fun x h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (ln ▸ pos_lt hn ((mn y).mpr (o y hy)))
  have S : Lacks ws [p.map (pos · n), q.map (pos · n), r.map (pos · n)] (List.range 6) := first ▸ S
  have T := S.rename (f := fun i => n.getD i 0) inj (List.forall_mem_cons.mpr ⟨small op, List.forall_mem_cons.mpr ⟨small oq,
    List.forall_mem_singleton.mpr (small or)⟩⟩)
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, list op, list oq, list or, six] at T
  exact no _ (T.congr mn)

/-! ## Finitely many lists -/

/-- All sublists. -/
def subs : Word → List Word
  | [] => [[]]
  | x :: l => subs l ++ (subs l).map (x :: ·)

theorem mem_subs {P : Nat → Bool} : ∀ {l : Word}, l.filter P ∈ subs l
  | [] => .head _
  | x :: l => by
    rw [List.filter_cons]
    cases P x with
    | false => rw [ite_eq_right Bool.false_ne_true]; exact List.mem_append_left _ mem_subs
    | true => rw [ite_eq_left rfl]; exact List.mem_append_right _ (List.mem_map_of_mem mem_subs)

/-- Which fields the second and the third list can have, if the three lists have this shape. -/
def sets (a b c : Nat) (sh : List Nat) : List (Word × Word) :=
  ((subs (List.range 6)).filter fun B => Nat.beq B.length b).flatMap fun B =>
    (((subs (List.range 6)).filter fun C => Nat.beq C.length c).filter fun C =>
      neat a B C && decide (shape (List.range a) B C = sh)).map fun C => (B, C)

/-- The orders of some fields. -/
def perms (B : Word) : List Word := (seqs B B.length).filter fun w => Nat.beq w.length B.length

/-- A number for two lists of fields below `b`, if their lengths are known. The fields get new names first. -/
noncomputable def code (b : Nat) (name : Nat → Nat) (q r : Word) : Nat :=
  (fun go : Word → Nat → Nat => go q (go r 0)) fun l s => List.rec s (fun x _ n => Nat.add (Nat.mul b n) (name x)) l

/-- `pos`, for the kernel. -/
noncomputable def place (p : Word) (x : Nat) : Nat := List.rec 0 (fun y _ n => bif Nat.beq x y then 0 else Nat.succ n) p

theorem place_eq {x : Nat} : ∀ {p : Word}, place p x = pos x p
  | [] => rfl
  | y :: p => by
    show (bif Nat.beq x y then 0 else Nat.succ (place p x)) = if x = y then 0 else pos x p + 1
    rw [place_eq (p := p)]
    by_cases e : x = y
    · rw [ite_eq_left e, e, Nat.beq_refl]; rfl
    · rw [ite_eq_right e, show Nat.beq x y = false from Bool.eq_false_iff.mpr fun h => e (Nat.eq_of_beq_eq_true h)]; rfl

/-- The same number from one list: first the fields of `q`, then those of `r`. -/
theorem code_eq {b : Nat} {name : Nat → Nat} {q r : Word} :
    code b name q r = ((q ++ r).map name).foldr (fun x n => b * n + x) 0 := by
  have go : ∀ (l : Word) (s : Nat), (List.rec s (fun x _ n => Nat.add (Nat.mul b n) (name x)) l : Nat) =
      (l.map name).foldr (fun x n => b * n + x) s := fun l s => by
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (fun n => b * n + name x) ih
  exact (go q _).trans ((congrArg (fun s => (q.map name).foldr (fun x n => b * n + x) s) (go r 0)).trans (by
    rw [List.map_append, List.foldr_append]))

theorem digits_inj {b : Nat} : ∀ {u v : Word}, u.length = v.length → (∀ x ∈ u, x < b) → (∀ x ∈ v, x < b) →
    u.foldr (fun x n => b * n + x) 0 = v.foldr (fun x n => b * n + x) 0 → u = v
  | [], [], _, _, _, _ => rfl
  | x :: u, y :: v, hl, hu, hv, e => by
    obtain ⟨hx, hu⟩ := List.forall_mem_cons.mp hu
    obtain ⟨hy, hv⟩ := List.forall_mem_cons.mp hv
    have e : b * u.foldr (fun x n => b * n + x) 0 + x = b * v.foldr (fun x n => b * n + x) 0 + y := e
    have m := congrArg (· % b) e
    have d := congrArg (· / b) e
    have b₀ : 0 < b := by omega
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at m
    simp only [Nat.mul_add_div b₀, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.add_zero] at d
    rw [m, digits_inj (Nat.succ.inj hl) hu hv d]

/-- The turns of a choice with these lengths, as numbers. At most one field isn't in the first list, and it gets the name `a`. -/
noncomputable def numbers (a b c : Nat) (k : Word × Word) : List Nat :=
  ((orders (List.range a) k.1 k.2 ++ orders (List.range a).reverse k.1.reverse k.2.reverse).filter fun t =>
    Nat.beq t.1.length a && (Nat.beq t.2.1.length b && Nat.beq t.2.2.length c)).map fun t => code (Nat.succ a) (place t.1) t.2.1 t.2.2

/-- A bit for each of the numbers. -/
def bits (ns : List Nat) : Nat := ns.foldr (fun n m => Nat.lor m (Nat.pow 2 n)) 0

theorem bits_sound {b : Nat} : ∀ {ns : List Nat}, (bits ns).testBit b = true → b ∈ ns
  | [], h => by rw [show bits [] = 0 from rfl, Nat.zero_testBit] at h; cases h
  | n :: ns, h => by
    rw [show bits (n :: ns) = bits ns ||| 2 ^ n from rfl, Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow,
      decide_eq_true_iff] at h
    exact h.elim (.tail _ ∘ bits_sound) fun e => e ▸ .head _

/-- **Whether each of the finitely many choices of the lists is a turn of one of `ks`.** They have at most one field beside `0, 1, …`. -/
noncomputable def covered (a b c : Nat) (sh : List Nat) (ks : List (Word × Word)) : Bool :=
  (fun n => (sets a b c sh).all fun BC => (BC.1 ++ BC.2).all (Nat.blt · (Nat.succ a)) &&
    (fun rs => (perms BC.1).all fun q => rs.all fun r => Nat.testBit n (code (Nat.succ a) id q r)) (perms BC.2))
    (bits (ks.flatMap (numbers a b c)))

/-- Whether these are lists of different fields, at most one of them beside `0, 1, …`. -/
def fine (a : Nat) (ks : List (Word × Word)) : Bool := ks.all fun k =>
  decide (k.1.Nodup ∧ k.2.Nodup) && (k.1 ++ k.2).all (Nat.blt · (Nat.succ a))

section
variable {α : Type} [DecidableEq α]

theorem pos_new {x : α} : ∀ {p : List α} (m : List α), x ∉ p → pos x (p ++ m) = p.length + pos x m
  | [], m, _ => (Nat.zero_add _).symm
  | y :: p, m, h => by
    show (if x = y then 0 else pos x (p ++ m) + 1) = _
    rw [ite_eq_right fun e => h (List.mem_cons.mpr (.inl e)), pos_new m fun h' => h (.tail _ h'), List.length_cons]; omega

/-- **The names, if at most one field is new**: it comes after those of the first list. -/
theorem names_one {xs p q r : List α} (one : ∀ x ∈ q ++ r, x ∉ p → ∀ y ∈ q ++ r, y ∉ p → x = y) {x : α} (hx : x ∈ q ++ r) :
    pos x (names xs p q r) = pos x p := by
  have out {l : List α} {y : α} (h : y ∈ l.filter fun y => !decide (y ∈ p)) : y ∈ l ∧ y ∉ p := by
    have h := List.mem_filter.mp h
    exact ⟨h.1, by have h := h.2; rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h⟩
  have absent : ∀ {p : List α}, x ∉ p → pos x p = p.length := fun {p} h => by
    have := pos_new [] h
    rwa [List.append_nil] at this
  by_cases c : x ∈ p
  · show pos x (((p ++ _) ++ _) ++ _) = _
    rw [pos_append _ (List.mem_append_left _ (List.mem_append_left _ c)), pos_append _ (List.mem_append_left _ c), pos_append _ c]
  · rw [absent c]
    have u : x ∈ more (more p q) r := mem_more.mpr ((List.mem_append.mp hx).elim (fun h => .inl (mem_more.mpr (.inr h))) .inr)
    show pos x (more (more p q) r ++ _) = _
    rw [pos_append _ u]
    cases e : q.filter fun y => !decide (y ∈ p) with
    | cons y l =>
      have hy := out (e ▸ .head _ : y ∈ q.filter fun y => !decide (y ∈ p))
      obtain rfl := one x hx c y (List.mem_append_left _ hy.1) hy.2
      unfold more
      rw [e, List.append_assoc, pos_new _ c]
      show _ + (if x = x then 0 else _) = _
      rw [ite_eq_left rfl]; rfl
    | nil =>
      have m : more p q = p := by unfold more; rw [e, List.append_nil]
      rw [m] at u ⊢
      cases e : r.filter fun y => !decide (y ∈ p) with
      | nil => unfold more at u; rw [e, List.append_nil] at u; exact (c u).elim
      | cons y l =>
        have hy := out (e ▸ .head _ : y ∈ r.filter fun y => !decide (y ∈ p))
        obtain rfl := one x hx c y (List.mem_append_right _ hy.1) hy.2
        unfold more
        rw [e, pos_new _ c]
        show _ + (if x = x then 0 else _) = _
        rw [ite_eq_left rfl]; rfl

end

/-- **A number of a choice comes from one of its turns.** -/
theorem numbers_sound {a b c n : Nat} {k : Word × Word} (F : (k.1.Nodup ∧ k.2.Nodup) ∧ ∀ x ∈ k.1 ++ k.2, x < a + 1)
    (h : n ∈ numbers a b c k) : ∃ t ∈ turns a k, t.1.length = b ∧ t.2.length = c ∧ (∀ x ∈ t.1 ++ t.2, x < a + 1) ∧
      n = code (a + 1) id t.1 t.2 := by
  obtain ⟨⟨p, q, r⟩, ho, rfl⟩ := List.mem_map.mp h
  obtain ⟨ho, l⟩ := List.mem_filter.mp ho
  obtain ⟨la, l⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨lb, lc⟩ := Bool.and_eq_true_iff.mp l
  have l : p.length = a := Nat.eq_of_beq_eq_true la
  have good : ∀ l ∈ [List.range a, k.1, k.2], l.Nodup ∧ ∀ x ∈ l, x ∈ List.range (a + 1) :=
    List.forall_mem_cons.mpr ⟨⟨Absent.range_nodup a, fun x h => List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp h))⟩,
      List.forall_mem_cons.mpr ⟨⟨F.1.1, fun x h => List.mem_range.mpr (F.2 x (List.mem_append_left _ h))⟩,
        List.forall_mem_singleton.mpr ⟨F.1.2, fun x h => List.mem_range.mpr (F.2 x (List.mem_append_right _ h))⟩⟩⟩
  have good : ∀ l ∈ [p, q, r], l.Nodup ∧ ∀ x ∈ l, x ∈ List.range (a + 1) := fun l hl => by
    rcases List.mem_append.mp ho with h | h
    · exact good l ((orders_perm h).mem_iff.mp hl)
    · have hl : l ∈ [List.range a, k.1, k.2].map List.reverse := (orders_perm h).mem_iff.mp hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      exact ⟨Bij.nodup_back.mpr (good m hm).1, fun x h => (good m hm).2 x (List.mem_reverse.mp h)⟩
  obtain ⟨hp, op⟩ := good p (.head _)
  obtain ⟨_, oq⟩ := good q (.tail _ (.head _))
  obtain ⟨_, or⟩ := good r (.tail _ (.tail _ (.head _)))
  have o : ∀ x ∈ q ++ r, x ∈ List.range (a + 1) := fun x h => (List.mem_append.mp h).elim (oq x) (or x)
  have one : ∀ x ∈ q ++ r, x ∉ p → ∀ y ∈ q ++ r, y ∉ p → x = y := fun x hx nx y hy ny => by
    by_cases e : x = y
    · exact e
    have n : (x :: y :: p).Nodup := List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim e nx, List.nodup_cons.mpr ⟨ny, hp⟩⟩
    have := length_le_of_nodup n (List.forall_mem_cons.mpr ⟨o x hx, List.forall_mem_cons.mpr ⟨o y hy, op⟩⟩)
    rw [List.length_range, List.length_cons, List.length_cons] at this
    omega
  have same : ∀ x ∈ q ++ r, pos x (names (List.range 6) p q r) = place p x := fun x hx => (names_one one hx).trans place_eq.symm
  refine ⟨label (p, q, r), List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ho, la⟩, rfl⟩, (List.length_map _).trans (Nat.eq_of_beq_eq_true lb),
    (List.length_map _).trans (Nat.eq_of_beq_eq_true lc), ?_, ?_⟩
  · show ∀ x ∈ q.map _ ++ r.map _, _
    rw [← List.map_append]
    intro x h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    show pos y (names (List.range 6) p q r) < _
    rw [same y hy, place_eq]
    by_cases c : y ∈ p
    · have := pos_lt hp c; omega
    · have := pos_new [] c
      rw [List.append_nil] at this
      rw [this]; show p.length + 0 < _; omega
  · rw [code_eq, code_eq, List.map_id]
    show _ = (q.map (pos · (names (List.range 6) p q r)) ++ r.map (pos · (names (List.range 6) p q r))).foldr _ 0
    rw [← List.map_append]
    exact congrArg _ (List.map_congr_left fun x hx => (same x hx).symm)

/-- **From finitely many refutations to tables for any six fields.** -/
theorem never_of {a b c : Nat} {s : List Nat} {ks : List (Word × Word)} (ha : a < 6) (f : fine a ks = true)
    (h : covered a b c (a :: b :: c :: s) ks = true) (no : ∀ k ∈ ks, Refuted a k.1 k.2) : Never (a :: b :: c :: s) :=
  fun α _ ws xs p q r hx h₆ hp hq hr op oq or S e => by
  obtain ⟨⟨_, T⟩, _, nq, nr, lt, sh, nt⟩ := to_names S hx hp hq hr op oq or
  have nt := nt h₆
  rw [e] at sh
  obtain rfl : p.length = a := (List.cons.inj e).1
  rw [h₆] at T lt
  generalize q.map (fun x => pos x (names xs p q r)) = q' at *
  generalize r.map (fun x => pos x (names xs p q r)) = r' at *
  have lq := (List.cons.inj (List.cons.inj sh).2).1
  have lr := (List.cons.inj (List.cons.inj (List.cons.inj sh).2).2).1
  have oq : ∀ x ∈ q', x < 6 := fun x h => lt x (List.mem_append_left _ h)
  have or : ∀ x ∈ r', x < 6 := fun x h => lt x (List.mem_append_right _ h)
  -- a list is an order of its fields
  have set {l : Word} (hl : l.Nodup) (o : ∀ x ∈ l, x < 6) : l.Perm ((List.range 6).filter fun x => decide (x ∈ l)) :=
    Extra.same_perm ((Absent.range_nodup 6).sublist List.filter_sublist) hl fun x => by
      rw [List.mem_filter, decide_eq_true_iff, List.mem_range]
      exact ⟨fun h => ⟨o x h, h⟩, And.right⟩
  have order {l : Word} (hl : l.Nodup) (o : ∀ x ∈ l, x < 6) : l ∈ perms ((List.range 6).filter fun x => decide (x ∈ l)) :=
    List.mem_filter.mpr ⟨mem_seqs_of hl (fun _ h => (set hl o).mem_iff.mp h) (Nat.le_of_eq (set hl o).length_eq),
      (set hl o).length_eq ▸ Nat.beq_refl _⟩
  have m : ((List.range 6).filter (fun x => decide (x ∈ q')), (List.range 6).filter fun x => decide (x ∈ r')) ∈
      sets p.length b c (p.length :: b :: c :: s) := by
    refine List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨mem_subs, ?_⟩, List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨mem_subs, ?_⟩, Bool.and_eq_true_iff.mpr ⟨?_, decide_eq_true ?_⟩⟩, rfl⟩⟩
    · rw [← (set nq oq).length_eq, lq]; exact Nat.beq_refl _
    · rw [← (set nr or).length_eq, lr]; exact Nat.beq_refl _
    · have e : ∀ x, x ∈ (List.range 6).filter (fun x => decide (x ∈ q')) ++ (List.range 6).filter (fun x => decide (x ∈ r')) ↔
          x ∈ q' ++ r' := fun x => by
        rw [List.mem_append, List.mem_append, (set nq oq).mem_iff, (set nr or).mem_iff]
      have nt := List.all_eq_true.mp nt
      refine List.all_eq_true.mpr fun x h => ?_
      have := nt x ((e x).mp h)
      rwa [show (fun x => Nat.blt x p.length || decide (x ∈ q' ++ r')) = fun x => Nat.blt x p.length || decide (x ∈
        (List.range 6).filter (fun x => decide (x ∈ q')) ++ (List.range 6).filter (fun x => decide (x ∈ r'))) from
          funext fun x => congrArg _ (decide_eq_decide.mpr (e x).symm)] at this
    · rw [← sh]; exact (shape_perm (.refl _) (set nq oq) (set nr or)).symm
  obtain ⟨low, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ m)
  have h := List.all_eq_true.mp h _ (order nq oq)
  have h := bits_sound (List.all_eq_true.mp h _ (order nr or))
  have low : ∀ x ∈ q' ++ r', x < p.length + 1 := fun x h => Nat.blt_eq.mp (List.all_eq_true.mp low x (List.mem_append.mpr
    ((List.mem_append.mp h).imp (set nq oq).mem_iff.mp (set nr or).mem_iff.mp)))
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
  have F := List.all_eq_true.mp f k hk
  rw [Bool.and_eq_true_iff, decide_eq_true_iff] at F
  have F := And.intro F.1 fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp F.2 x hx)
  obtain ⟨t, ht, l₁, l₂, o, e⟩ := numbers_sound F h
  have R := (no k hk).of_turn (Nat.le_of_lt ha) F.1.1 F.1.2 (fun x h => Nat.lt_of_lt_of_le (F.2 x (List.mem_append_left _ h)) ha)
    (fun x h => Nat.lt_of_lt_of_le (F.2 x (List.mem_append_right _ h)) ha) ht
  rw [code_eq, code_eq, List.map_id, List.map_id] at e
  have e := digits_inj (by rw [List.length_append, List.length_append, l₁, l₂, lq, lr]) low o e
  obtain ⟨e₁, e₂⟩ := List.append_inj e (lq.trans l₁.symm)
  rw [← e₁, ← e₂] at R
  exact R _ T

end Cleap.Trace.Obs.FieldsEnv.Three
