import Cleap.Bridge.REP140Three
import Cleap.Bridge.REP141Faces

/-!
# Cleap.Bridge.REP175Lists: a table with any number of extra lists, and its pattern (step REP175)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md; results in doc/reports/REPORT-REP175.md.

* `Extras`: a table with its extra lists, as many as there are. **`extras`** gets it from a table from which no tail can be
  left out. **`Extras.cases`**: all lists are absent, or one is empty and all others are absent.
* `Fits` and `Apart`: what the faces say of the lists, in fields and lengths. The order of the lists and that of the fields don't
  matter (`Fits.perm`, `Fits.fields`, `Apart.perm`, `Apart.fields`).
* `pattern`: for each field, which lists have it. `fits` and `apart` are the same tests of a pattern (**`fits_iff`**,
  **`apart_iff`**). Names don't matter (`pattern_names`).
* **`total`**, **`short`**, **`shorts`**: what this says of the lengths of four lists.
* `bags`: all patterns, one order of each. **`mem_bags`**: none is missing.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest.Lists

variable {α β : Type} [DecidableEq α] [DecidableEq β] {ws : List (List α)} {xs ys : List α} {rs ss : List (List α)} {x : α}

/-! ## Tables with extra lists -/

/-- **A table and its extra lists.** Each but the empty one is absent. They can be the same. -/
structure Extras (ws : List (List α)) (xs : List α) (rs : List (List α)) : Prop where
  surplus : Surplus ws xs rs
  empty : [] ∈ ws
  distinct : ws.Nodup
  clean : ∀ a ∈ rs, a.Nodup ∧ ∀ x ∈ a, x ∈ xs
  absent : ∀ a ∈ rs, a ≠ [] → a ∉ ws

/-- The order of the lists doesn't matter. -/
theorem _root_.Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.reorder (S : Surplus ws xs rs) (e : rs.Perm ss) : Surplus ws xs ss :=
  ⟨S.nodup, S.over, fun m hm => (S.all m hm).trans ((e.map _).append_right _)⟩

theorem Extras.perm (E : Extras ws xs rs) (e : rs.Perm ss) : Extras ws xs ss where
  surplus := E.surplus.reorder e
  empty := E.empty
  distinct := E.distinct
  clean a ha := E.clean a (e.mem_iff.mpr ha)
  absent a ha := E.absent a (e.mem_iff.mpr ha)

/-- **From a table from which no tail can be left out**, and lists that give its spare ones. -/
theorem extras {k : Nat} (h : More k ws xs) (F : Firm ws xs) (G : Glues (Extra.spare ws xs) xs rs) (hn : xs.Nodup)
    (h₂ : 2 ≤ xs.length) : Extras ws xs rs :=
  have S := G.surplus h hn
  ⟨S, h.passes.1, F.distinct h.passes, G.clean, fun _ ha ne hw => ne (F.present S hn h₂ h.passes.1 ha hw)⟩

/-- **The two cases**: all lists are absent, with three fields or more each. Or one is empty, and all others are absent, with two
fields or more each. -/
theorem Extras.cases (E : Extras ws xs rs) (hn : xs.Nodup) (h₁ : xs ≠ []) :
    ([] ∉ rs ∧ ∀ a ∈ rs, a ∉ ws ∧ 3 ≤ a.length) ∨
    ∃ ss, rs.Perm ([] :: ss) ∧ [] ∉ ss ∧ ∀ a ∈ ss, a ∉ ws ∧ 2 ≤ a.length := by
  by_cases he : [] ∈ rs
  · obtain ⟨one, _, single⟩ := Support.Glued.empty_once E.surplus.all hn E.distinct E.surplus.nodup h₁ he
    have p := Extra.take_out he
    have no : [] ∉ rs.erase [] := fun a => by
      have := Support.tails_perm [] (p.trans ((Extra.take_out a).cons _))
      rw [one, Support.tails_cons, Support.tails_cons, ite_eq_left (Support.exact_self _)] at this
      omega
    refine .inr ⟨_, p, no, fun a ha => ?_⟩
    have hr : a ∈ rs := p.mem_iff.mpr (.tail _ ha)
    refine ⟨E.absent a hr fun e => no (e ▸ ha), ?_⟩
    match a, ha, hr with
    | [], ha, _ => exact absurd ha no
    | [x], _, hr => exact absurd hr (single x ((E.clean _ hr).2 x (.head _)))
    | _ :: _ :: _, _, _ => exact Nat.le_add_left ..
  · refine .inl ⟨he, fun a ha => ?_⟩
    have no := E.absent a ha fun e => he (e ▸ ha)
    exact ⟨no, Support.Glued.long E.surplus.all hn E.distinct E.surplus.nodup E.empty he ha (E.clean a ha).1 (E.clean a ha).2 no⟩

/-! ## What is tested -/

/-- **What the faces with no list left and with one left say.** A list has `l` fields or more. At most `z` fields are in all
lists. A list that is alone in a face has `o` fields or more. -/
structure Fits (l z o : Nat) (xs : List α) (rs : List (List α)) : Prop where
  long : ∀ a ∈ rs, l ≤ a.length
  zero : (xs.filter fun x => (left x rs).isEmpty).length ≤ z
  one : ∀ x ∈ xs, ∀ a, left x rs = [a] → o ≤ a.length

/-- **What the faces with two lists left say**: the two don't have the same three fields. -/
def Apart (xs : List α) (rs : List (List α)) : Prop :=
  ∀ x ∈ xs, ∀ a b, (left x rs).Perm [a, b] → ¬ (a.length = 3 ∧ ∀ y, y ∈ a ↔ y ∈ b)

theorem left_perm (x : α) (e : rs.Perm ss) : (left x rs).Perm (left x ss) := e.filter _

theorem Fits.perm {l z o : Nat} (F : Fits l z o xs rs) (e : rs.Perm ss) : Fits l z o xs ss where
  long a ha := F.long a (e.mem_iff.mpr ha)
  zero := by
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr fun x _ => ?_))) F.zero
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    exact ⟨fun h => List.perm_nil.mp (h ▸ left_perm x e), fun h => List.perm_nil.mp (h ▸ (left_perm x e).symm)⟩
  one x hx a ha := F.one x hx a (List.perm_singleton.mp (ha ▸ left_perm x e))

theorem Fits.fields {l z o : Nat} (F : Fits l z o xs rs) (e : xs.Perm ys) : Fits l z o ys rs where
  long := F.long
  zero := (e.filter _).length_eq ▸ F.zero
  one x hx := F.one x (e.mem_iff.mpr hx)

theorem Apart.perm (A : Apart xs rs) (e : rs.Perm ss) : Apart xs ss := fun x hx a b h => A x hx a b ((left_perm x e).trans h)

theorem Apart.fields (A : Apart xs rs) (e : xs.Perm ys) : Apart ys rs := fun x hx => A x (e.mem_iff.mpr hx)

/-! ## Patterns -/

/-- Which lists have the field `x`. -/
def mask (rs : List (List α)) (x : α) : List Bool := rs.map fun r => decide (x ∈ r)

/-- **The pattern**: for each field, which lists have it. -/
def pattern (xs : List α) (rs : List (List α)) : List (List Bool) := xs.map (mask rs)

/-- **Other names give the same pattern.** -/
theorem pattern_names {f : α → β} (hf : ∀ x y, f x = f y → x = y) (xs : List α) (rs : List (List α)) :
    pattern (xs.map f) (rs.map (List.map f)) = pattern xs rs := by
  unfold pattern mask
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  show (rs.map (List.map f)).map _ = _
  rw [List.map_map]
  refine List.map_congr_left fun r _ => decide_eq_decide.mpr ⟨fun h => ?_, List.mem_map_of_mem⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.mp h
  exact hf _ _ e ▸ hy

/-- What stands at the places of `false`. -/
def miss {γ : Type} : List Bool → List γ → List γ
  | false :: m, a :: as => a :: miss m as
  | true :: m, _ :: as => miss m as
  | _, _ => []

theorem miss_mask (x : α) : ∀ rs : List (List α), miss (mask rs x) rs = left x rs
  | [] => rfl
  | r :: rs => by
    show miss (decide (x ∈ r) :: mask rs x) (r :: rs) = _
    by_cases h : x ∈ r
    · rw [decide_eq_true h, left_cons_not h]; exact miss_mask x rs
    · rw [decide_eq_false h, left_cons_of h]; exact congrArg _ (miss_mask x rs)

theorem miss_map {γ δ : Type} (f : γ → δ) : ∀ (m : List Bool) (as : List γ), miss m (as.map f) = (miss m as).map f
  | false :: m, _ :: as => congrArg _ (miss_map f m as)
  | true :: m, _ :: as => miss_map f m as
  | [], [] => rfl
  | [], _ :: _ => rfl
  | false :: _, [] => rfl
  | true :: _, [] => rfl

/-- The same pattern by lists: for each of the `k` lists, which fields it has. -/
def rows (k : Nat) : List (List Bool) → List (List Bool)
  | [] => List.replicate k []
  | m :: ms => List.zipWith List.cons m (rows k ms)

/-- Which fields the list `r` has. -/
def row (xs r : List α) : List Bool := xs.map fun x => decide (x ∈ r)

theorem rows_pattern (rs : List (List α)) : ∀ xs : List α, rows rs.length (pattern xs rs) = rs.map (row xs)
  | [] => (List.map_const' ..).symm
  | x :: xs => by
    show List.zipWith List.cons (mask rs x) (rows rs.length (pattern xs rs)) = _
    rw [rows_pattern rs xs]
    unfold mask
    induction rs with
    | nil => rfl
    | cons r rs ih => exact congrArg _ ih

/-- How many places are `true`. -/
def many (r : List Bool) : Nat := r.foldr (fun b n => bif b then n + 1 else n) 0

theorem many_row {r : List α} (hn : xs.Nodup) (hr : r.Nodup) (o : ∀ x ∈ r, x ∈ xs) : many (row xs r) = r.length := by
  have e : ∀ xs : List α, many (row xs r) = (xs.filter fun x => decide (x ∈ r)).length := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      show (bif decide (x ∈ r) then many (row xs r) + 1 else many (row xs r)) = _
      rw [ih, List.filter_cons]
      by_cases h : x ∈ r
      · rw [decide_eq_true h]; rfl
      · rw [decide_eq_false h]; rfl
  rw [e]
  refine Extra.same_length (hn.sublist List.filter_sublist) hr fun x => ?_
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨o x h, h⟩⟩

theorem row_same {a b : List α} (oa : ∀ x ∈ a, x ∈ xs) (ob : ∀ x ∈ b, x ∈ xs) : row xs a = row xs b ↔ ∀ y, y ∈ a ↔ y ∈ b := by
  unfold row
  rw [List.map_inj_left]
  refine ⟨fun h y => ⟨fun hy => ?_, fun hy => ?_⟩, fun h x _ => decide_eq_decide.mpr (h x)⟩
  · exact (decide_eq_decide.mp (h y (oa y hy))).mp hy
  · exact (decide_eq_decide.mp (h y (ob y hy))).mpr hy

/-- Three tests of `Fits`, for a pattern with its rows `R`. -/
def long (l : Nat) (R : List (List Bool)) : Bool := R.all fun r => Nat.ble l (many r)
def zero (z : Nat) (ms : List (List Bool)) : Bool := Nat.ble (ms.filter (·.all id)).length z
def one (o : Nat) (R ms : List (List Bool)) : Bool := ms.all fun m => match miss m R with
  | [a] => Nat.ble o (many a)
  | _ => true

/-- The test of `Apart`. -/
def apart (R ms : List (List Bool)) : Bool := ms.all fun m => match miss m R with
  | [a, b] => !(Nat.beq (many a) 3 && a == b)
  | _ => true

/-- **The tests of `Fits`**, for a pattern of `k` lists. -/
def fits (l z o k : Nat) (ms : List (List Bool)) : Bool := long l (rows k ms) && (zero z ms && one o (rows k ms) ms)

theorem left_empty (x : α) (rs : List (List α)) : (left x rs).isEmpty = (mask rs x).all id := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    show _ = (decide (x ∈ r) && (mask rs x).all id)
    by_cases h : x ∈ r
    · rw [left_cons_not h, decide_eq_true h, ih]; rfl
    · rw [left_cons_of h, decide_eq_false h]; rfl

theorem miss_rows (x : α) : miss (mask rs x) (rows rs.length (pattern xs rs)) = (left x rs).map (row xs) := by
  rw [rows_pattern, miss_map, miss_mask]

section
variable (hn : xs.Nodup) (clean : ∀ a ∈ rs, a.Nodup ∧ ∀ x ∈ a, x ∈ xs)
include hn clean

/-- **The tests say what `Fits` says.** -/
theorem fits_iff {l z o : Nat} : fits l z o rs.length (pattern xs rs) = true ↔ Fits l z o xs rs := by
  have n {a : List α} (ha : a ∈ rs) : many (row xs a) = a.length := many_row hn (clean a ha).1 (clean a ha).2
  have h₁ : long l (rows rs.length (pattern xs rs)) = true ↔ ∀ a ∈ rs, l ≤ a.length := by
    unfold long
    rw [rows_pattern, List.all_map, List.all_eq_true]
    exact forall_congr' fun a => forall_congr' fun ha => by show Nat.ble l (many (row xs a)) = true ↔ _; rw [n ha, Nat.ble_eq]
  have h₂ : zero z (pattern xs rs) = true ↔ (xs.filter fun x => (left x rs).isEmpty).length ≤ z := by
    unfold zero pattern
    rw [Nat.ble_eq, List.filter_map, List.length_map, List.filter_congr fun x _ => left_empty x rs]; rfl
  have h₃ : one o (rows rs.length (pattern xs rs)) (pattern xs rs) = true ↔ ∀ x ∈ xs, ∀ a, left x rs = [a] → o ≤ a.length := by
    show ((xs.map (mask rs)).all _) = true ↔ _
    rw [List.all_map, List.all_eq_true]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    show (match miss (mask rs x) (rows rs.length (pattern xs rs)) with | [a] => Nat.ble o (many a) | _ => true) = true ↔ _
    rw [miss_rows]
    match e : left x rs with
    | [] => exact ⟨fun _ _ => nofun, fun _ => rfl⟩
    | [a] =>
      have ha : a ∈ rs := (mem_left.mp (e ▸ List.mem_cons_self : a ∈ left x rs)).1
      show Nat.ble o (many (row xs a)) = true ↔ _
      rw [n ha, Nat.ble_eq]
      exact ⟨fun h _ e => (List.cons.inj e).1 ▸ h, fun h => h a rfl⟩
    | _ :: _ :: _ => exact ⟨fun _ _ => nofun, fun _ => rfl⟩
  unfold fits
  rw [Bool.and_eq_true, Bool.and_eq_true, h₁, h₂, h₃]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- **So does the test of `Apart`.** -/
theorem apart_iff : apart (rows rs.length (pattern xs rs)) (pattern xs rs) = true ↔ Apart xs rs := by
  show ((xs.map (mask rs)).all _) = true ↔ _
  rw [List.all_map, List.all_eq_true]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  show (match miss (mask rs x) (rows rs.length (pattern xs rs)) with
    | [a, b] => !(Nat.beq (many a) 3 && a == b) | _ => true) = true ↔ _
  rw [miss_rows]
  match e : left x rs with
  | [] => exact ⟨fun _ _ _ p => (nomatch p.length_eq), fun _ => rfl⟩
  | [_] => exact ⟨fun _ _ _ p => (nomatch p.length_eq), fun _ => rfl⟩
  | _ :: _ :: _ :: _ => exact ⟨fun _ _ _ p => (nomatch p.length_eq), fun _ => rfl⟩
  | [a, b] =>
    have ca := clean a (mem_left.mp (e ▸ List.mem_cons_self : a ∈ left x rs)).1
    have cb := clean b (mem_left.mp (e ▸ .tail _ (.head _) : b ∈ left x rs)).1
    show (!(Nat.beq (many (row xs a)) 3 && row xs a == row xs b)) = true ↔ _
    rw [Bool.not_eq_true', Bool.and_eq_false_iff, many_row hn ca.1 ca.2]
    constructor
    · intro h c d p ⟨l, s⟩
      -- The two lists in the other order have the same number of fields.
      have both : a.length = 3 ∧ ∀ y, y ∈ a ↔ y ∈ b := by
        have ha : a ∈ [c, d] := p.mem_iff.mp (.head _)
        have hb : b ∈ [c, d] := p.mem_iff.mp (.tail _ (.head _))
        have hc : c ∈ [a, b] := p.mem_iff.mpr (.head _)
        have to {u : List α} (hu : u ∈ [c, d]) (y : α) : y ∈ u ↔ y ∈ c := by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact .rfl
          · exact List.mem_singleton.mp hu ▸ (s y).symm
        have cc : c.Nodup := by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ca.1
          · exact List.mem_singleton.mp hc ▸ cb.1
        exact ⟨(Extra.same_length ca.1 cc (to ha)).trans l, fun y => (to ha y).trans (to hb y).symm⟩
      rcases h with h | h
      · rw [both.1] at h; cases h
      · rw [(row_same ca.2 cb.2).mpr both.2, beq_self_eq_true] at h; cases h
    · intro h
      cases k : Nat.beq a.length 3 with
      | false => exact .inl rfl
      | true =>
        refine .inr (beq_eq_false_iff_ne.mpr fun r => h a b (.refl _) ⟨Nat.eq_of_beq_eq_true k, (row_same ca.2 cb.2).mp r⟩)

/-- **The lengths of the lists**, from the pattern. -/
theorem lengths_of : (rows rs.length (pattern xs rs)).map many = rs.map List.length := by
  rw [rows_pattern, List.map_map]
  exact List.map_congr_left fun a ha => many_row hn (clean a ha).1 (clean a ha).2

end

/-! ## All patterns -/

/-- All ways to say yes or no `k` times. -/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (masks k).map (true :: ·) ++ (masks k).map (false :: ·)

theorem mem_masks : ∀ m : List Bool, m ∈ masks m.length
  | [] => .head _
  | true :: m => List.mem_append_left _ (List.mem_map_of_mem (mem_masks m))
  | false :: m => List.mem_append_right _ (List.mem_map_of_mem (mem_masks m))

/-- `b` some times, and then the rest. -/
def more {γ : Type} (b : γ) (rest : Nat → List (List γ)) : Nat → List (List γ)
  | 0 => rest 0
  | n + 1 => (more b rest n).map (b :: ·) ++ rest (n + 1)

/-- **All lists of `n` things of `bs`**, one order of each. -/
def bags {γ : Type} : List γ → Nat → List (List γ)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | b :: bs, n => more b (bags bs) n

omit [DecidableEq α] in
/-- **None is missing**: some order of `xs` is there. -/
theorem mem_bags {γ : Type} [DecidableEq γ] (f : α → γ) : ∀ (bs : List γ) (xs : List α), (∀ x ∈ xs, f x ∈ bs) →
    ∃ ys : List α, ys.Perm xs ∧ ys.map f ∈ bags bs xs.length
  | [], [], _ => ⟨[], .nil, .head _⟩
  | [], _ :: _, h => nomatch h _ (.head _)
  | b :: bs, xs, h => by
    have pull {rest : Nat → List (List γ)} {n : Nat} {w : List γ} (hw : w ∈ rest n) :
        ∀ zs : List α, (∀ z ∈ zs, f z = b) → zs.map f ++ w ∈ more b rest (zs.length + n) := fun zs => by
      induction zs with
      | nil =>
        intro _
        rw [List.length_nil, Nat.zero_add]
        cases n with
        | zero => exact hw
        | succ n => exact List.mem_append_right _ hw
      | cons z zs ih =>
        intro hz
        obtain ⟨a, hz⟩ := List.forall_mem_cons.mp hz
        rw [List.length_cons, Nat.succ_add]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih hz, by rw [List.map_cons, a]; rfl⟩)
    have p := List.filter_append_perm (fun x => decide (f x = b)) xs
    obtain ⟨ys, q, hy⟩ := mem_bags f bs (xs.filter fun x => !decide (f x = b)) fun x hx => by
      obtain ⟨hx, ne⟩ := List.mem_filter.mp hx
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at ne
      exact (List.mem_cons.mp (h x hx)).resolve_left ne
    refine ⟨(xs.filter fun x => decide (f x = b)) ++ ys, (q.append_left _).trans p, ?_⟩
    have := pull hy (xs.filter fun x => decide (f x = b)) fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2
    rw [List.map_append, ← p.length_eq, List.length_append]
    exact this

/-- **Each pattern of `k` lists is there**, in some order of the fields. -/
theorem pattern_there (xs : List α) (rs : List (List α)) :
    ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ bags (masks rs.length) xs.length :=
  mem_bags (mask rs) _ xs fun x _ => by
    have := mem_masks (mask rs x)
    rwa [show (mask rs x).length = rs.length from List.length_map _] at this

/-! ## Lengths, the longest first -/

def put (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: l => bif Nat.ble m n then n :: m :: l else m :: put n l

def sort (l : List Nat) : List Nat := l.foldr put []

theorem put_perm (n : Nat) : ∀ l, (put n l).Perm (n :: l)
  | [] => .refl _
  | m :: l => by
    show (bif Nat.ble m n then n :: m :: l else m :: put n l).Perm _
    cases Nat.ble m n with
    | true => exact .refl _
    | false => exact ((put_perm n l).cons m).trans (.swap ..)

theorem sort_perm : ∀ l, (sort l).Perm l
  | [] => .nil
  | n :: l => (put_perm n (sort l)).trans ((sort_perm l).cons n)

/-! ## Four absent lists: lengths -/

theorem sum_le {γ : Type} {g h : γ → Nat} : ∀ xs : List γ, (∀ x ∈ xs, g x ≤ h x) → (xs.map g).sum ≤ (xs.map h).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, a => by
    have b := sum_le xs fun y hy => a y (.tail _ hy)
    have c := a x (.head _)
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega

theorem sum_add {γ : Type} (g h : γ → Nat) : ∀ xs : List γ, (xs.map fun x => g x + h x).sum = (xs.map g).sum + (xs.map h).sum
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.sum_cons, sum_add g h xs]; omega

theorem sum_const {γ : Type} (n : Nat) : ∀ xs : List γ, (xs.map fun _ => n).sum = n * xs.length
  | [] => rfl
  | _ :: xs => by rw [List.map_cons, List.sum_cons, sum_const n xs, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem sum_filter {γ : Type} (p : γ → Bool) : ∀ xs : List γ, (xs.map fun x => (p x).toNat).sum = (xs.filter p).length
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.sum_cons, sum_filter p xs, List.filter_cons]
    cases p x with
    | true => exact Nat.add_comm ..
    | false => exact Nat.zero_add _

/-- One if `a` has the field `x`. -/
def has (a : List α) (x : α) : Nat := (decide (x ∈ a)).toNat

theorem has_yes {a : List α} (h : x ∈ a) : has a x = 1 := by unfold has; rw [decide_eq_true h]; rfl
theorem has_no {a : List α} (h : x ∉ a) : has a x = 0 := by unfold has; rw [decide_eq_false h]; rfl

/-- Is `x` in `c` and not in `d`? -/
def gap (c d : List α) (x : α) : Bool := decide (x ∈ c) && !decide (x ∈ d)

theorem gap_yes {c d : List α} (h : x ∈ c) (h' : x ∉ d) : gap c d x = true := by
  unfold gap; rw [decide_eq_true h, decide_eq_false h']; rfl
theorem gap_out {c d : List α} (h : x ∉ c) : gap c d x = false := by unfold gap; rw [decide_eq_false h]; rfl
theorem gap_both {c d : List α} (h : x ∈ d) : gap c d x = false := by unfold gap; rw [decide_eq_true h]; exact Bool.and_false _

section
variable {a b c d : List α} (hn : xs.Nodup) (clean : ∀ r ∈ [a, b, c, d], r.Nodup ∧ ∀ x ∈ r, x ∈ xs)
include hn clean

theorem sum_has {r : List α} (hr : r ∈ [a, b, c, d]) : (xs.map (has r)).sum = r.length := by
  refine (sum_filter (fun x => decide (x ∈ r)) xs).trans (Extra.same_length (hn.sublist List.filter_sublist) (clean r hr).1 fun x => ?_)
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨(clean r hr).2 x h, h⟩⟩

/-- **All four together** have at most `z` fields more than three times all. -/
theorem total {l z o : Nat} (F : Fits l z o xs [a, b, c, d]) : a.length + b.length + c.length + d.length ≤ 3 * xs.length + z := by
  have s := sum_le (g := fun x => has a x + has b x + has c x + has d x) (h := fun x => 3 + ((left x [a, b, c, d]).isEmpty).toNat) xs
    fun x _ => by
      by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> by_cases hc : x ∈ c <;> by_cases hd : x ∈ d <;>
        simp only [has_yes, has_no, ha, hb, hc, hd, not_false_eq_true] <;> try omega
      rw [left_cons_not ha, left_cons_not hb, left_cons_not hc, left_cons_not hd]; exact Nat.le_refl _
  rw [sum_add, sum_add, sum_add, sum_add, sum_const, sum_filter, sum_has hn clean (.head _), sum_has hn clean (.tail _ (.head _)),
    sum_has hn clean (.tail _ (.tail _ (.head _))), sum_has hn clean (.tail _ (.tail _ (.tail _ (.head _))))] at s
  exact Nat.le_trans s (Nat.add_le_add_left F.zero _)

/-- **One list is too short to be alone.** Then a field that it doesn't have isn't in all others. -/
theorem short {l z o : Nat} (F : Fits l z o xs [a, b, c, d]) (h : d.length < o) :
    a.length + b.length + c.length ≤ 2 * xs.length + d.length := by
  have s := sum_le (g := fun x => has a x + has b x + has c x) (h := fun x => 2 + has d x) xs fun x hx => by
    by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> by_cases hc : x ∈ c <;> by_cases hd : x ∈ d <;>
      simp only [has_yes, has_no, ha, hb, hc, hd, not_false_eq_true] <;> try omega
    have := F.one x hx d (by rw [left_cons_not ha, left_cons_not hb, left_cons_not hc, left_cons_of hd]; rfl)
    omega
  rwa [sum_add, sum_add, sum_add, sum_const, sum_has hn clean (.head _), sum_has hn clean (.tail _ (.head _)),
    sum_has hn clean (.tail _ (.tail _ (.head _))), sum_has hn clean (.tail _ (.tail _ (.tail _ (.head _))))] at s

/-- **Two lists have three fields**, too few to be alone. Then two fields at least aren't in both others. -/
theorem shorts {l z o : Nat} (F : Fits l z o xs [a, b, c, d]) (A : Apart xs [a, b, c, d]) (ho : 3 < o) (h₅ : 5 ≤ xs.length)
    (hc₃ : c.length = 3) (hd₃ : d.length = 3) : a.length + b.length + 2 ≤ 2 * xs.length := by
  have mc : c ∈ [a, b, c, d] := .tail _ (.tail _ (.head _))
  have md : d ∈ [a, b, c, d] := .tail _ (.tail _ (.tail _ (.head _)))
  have pos {r : List α} (l : r.length = 0) (x : α) (h : x ∈ r) : False := by
    rw [List.length_eq_zero_iff.mp l] at h; cases h
  have by_rows := row_same (clean c mc).2 (clean d md).2
  by_cases same : row xs c = row xs d
  · have same := by_rows.mp same
    have s := sum_le (g := fun x => has a x + has b x) (h := fun x => 1 + has c x) xs fun x hx => by
      by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> by_cases hc : x ∈ c <;>
        simp only [has_yes, has_no, ha, hb, hc, not_false_eq_true] <;> try omega
      refine absurd ⟨hc₃, same⟩ (A x hx c d ?_)
      rw [left_cons_not ha, left_cons_not hb, left_cons_of hc, left_cons_of fun h => hc ((same x).mpr h)]
      exact .refl _
    rw [sum_add, sum_add, sum_const, sum_has hn clean (.head _), sum_has hn clean (.tail _ (.head _)), sum_has hn clean mc] at s
    omega
  · have same := fun h => same (by_rows.mpr h)
    -- Each has a field that the other doesn't have.
    have out {c d : List α} (nc : c.Nodup) (nd : d.Nodup) (e : c.length = d.length) (ne : ¬ ∀ y, y ∈ c ↔ y ∈ d) (oc : ∀ x ∈ c, x ∈ xs) :
        1 ≤ (xs.filter (gap c d)).length := Nat.succ_le_of_lt <| Nat.pos_of_ne_zero fun l => ne <| by
      have sub : ∀ x ∈ c, x ∈ d := fun x hx => Decidable.byContradiction fun no =>
        pos l x (List.mem_filter.mpr ⟨oc x hx, gap_yes hx no⟩)
      exact fun y => (same_fields nc sub (Nat.le_of_eq e.symm) y).symm
    have u := out (clean c mc).1 (clean d md).1 (hc₃.trans hd₃.symm) same (clean c mc).2
    have v := out (clean d md).1 (clean c mc).1 (hd₃.trans hc₃.symm) (fun h => same fun y => (h y).symm) (clean d md).2
    have s := sum_le (g := fun x => has a x + has b x + (gap c d x).toNat + (gap d c x).toNat)
      (h := fun _ => 2) xs fun x hx => by
        by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> by_cases hc : x ∈ c <;> by_cases hd : x ∈ d <;>
          simp only [has_yes, has_no, gap_yes, gap_out, gap_both, ha, hb, hc, hd, not_false_eq_true, Bool.toNat_true,
            Bool.toNat_false] <;> try omega
        · have := F.one x hx d (by rw [left_cons_not ha, left_cons_not hb, left_cons_not hc, left_cons_of hd]; rfl)
          omega
        · have := F.one x hx c (by rw [left_cons_not ha, left_cons_not hb, left_cons_of hc, left_cons_not hd]; rfl)
          omega
    rw [sum_add, sum_add, sum_add, sum_const, sum_filter, sum_filter, sum_has hn clean (.head _), sum_has hn clean (.tail _ (.head _))] at s
    omega

end

end Cleap.Trace.Obs.FieldsEnv.Rest.Lists
