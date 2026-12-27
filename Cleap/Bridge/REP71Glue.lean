import Cleap.Bridge.REP61Tight

/-!
# Cleap.Bridge.REP71Glue: one list from what's left of it without each field (step REP71)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. For each field `m` a list `s m` without `m` is given. Is there
one list `w` with `without m w = s m` for all of them?

* **`glue`**: the list, computed. It takes the first field `i` and puts it into `s i`, after the members that come
  before `i` in the other lists.
* **`glue_fits`**: with four fields or more it is right, if `s i` without `j` is `s j` without `i` for any two fields.
* `parts_unique`: with three fields or more there is no other list. `glue_without`: from the parts of a list it makes
  that list again.

With three fields the first claim fails: the lists `b, c` and `c, a` and `a, b` agree in pairs, and none fits all three.
The proof needs a fourth field in one place only, for the hypothesis of `split_filter`: one that is none of `i`, `x`
and `y`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Extra

variable {α : Type} [DecidableEq α]

/-! ## Lists -/

theorem without_comm (m n : α) (l : List α) : without m (without n l) = without n (without m l) := by
  unfold without
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun x _ => Bool.and_comm ..

theorem without_append (m : α) (p q : List α) : without m (p ++ q) = without m p ++ without m q :=
  List.filter_append ..

/-- What comes before `i`. -/
def first (i : α) (l : List α) : List α := l.takeWhile fun x => !decide (x = i)

theorem first_split {i : α} : ∀ {p q : List α}, i ∉ p → first i (p ++ i :: q) = p
  | [], q, _ => by
    unfold first
    rw [List.nil_append, List.takeWhile_cons, decide_eq_true rfl]; rfl
  | x :: p, q, h => by
    have hx : x ≠ i := fun e => h (e ▸ List.mem_cons_self)
    unfold first
    rw [List.cons_append, List.takeWhile_cons, decide_eq_false hx]
    exact congrArg (x :: ·) (first_split fun hi => h (List.mem_cons_of_mem _ hi))

theorem first_without {i k : α} (ne : i ≠ k) : ∀ l : List α, first i (without k l) = without k (first i l)
  | [] => rfl
  | x :: l => by
    by_cases hk : x = k
    · subst hk
      have : first i (x :: l) = x :: first i l := by
        unfold first; rw [List.takeWhile_cons, decide_eq_false ne.symm]; rfl
      rw [without_same, this, without_same, first_without ne l]
    · rw [without_other hk]
      by_cases hi : x = i
      · subst hi
        rw [show first x (x :: without k l) = [] from first_split (p := []) List.not_mem_nil,
          show first x (x :: l) = [] from first_split (p := []) List.not_mem_nil]
        rfl
      · have : ∀ l, first i (x :: l) = x :: first i l := fun l => by
          unfold first; rw [List.takeWhile_cons, decide_eq_false hi]; rfl
        rw [this, this, without_other hk, first_without ne l]

theorem filter_no {β : Type} {p : β → Bool} : ∀ {l : List β}, (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filter_cons, h x List.mem_cons_self]
    exact filter_no fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- A list is its members with a property and then the others, if the property is handed on to all that come before. -/
theorem split_filter {β : Type} {p : β → Bool} : ∀ {l : List β}, l.Pairwise (fun x y => p y = true → p x = true) →
    l.filter p ++ l.filter (fun x => !p x) = l
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    have ih := split_filter h₂
    rw [List.filter_cons, List.filter_cons]
    cases hx : p x with
    | true => exact congrArg (x :: ·) ih
    | false =>
      have none : ∀ y ∈ l, p y = false := fun y hy => by
        cases hy' : p y with
        | false => rfl
        | true => rw [h₁ y hy hy'] at hx; cases hx
      have e : l.filter p = [] := filter_no none
      rw [e] at ih ⊢
      exact congrArg (x :: ·) ih

/-- Among more fields than the few there is another one. -/
theorem another {xs few : List α} (hx : xs.Nodup) (h : few.length < xs.length) : ∃ j ∈ xs, j ∉ few :=
  Decidable.byContradiction fun no => Nat.not_le_of_lt h (length_le_of_nodup hx fun j hj =>
    Decidable.byContradiction fun hn => no ⟨j, hj, hn⟩)

/-! ## The list -/

/-- `x` comes before `i` in all lists that have a say. -/
def before (s : α → List α) (i : α) (js : List α) (x : α) : Bool :=
  js.all fun j => decide (j = x) || decide (x ∈ first i (s j))

/-- **The list with these parts.** -/
def glue (s : α → List α) : List α → List α
  | [] => []
  | i :: js => if js.any (fun j => decide (i ∈ s j)) then
      (s i).filter (before s i js) ++ i :: (s i).filter (fun x => !before s i js x) else s i

theorem glue_cons (s : α → List α) (i : α) (js : List α) : glue s (i :: js) =
    if js.any (fun j => decide (i ∈ s j)) then
      (s i).filter (before s i js) ++ i :: (s i).filter (fun x => !before s i js x) else s i := rfl

/-- **Lists that agree**: each without its field, and any two of them on what they share. -/
structure Parts (s : α → List α) (xs : List α) : Prop where
  nodup : ∀ m ∈ xs, (s m).Nodup
  over : ∀ m ∈ xs, ∀ x ∈ s m, x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → without j (s i) = without i (s j)

/-- The parts of one list agree. -/
theorem parts_of {w xs : List α} (hw : w.Nodup) (hs : ∀ x ∈ w, x ∈ xs) : Parts (fun m => without m w) xs where
  nodup _ _ := hw.sublist List.filter_sublist
  over _ _ x hx := ⟨hs x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  agree i _ j _ _ := without_comm j i w

section

variable {s : α → List α} {i : α} {js : List α}

theorem Parts.first_iff (h : Parts s (i :: js)) (hn : (i :: js).Nodup) {x j k : α} (hj : j ∈ js) (hk : k ∈ js)
    (hxk : x ≠ k) (hx : x ∈ first i (s j)) : x ∈ first i (s k) := by
  have hi := (List.nodup_cons.mp hn).1
  have ni : ∀ k ∈ js, i ≠ k := fun k hk e => hi (e ▸ hk)
  by_cases e : j = k
  · exact e ▸ hx
  · have := mem_without.mpr ⟨hx, hxk⟩
    rw [← first_without (ni k hk), h.agree j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk) e,
      first_without (ni j hj)] at this
    exact (mem_without.mp this).1

/-- One list is enough to tell, any that has a say. -/
theorem Parts.before_iff (h : Parts s (i :: js)) (hn : (i :: js).Nodup) {x j : α} (hj : j ∈ js) (hx : x ≠ j) :
    before s i js x = true ↔ x ∈ first i (s j) := by
  unfold before
  rw [List.all_eq_true]
  constructor
  · intro ha
    have := ha j hj
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at this
    exact this.resolve_left hx.symm
  · intro hb k hk
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    by_cases e : k = x
    · exact .inl e
    · exact .inr (h.first_iff hn hj hk (Ne.symm e) hb)

/-- If `i` is in one of the other lists, it is in all. -/
theorem Parts.in_all (h : Parts s (i :: js)) (hn : (i :: js).Nodup) {j k : α} (hj : j ∈ js) (hk : k ∈ js)
    (hi : i ∈ s j) : i ∈ s k := by
  have hi' := (List.nodup_cons.mp hn).1
  by_cases e : j = k
  · exact e ▸ hi
  · have := mem_without.mpr ⟨hi, fun e : i = k => hi' (e ▸ hk)⟩
    rw [h.agree j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk) e] at this
    exact (mem_without.mp this).1

/-- The parts of `s i` before and after `i`, without `j`, are those of `s j`. -/
theorem Parts.sides (h : Parts s (i :: js)) (hn : (i :: js).Nodup) {j : α} (hj : j ∈ js) (hi : i ∈ s j) :
    ∃ p q, s j = p ++ i :: q ∧ (p ++ i :: q).Nodup ∧ without j (s i) = p ++ q ∧
      (∀ x ∈ p, before s i js x = true) ∧ ∀ x ∈ q, before s i js x = false := by
  have hj' := List.mem_cons_of_mem i hj
  obtain ⟨p, q, e⟩ := List.append_of_mem hi
  have hd : (p ++ i :: q).Nodup := e ▸ h.nodup j hj'
  obtain ⟨_, hq, hpq⟩ := List.nodup_append.mp hd
  have hip : i ∉ p := fun hp => hpq i hp i List.mem_cons_self rfl
  have hiq := (List.nodup_cons.mp hq).1
  have ne : ∀ x ∈ p ++ i :: q, x ≠ j := fun x hx => (h.over j hj' x (e ▸ hx)).2
  have hf : first i (s j) = p := by rw [e, first_split hip]
  refine ⟨p, q, e, hd, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [h.agree i List.mem_cons_self j hj' fun e => (List.nodup_cons.mp hn).1 (e ▸ hj), e, without_append,
      without_same, without_self hip, without_self hiq]
  · exact (h.before_iff hn hj (ne x (List.mem_append_left _ hx))).mpr (hf ▸ hx)
  · refine Bool.eq_false_iff.mpr fun hb => ?_
    have := (h.before_iff hn hj (ne x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))).mp hb
    exact hpq x (hf ▸ this) x (List.mem_cons_of_mem _ hx) rfl

end

theorem filter_sides {β : Type} {f : β → Bool} {p q : List β} (hp : ∀ x ∈ p, f x = true) (hq : ∀ x ∈ q, f x = false) :
    (p ++ q).filter f = p ∧ (p ++ q).filter (fun x => !f x) = q := by
  have h₁ : q.filter f = [] := filter_no hq
  have h₂ : p.filter (fun x => !f x) = [] := filter_no fun x hx => by rw [hp x hx]; rfl
  have h₃ : q.filter (fun x => !f x) = q := List.filter_eq_self.mpr fun x hx => by rw [hq x hx]; rfl
  rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr hp, h₁, h₂, h₃]
  exact ⟨List.append_nil _, rfl⟩

/-- **Lists that agree in pairs come from one list**, with four fields or more. -/
theorem glue_fits {s : α → List α} {xs : List α} (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (h : Parts s xs) :
    ∀ m ∈ xs, without m (glue s xs) = s m := by
  match xs, hn, h₄, h with
  | i :: js, hn, h₄, h =>
  have hi := (List.nodup_cons.mp hn).1
  have self : ∀ m ∈ i :: js, without m (s m) = s m := fun m hm => without_self fun hx => (h.over m hm m hx).2 rfl
  have ii := List.mem_cons_self (a := i) (l := js)
  rw [glue_cons]
  cases ha : js.any (fun j => decide (i ∈ s j)) with
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    have no : ∀ j ∈ js, i ∉ s j := fun j hj hs => by
      rw [List.any_eq_true.mpr ⟨j, hj, decide_eq_true hs⟩] at ha; cases ha
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hj
    · exact self _ hm
    · rw [h.agree i ii m hm fun e => hi (e ▸ hj), without_self (no m hj)]
  | true =>
    rw [ite_eq_left rfl]
    obtain ⟨j₀, hj₀, hs⟩ := List.any_eq_true.mp ha
    have all : ∀ j ∈ js, i ∈ s j := fun j hj => h.in_all hn hj₀ hj (decide_eq_true_iff.mp hs)
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hj
    · -- Here a field is needed that is none of three.
      have hd := h.nodup _ hm
      have ho : ∀ f : α → Bool, m ∉ (s m).filter f := fun f hx =>
        (h.over m hm m (List.mem_filter.mp hx).1).2 rfl
      rw [without_append, without_same, without_self (ho _), without_self (ho _)]
      refine split_filter (List.pairwise_iff_forall_sublist.mpr fun {x y} hxy hy => ?_)
      obtain ⟨j, hj, hf⟩ := another (few := [m, x, y]) hn h₄
      have njm : j ≠ m := fun e => hf (e ▸ List.mem_cons_self)
      have njx : x ≠ j := fun e => hf (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have njy : y ≠ j := fun e => hf (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hj := (List.mem_cons.mp hj).resolve_left njm
      obtain ⟨p, q, _, hpq, e, hp, hq⟩ := h.sides hn hj (all j hj)
      have hsub : [x, y].Sublist (p ++ q) := by
        have := hxy.filter fun x => !decide (x = j)
        rw [← e]
        rwa [show [x, y].filter (fun x => !decide (x = j)) = [x, y] from by
          rw [List.filter_cons, decide_eq_false njx, List.filter_cons, decide_eq_false njy]; rfl] at this
      obtain ⟨l₁, l₂, e', h₁, h₂⟩ := List.sublist_append_iff.mp hsub
      match l₁, e' with
      | [], e' =>
        cases e'
        rw [hq y (h₂.subset (List.mem_cons_of_mem _ List.mem_cons_self))] at hy; cases hy
      | z :: _, e' =>
        cases (List.cons.inj e').1
        exact hp _ (h₁.subset List.mem_cons_self)
    · obtain ⟨p, q, e, _, e', hp, hq⟩ := h.sides hn hj (all m hj)
      have ne : i ≠ m := fun e => hi (e ▸ hj)
      have sw : ∀ f : α → Bool, without m ((s i).filter f) = (p ++ q).filter f := fun f => by
        rw [← e']
        unfold without
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun x _ => Bool.and_comm ..
      rw [without_append, without_other ne, sw, sw, (filter_sides hp hq).1, (filter_sides hp hq).2, e]

/-- **There is at most one list with given parts**, with three fields or more. For two there may be two: `a, b` and
`b, a`. -/
theorem parts_unique {w v xs : List α} (hn : xs.Nodup) (h₃ : 3 ≤ xs.length)
    (h : ∀ m ∈ xs, without m w = without m v) : w = v :=
  eq_of_without (fun x y => by
    obtain ⟨m, hm, hf⟩ := another (few := [x, y]) hn h₃
    exact ⟨m, hm, fun e => hf (e ▸ List.mem_cons_self), fun e => hf (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩) h

/-- **From the parts of a list `glue` makes the list again.** -/
theorem glue_without {w xs : List α} (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (hw : w.Nodup) (hs : ∀ x ∈ w, x ∈ xs) :
    glue (fun m => without m w) xs = w :=
  parts_unique hn (Nat.le_of_succ_le h₄) (glue_fits hn h₄ (parts_of hw hs))

/-- The list has no repetitions and only the fields. -/
theorem glue_nodup {s : α → List α} {xs : List α} (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (h : Parts s xs) :
    (glue s xs).Nodup ∧ ∀ x ∈ glue s xs, x ∈ xs := by
  have hf := glue_fits hn h₄ h
  obtain ⟨m, m', hm, hm', ne⟩ := two_of hn (Nat.le_trans (by decide) h₄)
  refine ⟨nodup_of_two ne (hf m hm ▸ h.nodup m hm) (hf m' hm' ▸ h.nodup m' hm'), fun x hx => ?_⟩
  by_cases e : x = m
  · exact e ▸ hm
  · exact (h.over m hm x (hf m hm ▸ mem_without.mpr ⟨hx, e⟩)).1

end Cleap.Trace.Obs.FieldsEnv.Extra
