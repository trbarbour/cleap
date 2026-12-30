import Cleap.Bridge.REP137Minority
import Cleap.Bridge.REP138Slots
import Cleap.Bridge.REP140Three

/-!
# Cleap.Bridge.REP174Words: from answers that fit to words (step REP174)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md. A *row* is an answer to each question: whether a field is there, for `(x, x)`,
and whether `x` comes before `y`, for `(x, y)`. Some rows are given that show what the words of each view say (`Shows`). Each row
is one word then.

* **`Lawful r xs`**: only fields that are there come before others, of two that are there exactly one comes first, and this is transitive.
* **`word r xs`**: the fields that are there, sorted in. **`says_word`**: a lawful row gives a word that says just this.
  `lawful_iff`: only lawful rows come from words. **`word_without`**: leaving out a field and making the word commute.
* **`lawful_of_shows`**: with four fields or more, rows that show views are lawful, since three fields are always seen together in some view.
* **`rows_glue`**: so their words are global words of the views, each as often. **`glued_iff`**: such rows are there exactly if such words are.

There may be any number of rows, and equal rows stay as many equal words.
-/

namespace Cleap.Trace.Obs.FieldsEnv.FromRows

open Minority (says Sees says_without says_mem)

variable {α : Type} [DecidableEq α]

/-! ## The shared wording of steps REP169 to REP175 -/

/-- **`k` words for each field, that agree**: each without its field, and any two views on what they share, as multisets. -/
structure Parts (k : Nat) (P : α → List (List α)) (xs : List α) : Prop where
  size : ∀ m ∈ xs, (P m).length = k
  nodup : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup
  over : ∀ m ∈ xs, ∀ w ∈ P m, ∀ x ∈ w, x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ((P i).map (without j)).Perm ((P j).map (without i))

/-- Two lists of rows say the same to the features `S`, read together, each as often. The rows may be of two kinds. -/
def Like {ρ σ φ : Type} (a : ρ → φ → Bool) (b : σ → φ → Bool) (S : List φ) (A : List ρ) (B : List σ) : Prop :=
  (A.map fun r => S.map (a r)).Perm (B.map fun r => S.map (b r))

/-- **Global rows that show the views**: without each field they say what its words say. -/
def Shows (P : α → List (List α)) (xs : List α) (rows : List (α × α → Bool)) : Prop :=
  ∀ m ∈ xs, ∀ qs : List (α × α), (∀ q ∈ qs, Sees m q) → Like (fun w q => says q w) (fun r q => r q) qs (P m) rows

/-! ## Lawful rows -/

/-- **The answers of a word**, without the word. -/
structure Lawful (r : α × α → Bool) (xs : List α) : Prop where
  /-- Only fields that are there come before others. -/
  there : ∀ x ∈ xs, ∀ y ∈ xs, r (x, y) = true → r (x, x) = true ∧ r (y, y) = true
  /-- Not both ways. -/
  strict : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → r (x, y) = true → r (y, x) = false
  /-- One of two fields that are there comes first. -/
  total : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → r (x, x) = true → r (y, y) = true → r (x, y) = true ∨ r (y, x) = true
  trans : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, x ≠ y → y ≠ z → x ≠ z → r (x, y) = true → r (y, z) = true → r (x, z) = true

omit [DecidableEq α] in
theorem lawful_all {r : α × α → Bool} {xs : List α} : ((∀ x ∈ xs, ∀ y ∈ xs, r (x, y) = true → r (x, x) = true ∧ r (y, y) = true) ∧
    (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → r (x, y) = true → r (y, x) = false) ∧
    (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → r (x, x) = true → r (y, y) = true → r (x, y) = true ∨ r (y, x) = true) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, x ≠ y → y ≠ z → x ≠ z → r (x, y) = true → r (y, z) = true → r (x, z) = true) ↔ Lawful r xs :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.there, h.strict, h.total, h.trans⟩⟩

instance (r : α × α → Bool) (xs : List α) : Decidable (Lawful r xs) :=
  have : Decidable (∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, x ≠ y → y ≠ z → x ≠ z → r (x, y) = true → r (y, z) = true → r (x, z) = true) :=
    @List.decidableBAll _ _ (fun _ => List.decidableBAll _ _) xs
  decidable_of_iff _ lawful_all

omit [DecidableEq α] in
theorem Lawful.sub {r : α × α → Bool} {xs ys : List α} (h : Lawful r xs) (s : ∀ y ∈ ys, y ∈ xs) : Lawful r ys :=
  ⟨fun x hx y hy => h.there x (s x hx) y (s y hy), fun x hx y hy => h.strict x (s x hx) y (s y hy),
    fun x hx y hy => h.total x (s x hx) y (s y hy), fun x hx y hy z hz => h.trans x (s x hx) y (s y hy) z (s z hz)⟩

/-! ## What a word says -/

theorem says_has {x : α} {w : List α} : says (x, x) w = true ↔ x ∈ w := by
  rw [show says (x, x) w = decide (x ∈ w) from ite_eq_left rfl, decide_eq_true_iff]

/-- For a word without repetitions: `x` before `y`, by the first field. -/
theorem says_cons {a x y : α} {w : List α} (hd : (a :: w).Nodup) (ne : x ≠ y) :
    says (x, y) (a :: w) = true ↔ (x = a ∧ y ∈ w) ∨ says (x, y) w = true := by
  obtain ⟨ha, hd⟩ := List.nodup_cons.mp hd
  have one (l : List α) : says (x, y) l = true ↔ TwoExtra.keep x y l = [x, y] := by
    rw [show says (x, y) l = decide (TwoExtra.keep x y l = [x, y]) from ite_eq_right ne, decide_eq_true_iff]
  have mem {z : α} {l : List α} : z ∈ TwoExtra.keep x y l ↔ z ∈ l ∧ (z = x ∨ z = y) := ThreeExtra.mem_keep
  rw [one, one]
  have step : TwoExtra.keep x y (a :: w) = if a = x ∨ a = y then a :: TwoExtra.keep x y w else TwoExtra.keep x y w := by
    unfold TwoExtra.keep
    rw [List.filter_cons]
    by_cases c : a = x ∨ a = y
    · rw [ite_eq_left c, ite_eq_left (decide_eq_true c)]
    · rw [ite_eq_right c, ite_eq_right fun h => c (of_decide_eq_true h)]
  rw [step]
  have kd : (TwoExtra.keep x y w).Nodup := hd.sublist List.filter_sublist
  by_cases ax : a = x
  · cases ax
    rw [ite_eq_left (.inl rfl)]
    have no : ¬ TwoExtra.keep a y w = [a, y] := fun e => ha (mem.mp (e ▸ List.mem_cons_self)).1
    refine ⟨fun e => .inl ⟨rfl, (mem.mp ((List.cons.inj e).2 ▸ List.mem_cons_self : y ∈ TwoExtra.keep a y w)).1⟩, fun h => ?_⟩
    have hy := (h.resolve_right no).2
    refine congrArg (a :: ·) ?_
    have := ThreeExtra.one_field (x := y) kd fun z hz => (mem.mp hz).2.resolve_left fun e => ha (e ▸ (mem.mp hz).1)
    rwa [decide_eq_true (mem.mpr ⟨hy, .inr rfl⟩), ite_eq_left rfl] at this
  · have ax' : ¬ x = a := fun e => ax e.symm
    by_cases ay : a = y
    · cases ay
      rw [ite_eq_left (.inr rfl)]
      refine ⟨fun e => (ax (List.cons.inj e).1).elim, fun h => ?_⟩
      have e := h.resolve_left fun h => ax' h.1
      exact (ha (mem.mp (e ▸ List.mem_cons_of_mem _ List.mem_cons_self : a ∈ TwoExtra.keep x a w)).1).elim
    · rw [ite_eq_right fun h => h.elim ax ay]
      exact ⟨.inr, fun h => h.resolve_left fun h => ax' h.1⟩

/-- **A word without repetitions is lawful.** -/
theorem lawful_word {xs : List α} : ∀ {w : List α}, w.Nodup → Lawful (fun q => says q w) xs := fun {w} hd => by
  have strict : ∀ {w : List α}, w.Nodup → ∀ {x y : α}, x ≠ y → says (x, y) w = true → ¬ says (y, x) w = true := by
    intro w
    induction w with
    | nil => intro _ x y _ h; exact absurd (says_mem h).1 nofun
    | cons a w ih =>
      intro hd x y ne h h'
      have ha := (List.nodup_cons.mp hd).1
      rcases (says_cons hd ne).mp h with ⟨e, _⟩ | k <;> rcases (says_cons hd ne.symm).mp h' with ⟨e', _⟩ | k'
      · exact ne (e.trans e'.symm)
      · exact ha (e ▸ (says_mem k').2)
      · exact ha (e' ▸ (says_mem k).2)
      · exact ih (List.nodup_cons.mp hd).2 ne k k'
  have total : ∀ {w : List α}, w.Nodup → ∀ {x y : α}, x ≠ y → x ∈ w → y ∈ w → says (x, y) w = true ∨ says (y, x) w = true := by
    intro w
    induction w with
    | nil => intro _ x y _ h; cases h
    | cons a w ih =>
      intro hd x y ne hx hy
      rcases List.mem_cons.mp hx with e | kx
      · exact .inl ((says_cons hd ne).mpr (.inl ⟨e, (List.mem_cons.mp hy).resolve_left fun e' => ne (e.trans e'.symm)⟩))
      · rcases List.mem_cons.mp hy with e | ky
        · exact .inr ((says_cons hd ne.symm).mpr (.inl ⟨e, kx⟩))
        · exact (ih (List.nodup_cons.mp hd).2 ne kx ky).imp (fun h => (says_cons hd ne).mpr (.inr h))
            fun h => (says_cons hd ne.symm).mpr (.inr h)
  have trans : ∀ {w : List α}, w.Nodup → ∀ {x y z : α}, x ≠ y → y ≠ z → x ≠ z → says (x, y) w = true → says (y, z) w = true →
      says (x, z) w = true := by
    intro w
    induction w with
    | nil => intro _ x y _ _ _ _ h; exact absurd (says_mem h).1 nofun
    | cons a w ih =>
      intro hd x y z xy yz xz h h'
      have ha := (List.nodup_cons.mp hd).1
      rcases (says_cons hd yz).mp h' with ⟨rfl, _⟩ | h'
      · rcases (says_cons hd xy).mp h with ⟨rfl, _⟩ | h
        · exact (xy rfl).elim
        · exact (ha (says_mem h).2).elim
      · refine (says_cons hd xz).mpr (((says_cons hd xy).mp h).imp (fun h => ⟨h.1, (says_mem h').2⟩) fun h => ?_)
        exact ih (List.nodup_cons.mp hd).2 xy yz xz h h'
  exact ⟨fun x _ y _ h => ⟨says_has.mpr (says_mem h).1, says_has.mpr (says_mem h).2⟩,
    fun x _ y _ ne h => Bool.eq_false_iff.mpr (strict hd ne h),
    fun x _ y _ ne h h' => total hd ne (says_has.mp h) (says_has.mp h'),
    fun x _ y _ z _ xy yz xz h h' => trans hd xy yz xz h h'⟩

/-! ## The word of a row -/

/-- Puts a field in front of the first one that it comes before. -/
def put (r : α × α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: w => if r (x, y) then x :: y :: w else y :: put r x w

/-- **The word of a row**: the fields that are there, sorted in one after the other. -/
def word (r : α × α → Bool) : List α → List α
  | [] => []
  | x :: xs => if r (x, x) then put r x (word r xs) else word r xs

omit [DecidableEq α] in
theorem put_perm {r : α × α → Bool} {x : α} : ∀ w : List α, (put r x w).Perm (x :: w)
  | [] => .refl _
  | y :: w => by
    unfold put
    by_cases c : r (x, y) = true
    · rw [ite_eq_left c]
    · rw [ite_eq_right c]; exact ((put_perm w).cons y).trans (.swap ..)

omit [DecidableEq α] in
theorem mem_word {r : α × α → Bool} {x : α} : ∀ {xs : List α}, x ∈ word r xs ↔ x ∈ xs ∧ r (x, x) = true
  | [] => ⟨nofun, nofun⟩
  | y :: xs => by
    have ih := mem_word (r := r) (x := x) (xs := xs)
    unfold word
    by_cases c : r (y, y) = true
    · rw [ite_eq_left c, (put_perm _).mem_iff, List.mem_cons, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun e => ⟨.inl e, e ▸ c⟩) fun h => ⟨.inr h.1, h.2⟩, fun h => h.1.imp id fun a => ⟨a, h.2⟩⟩
    · rw [ite_eq_right c, ih, List.mem_cons]
      exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left fun e => c (e ▸ h.2), h.2⟩⟩

omit [DecidableEq α] in
theorem word_nodup {r : α × α → Bool} : ∀ {xs : List α}, xs.Nodup → (word r xs).Nodup
  | [], _ => .nil
  | y :: xs, hd => by
    obtain ⟨hy, hd⟩ := List.nodup_cons.mp hd
    have ih := word_nodup (r := r) hd
    unfold word
    by_cases c : r (y, y) = true
    · rw [ite_eq_left c, (put_perm _).nodup_iff]
      exact List.nodup_cons.mpr ⟨fun h => hy (mem_word.mp h).1, ih⟩
    · rwa [ite_eq_right c]

/-- If the word says yes only where the row does, that is so with one field more. -/
theorem put_says {r : α × α → Bool} {xs : List α} (L : Lawful r xs) {a : α} (ha : a ∈ xs) (here : r (a, a) = true) :
    ∀ {w : List α}, (∀ x ∈ w, x ∈ xs ∧ r (x, x) = true) → a ∉ w → w.Nodup →
      (∀ x y, x ≠ y → says (x, y) w = true → r (x, y) = true) →
      ∀ x y, x ≠ y → says (x, y) (put r a w) = true → r (x, y) = true
  | [], _, _, _, _ => fun x y ne h => by
    obtain ⟨hx, hy⟩ := says_mem h
    exact (ne ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm)).elim
  | b :: w, hw, na, hd, ok => fun x y ne h => by
    obtain ⟨hb, hd'⟩ := List.nodup_cons.mp hd
    have ab : a ≠ b := fun e => na (e ▸ List.mem_cons_self)
    have na' : a ∉ w := fun h => na (List.mem_cons_of_mem _ h)
    unfold put at h
    by_cases c : r (a, b) = true
    · rw [ite_eq_left c] at h
      rcases (says_cons (List.nodup_cons.mpr ⟨na, hd⟩) ne).mp h with ⟨rfl, hy⟩ | h
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact c
        · -- What comes after `b` comes after `a`.
          have by_ : b ≠ y := fun e => hb (e ▸ hy)
          exact L.trans _ ha b (hw b List.mem_cons_self).1 y (hw y (List.mem_cons_of_mem _ hy)).1 ab by_ ne c
            (ok b y by_ ((says_cons hd by_).mpr (.inl ⟨rfl, hy⟩)))
      · exact ok x y ne h
    · rw [ite_eq_right c] at h
      have hp : (b :: put r a w).Nodup := (((put_perm w).cons b).nodup_iff).mpr
        (List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim (fun e => ab e.symm) hb, List.nodup_cons.mpr ⟨na', hd'⟩⟩)
      rcases (says_cons hp ne).mp h with ⟨rfl, hy⟩ | h
      · rcases List.mem_cons.mp ((put_perm w).mem_iff.mp hy) with rfl | hy
        · exact (L.total _ ha _ (hw _ List.mem_cons_self).1 ab here (hw _ List.mem_cons_self).2).resolve_left c
        · exact ok _ y ne ((says_cons hd ne).mpr (.inl ⟨rfl, hy⟩))
      · exact put_says L ha here (fun z hz => hw z (List.mem_cons_of_mem _ hz)) na' hd'
          (fun u v uv h => ok u v uv ((says_cons hd uv).mpr (.inr h))) x y ne h

theorem word_yes {r : α × α → Bool} : ∀ {xs : List α}, xs.Nodup → Lawful r xs →
    ∀ x y, x ≠ y → says (x, y) (word r xs) = true → r (x, y) = true
  | [], _, _ => fun _ _ _ h => absurd (says_mem h).1 nofun
  | a :: xs, hd, L => fun x y ne h => by
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hd
    have ih := word_yes hd (L.sub fun _ => List.mem_cons_of_mem _)
    unfold word at h
    by_cases c : r (a, a) = true
    · rw [ite_eq_left c] at h
      exact put_says L List.mem_cons_self c (fun x hx => have h := mem_word.mp hx; ⟨List.mem_cons_of_mem _ h.1, h.2⟩)
        (fun h => ha (mem_word.mp h).1) (word_nodup hd) ih x y ne h
    · rw [ite_eq_right c] at h
      exact ih x y ne h

/-- **The word of a lawful row says what the row says.** -/
theorem says_word {r : α × α → Bool} {xs : List α} (hn : xs.Nodup) (L : Lawful r xs) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) :
    says (x, y) (word r xs) = r (x, y) := by
  by_cases e : x = y
  · cases e
    refine Bool.eq_iff_iff.mpr (says_has.trans (mem_word.trans ⟨And.right, fun h => ⟨hx, h⟩⟩))
  · refine Bool.eq_iff_iff.mpr ⟨word_yes hn L x y e, fun h => ?_⟩
    obtain ⟨tx, ty⟩ := L.there x hx y hy h
    -- One of the two comes first in the word, and it isn't `y`.
    refine ((lawful_word (xs := xs) (word_nodup (r := r) hn)).total x hx y hy e (says_has.mpr (mem_word.mpr ⟨hx, tx⟩))
      (says_has.mpr (mem_word.mpr ⟨hy, ty⟩))).resolve_right fun h' => ?_
    have := L.strict x hx y hy e h
    rw [word_yes hn L y x (Ne.symm e) h'] at this
    cases this

/-- **Exactly the lawful rows come from words** over the fields without repetitions. -/
theorem lawful_iff {r : α × α → Bool} {xs : List α} (hn : xs.Nodup) : Lawful r xs ↔
    ∃ w : List α, w.Nodup ∧ (∀ x ∈ w, x ∈ xs) ∧ ∀ x ∈ xs, ∀ y ∈ xs, says (x, y) w = r (x, y) := by
  refine ⟨fun L => ⟨word r xs, word_nodup hn, fun x hx => (mem_word.mp hx).1, fun x hx y hy => says_word hn L hx hy⟩, ?_⟩
  rintro ⟨w, hd, _, h⟩
  have L := lawful_word (xs := xs) hd
  exact ⟨fun x hx y hy a => by
      have := L.there x hx y hy ((h x hx y hy).trans a)
      exact ⟨(h x hx x hx).symm.trans this.1, (h y hy y hy).symm.trans this.2⟩,
    fun x hx y hy ne a => (h y hy x hx).symm.trans (L.strict x hx y hy ne ((h x hx y hy).trans a)),
    fun x hx y hy ne a b => (L.total x hx y hy ne ((h x hx x hx).trans a) ((h y hy y hy).trans b)).imp
      (h x hx y hy).symm.trans (h y hy x hx).symm.trans,
    fun x hx y hy z hz xy yz xz a b => (h x hx z hz).symm.trans (L.trans x hx y hy z hz xy yz xz ((h x hx y hy).trans a)
      ((h y hy z hz).trans b))⟩

/-- **The word of a row is the only one**, and gives a word back. -/
theorem word_says {w xs : List α} (hn : xs.Nodup) (hd : w.Nodup) (hw : ∀ x ∈ w, x ∈ xs) : word (fun q => says q w) xs = w :=
  ThreeExtra.eq_of_says (word_nodup hn) hd (fun _ h => (mem_word.mp h).1) hw fun _ hx _ hy => says_word hn (lawful_word hd) hx hy

/-- **Leaving out a field and making the word commute.** -/
theorem word_without {r : α × α → Bool} {xs : List α} (hn : xs.Nodup) (L : Lawful r xs) (m : α) :
    without m (word r xs) = word r (without m xs) := by
  have hy : (without m xs).Nodup := hn.sublist List.filter_sublist
  refine ThreeExtra.eq_of_says (xs := without m xs) ((word_nodup hn).sublist List.filter_sublist) (word_nodup hy)
    (fun x h => ?_) (fun x h => (mem_word.mp h).1) fun x hx y hy' => ?_
  · obtain ⟨h, ne⟩ := mem_without.mp h
    exact mem_without.mpr ⟨(mem_word.mp h).1, ne⟩
  · obtain ⟨hx', nx⟩ := mem_without.mp hx
    obtain ⟨hy'', ny⟩ := mem_without.mp hy'
    have a : says (x, y) (without m (word r xs)) = _ := says_without (n := m) ⟨nx.symm, ny.symm⟩ _
    exact a.trans ((says_word hn L hx' hy'').trans (says_word hy (L.sub fun _ h => (mem_without.mp h).1) hx hy').symm)

/-! ## Rows that show views -/

variable {P : α → List (List α)} {xs : List α} {rows : List (α × α → Bool)}

/-- **Each row says on three fields what some word says**, if there is a field besides these. -/
theorem local_word (S : Shows P xs rows) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) {r : α × α → Bool} (hr : r ∈ rows) (x y z : α) :
    ∃ m ∈ xs, ∃ w ∈ P m, ∀ a ∈ [x, y, z], ∀ b ∈ [x, y, z], says (a, b) w = r (a, b) := by
  obtain ⟨m, hm, no⟩ := Extra.another (few := [x, y, z]) hn h₄
  have sees : ∀ q ∈ ThreeExtra.pairs [x, y, z], Sees m q := fun (a, b) hq =>
    have ⟨ha, hb⟩ := ThreeExtra.mem_pairs.mp hq
    ⟨fun e => no (e ▸ ha), fun e => no (e ▸ hb)⟩
  obtain ⟨w, hw, e⟩ := List.mem_map.mp ((S m hm _ sees).mem_iff.mpr (List.mem_map_of_mem hr))
  exact ⟨m, hm, w, hw, fun a ha b hb => List.map_inj_left.mp e _ (ThreeExtra.mem_pairs.mpr ⟨ha, hb⟩)⟩

/-- **Rows that show views are lawful**, with four fields or more: each law is about three fields at most. -/
theorem lawful_of_shows (S : Shows P xs rows) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (hd : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup) :
    ∀ r ∈ rows, Lawful r xs := fun r hr => by
  have near (x y z : α) : Lawful r [x, y, z] := by
    obtain ⟨m, hm, w, hw, h⟩ := local_word S hn h₄ hr x y z
    have L := lawful_word (xs := [x, y, z]) (hd m hm w hw)
    exact ⟨fun a ha b hb e => by
        have := L.there a ha b hb ((h a ha b hb).trans e)
        exact ⟨(h a ha a ha).symm.trans this.1, (h b hb b hb).symm.trans this.2⟩,
      fun a ha b hb ne e => (h b hb a ha).symm.trans (L.strict a ha b hb ne ((h a ha b hb).trans e)),
      fun a ha b hb ne e e' => (L.total a ha b hb ne ((h a ha a ha).trans e) ((h b hb b hb).trans e')).imp
        (h a ha b hb).symm.trans (h b hb a ha).symm.trans,
      fun a ha b hb c hc ab bc ac e e' => (h a ha c hc).symm.trans (L.trans a ha b hb c hc ab bc ac ((h a ha b hb).trans e)
        ((h b hb c hc).trans e'))⟩
  have m₁ {x y z : α} : x ∈ [x, y, z] := List.mem_cons_self
  have m₂ {x y z : α} : y ∈ [x, y, z] := List.mem_cons_of_mem _ List.mem_cons_self
  have m₃ {x y z : α} : z ∈ [x, y, z] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨fun x _ y _ => (near x y y).there x m₁ y m₂, fun x _ y _ => (near x y y).strict x m₁ y m₂,
    fun x _ y _ => (near x y y).total x m₁ y m₂, fun x _ y _ z _ => (near x y z).trans x m₁ y m₂ z m₃⟩

/-- Lists with the same values are the same up to their order, if a value tells its element. -/
theorem perm_of_map {β γ : Type} [DecidableEq β] {f : β → γ} : ∀ {l l' : List β},
    (∀ x ∈ l, ∀ y ∈ l', f x = f y → x = y) → (l.map f).Perm (l'.map f) → l.Perm l'
  | [], l', _, p => by
    have := p.length_eq
    rw [List.length_map, List.length_map] at this
    exact List.eq_nil_of_length_eq_zero this.symm ▸ .refl _
  | x :: l, l', h, p => by
    obtain ⟨y, hy, e⟩ := List.mem_map.mp (p.mem_iff.mp List.mem_cons_self)
    cases h x List.mem_cons_self y hy e.symm
    have q := Extra.take_out hy
    refine (List.Perm.cons x (perm_of_map (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_of_mem_erase hb)) ?_)).trans q.symm
    exact (p.trans (q.map f)).cons_inv

/-- **The words of the rows are global words of the views.** -/
theorem rows_glue {k : Nat} (h : Parts k P xs) (S : Shows P xs rows) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) :
    Rest.Glues P xs (rows.map fun r => word r xs) where
  clean w hw := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨word_nodup hn, fun x hx => (mem_word.mp hx).1⟩
  gives m hm := by
    have L := lawful_of_shows S hn h₄ h.nodup
    let ys := without m xs
    have sees : ∀ q ∈ ThreeExtra.pairs ys, Sees m q := fun (a, b) hq =>
      have ⟨ha, hb⟩ := ThreeExtra.mem_pairs.mp hq
      ⟨(mem_without.mp ha).2.symm, (mem_without.mp hb).2.symm⟩
    refine perm_of_map (f := fun w => (ThreeExtra.pairs ys).map fun q => says q w) (fun u hu v hv e => ?_) ?_
    · -- A word over the other fields is known from its answers.
      rw [List.map_map] at hv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
      exact ThreeExtra.eq_of_says (xs := ys) (h.nodup m hm u hu) ((word_nodup hn).sublist List.filter_sublist)
        (fun x hx => mem_without.mpr (h.over m hm u hu x hx))
        (fun x hx => have ⟨a, b⟩ := mem_without.mp hx; mem_without.mpr ⟨(mem_word.mp a).1, b⟩)
        fun x hx y hy => List.map_inj_left.mp e _ (ThreeExtra.mem_pairs.mpr ⟨hx, hy⟩)
    · refine (S m hm _ sees).trans (.of_eq ?_)
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun r hr => List.map_congr_left fun (x, y) hq => ?_
      obtain ⟨hx, hy⟩ := ThreeExtra.mem_pairs.mp hq
      exact ((says_without (sees _ hq) _).trans (says_word hn (L r hr) (mem_without.mp hx).1 (mem_without.mp hy).1)).symm

/-- What global words say shows the views. -/
theorem glues_shows {rs : List (List α)} (G : Rest.Glues P xs rs) : Shows P xs (rs.map fun w q => says q w) :=
  fun m hm qs hq => by
    have := (G.gives m hm).map fun w => qs.map fun q => says q w
    unfold Like
    rw [List.map_map] at this ⊢
    refine this.trans (.of_eq (List.map_congr_left fun w _ => List.map_congr_left fun q h => ?_))
    exact says_without (hq q h) w

/-! ## One check for each field -/

/-- The answer to `q` in a list of answers to `S`. -/
def look {φ : Type} [DecidableEq φ] : List φ → List Bool → φ → Bool
  | s :: S, b :: l, q => if s = q then b else look S l q
  | _, _, _ => false

theorem look_map {φ : Type} [DecidableEq φ] {f : φ → Bool} {q : φ} : ∀ {S : List φ}, q ∈ S → look S (S.map f) q = f q
  | s :: S, h => by
    rw [List.map_cons]; unfold look
    by_cases e : s = q
    · rw [ite_eq_left e, e]
    · rw [ite_eq_right e]; exact look_map ((List.mem_cons.mp h).resolve_left fun h => e h.symm)

/-- What is the same for some features is the same for fewer. -/
theorem Like.sub {ρ σ φ : Type} [DecidableEq φ] {a : ρ → φ → Bool} {b : σ → φ → Bool} {S T : List φ} {A : List ρ} {B : List σ}
    (h : Like a b S A B) (s : ∀ q ∈ T, q ∈ S) : Like a b T A B := by
  have := h.map fun l => T.map (look S l)
  unfold Like
  rw [List.map_map, List.map_map] at this
  exact ((List.Perm.of_eq (List.map_congr_left fun _ _ => List.map_congr_left fun q hq => (look_map (s q hq)).symm)).trans this).trans
    (.of_eq (List.map_congr_left fun _ _ => List.map_congr_left fun q hq => look_map (s q hq)))

/-- **It is enough to look at all questions at once**, one check for each field, if the list has all fields. -/
theorem shows_iff (all : ∀ x, x ∈ xs) : Shows P xs rows ↔
    ∀ m ∈ xs, Like (fun w q => says q w) (fun r q => r q) (ThreeExtra.pairs (without m xs)) (P m) rows := by
  constructor
  · exact fun S m hm => S m hm _ fun (a, b) hq => have ⟨ha, hb⟩ := ThreeExtra.mem_pairs.mp hq
      ⟨(mem_without.mp ha).2.symm, (mem_without.mp hb).2.symm⟩
  · exact fun S m hm qs hq => (S m hm).sub fun (a, b) h => ThreeExtra.mem_pairs.mpr
      ⟨mem_without.mpr ⟨all a, (hq _ h).1.symm⟩, mem_without.mpr ⟨all b, (hq _ h).2.symm⟩⟩

/-- **Views have global words exactly if they have global rows**, with four fields or more. -/
theorem glued_iff {k : Nat} (h : Parts k P xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) :
    (∃ rows, Shows P xs rows) ↔ ∃ rs, Rest.Glues P xs rs :=
  ⟨fun ⟨_, S⟩ => ⟨_, rows_glue h S hn h₄⟩, fun ⟨_, G⟩ => ⟨_, glues_shows G⟩⟩

end Cleap.Trace.Obs.FieldsEnv.FromRows
