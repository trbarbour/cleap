import Cleap.Bridge.REP72Family
import Cleap.Bridge.REP137Minority

/-!
# Cleap.Bridge.REP171Anchors: four rows from what's left of four words, if two presences differ (step REP171)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md; doc/DESIGN.md D24, D33, Q22. For each field `m` four words without `m` are
given, as a multiset, so that any two of these views agree on what they share. When are they what is left of four words? Here two fields
`x` and `y` are there in different words: whether a word has `x` is neither always equal nor always opposite to whether it has `y`.

* Questions and `says` are step REP137's. A **row** has an answer to each question. `Shows`: some rows say in each view what its words
  say. That such rows are words is step REP174. `Parts`, `Like` and `Shows` are the common wording of steps REP169 to REP175.
* **`Anchors`**: a few questions such that words with the same answers to them are the same. `candidate`: the rows, computed from
  anchors. **`seen`**: they are right in every view that has the anchors. **`unique`**: no other rows can be right.
* **`few_rows`**: fewer than `2 ^ t` rows are determined by their columns taken `t` at a time.
* **`cells_same`**: the counting step. With three or four cells, what two questions say together in each cell follows from their total.
* **`anchor_spec`**: the two presences are anchors, with one more question if a pair of words has to be told apart.
* **`glued_iff`**: four rows show the family exactly if the candidate says yes to each pair of questions as often as the words do. No
  test of three questions is needed. **`covers`**: a pair that fails needs every field, together with the anchors.
* `glued_nine`: so nine fields never fail. `glued_two`: seven don't either if the two presences are anchors by themselves.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Anchors

open Minority (says Sees says_without)

variable {α : Type} [DecidableEq α]

/-! ## The definitions -/

/-- **Families that agree**: `k` words for each field, without it, and any two of them agree on what they share, as multisets. For
`k = 3` this is step REP137's `Parts₃`. -/
structure Parts (k : Nat) (P : α → List (List α)) (xs : List α) : Prop where
  size : ∀ m ∈ xs, (P m).length = k
  nodup : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup
  over : ∀ m ∈ xs, ∀ w ∈ P m, ∀ x ∈ w, x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ((P i).map (without j)).Perm ((P j).map (without i))

/-- What a word says to each question of a list. -/
def answers (qs : List (α × α)) (w : List α) : List Bool := qs.map (says · w)

/-- A **row** says something to each question. It need not come from a word. -/
abbrev Row (α : Type) := α × α → Bool

/-- Two lists of rows say the same to the features `S`, read together, each as often. The rows may be of two kinds. -/
def Like {ρ σ φ : Type} (a : ρ → φ → Bool) (b : σ → φ → Bool) (S : List φ) (A : List ρ) (B : List σ) : Prop :=
  (A.map fun r => S.map (a r)).Perm (B.map fun r => S.map (b r))

/-- **Global rows that show the views**: without each field they say what its words say. -/
def Shows (P : α → List (List α)) (xs : List α) (rows : List (α × α → Bool)) : Prop :=
  ∀ m ∈ xs, ∀ qs : List (α × α), (∀ q ∈ qs, Sees m q) → Like (fun w q => says q w) (fun r q => r q) qs (P m) rows

/-- **The test**: for each field and any two questions, as many rows as words say yes to both. -/
def Pairs (P : α → List (List α)) (xs : List α) (rows : List (Row α)) : Prop :=
  ∀ m ∈ xs, ∀ q r, Sees m q → Sees m r → (P m).countP (fun w => says q w && says r w) = rows.countP fun t => t q && t r

/-- **Two questions that cut the words differently**: the answers to each vary, and they are neither always equal nor always
opposite. -/
structure Different (ws : List (List α)) (a b : α × α) : Prop where
  left : ∃ u ∈ ws, ∃ v ∈ ws, says a u ≠ says a v
  right : ∃ u ∈ ws, ∃ v ∈ ws, says b u ≠ says b v
  unequal : ∃ w ∈ ws, says a w ≠ says b w
  equal : ∃ w ∈ ws, says a w = says b w

/-- All questions about some fields. -/
def asks (xs : List α) : List (α × α) := xs.flatMap fun x => xs.map (x, ·)

/-- Two words of the family `m` say the same to all of `ks`, and not to `o`. -/
def Splits (P : α → List (List α)) (ks : List (α × α)) (m : α) (o : α × α) : Prop :=
  (∀ q ∈ o :: ks, Sees m q) ∧ ∃ u ∈ P m, ∃ v ∈ P m, answers ks u = answers ks v ∧ says o u ≠ says o v

/-- **Anchors**: words with the same answers to these questions say the same to every other one. -/
def Anchors (P : α → List (List α)) (xs : List α) (ks : List (α × α)) : Prop := ∀ m ∈ xs, ∀ o, ¬ Splits P ks m o

instance (m : α) (q : α × α) : Decidable (Sees m q) := inferInstanceAs (Decidable (_ ∧ _))

instance (P : α → List (List α)) (ks : List (α × α)) (m : α) (o : α × α) : Decidable (Splits P ks m o) :=
  inferInstanceAs (Decidable (_ ∧ ∃ _ ∈ _, _))

/-- **The splitting question**, if there is one: these questions, and one that tells two words apart that they don't. -/
def anchor (P : α → List (List α)) (xs : List α) (ks : List (α × α)) : List (α × α) :=
  match (asks xs).find? fun o => decide (∃ m ∈ xs, Splits P ks m o) with
  | none => ks
  | some o => o :: ks

/-- A field that none of the questions is about. -/
def free (xs : List α) (qs : List (α × α)) : Option α := xs.find? fun m => decide (∀ q ∈ qs, Sees m q)

/-- What the word with these answers to the anchors says to a question. -/
def row (P : α → List (List α)) (xs : List α) (ks : List (α × α)) (key : List Bool) : Row α := fun q =>
  match free xs (q :: ks) with
  | none => false
  | some n => match (P n).find? fun w => decide (answers ks w = key) with
    | none => false
    | some w => says q w

/-- **The candidate**: a row for each word of one family that has the anchors. -/
def candidate (P : α → List (List α)) (xs : List α) (ks : List (α × α)) : List (Row α) :=
  match free xs ks with
  | none => []
  | some m => (P m).map fun w => row P xs ks (answers ks w)

instance (ws : List (List α)) (a b : α × α) : Decidable (Different ws a b) :=
  decidable_of_iff ((∃ u ∈ ws, ∃ v ∈ ws, says a u ≠ says a v) ∧ (∃ u ∈ ws, ∃ v ∈ ws, says b u ≠ says b v) ∧
    (∃ w ∈ ws, says a w ≠ says b w) ∧ ∃ w ∈ ws, says a w = says b w)
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

/-! ## Few rows are determined by few columns at a time -/

/-- The rows that say yes to all these questions. -/
def yes {β Q : Type} (f : β → Q → Bool) (l : List β) (S : List Q) : Nat := l.countP fun r => S.all (f r)

theorem yes_split {β Q : Type} (f : β → Q → Bool) (l : List β) (S : List Q) (x : Q) :
    yes f l S = yes f (l.filter (f · x)) S + yes f (l.filter (!f · x)) S := by
  unfold yes
  rw [← List.countP_append]
  exact ((List.filter_append_perm (f · x) l).countP_eq _).symm

theorem yes_cons {β Q : Type} (f : β → Q → Bool) (l : List β) (S : List Q) (x : Q) :
    yes f l (x :: S) = yes f (l.filter (f · x)) S := by
  unfold yes
  rw [List.countP_filter]
  exact List.countP_congr fun r _ => by rw [List.all_cons, Bool.and_comm]

/-- **Fewer than `2 ^ t` rows are determined by the columns taken `t` at a time.** Rows that are there twice count twice. -/
theorem few_rows {β γ Q : Type} (f : β → Q → Bool) (g : γ → Q → Bool) : ∀ (qs : List Q) (t : Nat) (A : List β) (B : List γ),
    A.length = B.length → A.length < 2 ^ t → (∀ S : List Q, S.length ≤ t → (∀ q ∈ S, q ∈ qs) → yes f A S = yes g B S) →
    (A.map fun r => qs.map (f r)).Perm (B.map fun r => qs.map (g r))
  | [], _, A, B, e, _, _ => by
    simp only [List.map_nil, List.map_const', e]
    exact .refl _
  | x :: qs, 0, A, B, e, hl, _ => by
    have := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hl)
    subst this
    rw [List.length_eq_zero_iff.mp e.symm]
    exact .refl _
  | x :: qs, t + 1, A, B, e, hl, h => by
    have ih := few_rows f g qs
    have sub {S : List Q} (hS : ∀ q ∈ S, q ∈ qs) : ∀ q ∈ S, q ∈ x :: qs := fun q hq => List.mem_cons_of_mem _ (hS q hq)
    have len {δ : Type} (k : δ → Q → Bool) (l : List δ) : yes k l [] = l.length := by
      unfold yes; exact List.countP_eq_length.mpr fun _ _ => rfl
    -- the rows that say yes to `x`, and the others
    have one : ∀ S : List Q, S.length ≤ t → (∀ q ∈ S, q ∈ qs) →
        yes f (A.filter (f · x)) S = yes g (B.filter (g · x)) S := fun S hs hS => by
      rw [← yes_cons, ← yes_cons]
      exact h _ (Nat.succ_le_succ hs) fun q hq => (List.mem_cons.mp hq).elim (· ▸ List.mem_cons_self) (sub hS q)
    have all : ∀ S : List Q, S.length ≤ t + 1 → (∀ q ∈ S, q ∈ qs) → yes f (A.filter (f · x)) S + yes f (A.filter (!f · x)) S =
        yes g (B.filter (g · x)) S + yes g (B.filter (!g · x)) S := fun S hs hS => by
      rw [← yes_split, ← yes_split]; exact h S hs (sub hS)
    have e₁ : (A.filter (f · x)).length = (B.filter (g · x)).length := by
      have := one [] (Nat.zero_le _) (List.forall_mem_nil _); rwa [len, len] at this
    have e₀ : (A.filter (f · x)).length + (A.filter (!f · x)).length = (B.filter (g · x)).length + (B.filter (!g · x)).length := by
      have := all [] (Nat.zero_le _) (List.forall_mem_nil _); rwa [len, len, len, len] at this
    have eA : (A.filter (f · x)).length + (A.filter (!f · x)).length = A.length := by
      rw [← List.length_append]; exact (List.filter_append_perm (f · x) A).length_eq
    -- if one half is settled, so is the other
    have same {δ ε : Type} {k : δ → Q → Bool} {k' : ε → Q → Bool} {l : List δ} {l' : List ε}
        (p : (l.map fun r => qs.map (k r)).Perm (l'.map fun r => qs.map (k' r))) (S : List Q) (hS : ∀ q ∈ S, q ∈ qs) :
        yes k l S = yes k' l' S := by
      induction S generalizing l l' with
      | nil => rw [len, len]; simpa only [List.length_map] using p.length_eq
      | cons s S ihS =>
        rw [yes_cons, yes_cons]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hS s List.mem_cons_self)
        refine ihS ?_ fun q hq => hS q (List.mem_cons_of_mem _ hq)
        have p := p.filter fun v => v.getD i false
        rw [List.filter_map, List.filter_map] at p
        have at_ {δ : Type} (k : δ → Q → Bool) : ((fun v : List Bool => v.getD i false) ∘ fun r => qs.map (k r)) = (k · qs[i]) :=
          funext fun r => by
            show (qs.map (k r)).getD i false = _
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
        rwa [at_, at_] at p
    have half : ((A.filter (f · x)).map fun r => qs.map (f r)).Perm ((B.filter (g · x)).map fun r => qs.map (g r)) ∧
        ((A.filter (!f · x)).map fun r => qs.map (f r)).Perm ((B.filter (!g · x)).map fun r => qs.map (g r)) := by
      rw [Nat.pow_succ] at hl
      by_cases c : (A.filter (f · x)).length < 2 ^ t
      · have p := ih t _ _ e₁ c one
        exact ⟨p, ih (t + 1) _ _ (by omega) (by rw [Nat.pow_succ]; omega) fun S hs hS => by
          have := all S hs hS; have := same p S hS; omega⟩
      · have p := ih t (A.filter (!f · x)) (B.filter (!g · x)) (by omega) (by omega) fun S hs hS => by
          have := all S (Nat.le_succ_of_le hs) hS; have := one S hs hS; omega
        exact ⟨ih (t + 1) _ _ e₁ (by rw [Nat.pow_succ]; omega) fun S hs hS => by
          have := all S hs hS; have := same p S hS; omega, p⟩
    have join {δ : Type} (k : δ → Q → Bool) (l : List δ) : (l.map fun r => (x :: qs).map (k r)).Perm
        (((l.filter (k · x)).map fun r => qs.map (k r)).map (true :: ·) ++ ((l.filter (!k · x)).map fun r => qs.map (k r)).map
            (false :: ·)) := by
      refine ((List.filter_append_perm (k · x) l).symm.map _).trans (.of_eq ?_)
      rw [List.map_append, List.map_map, List.map_map]
      exact congr (congrArg _ (List.map_congr_left fun r hr => congrArg (· :: qs.map (k r)) (List.mem_filter.mp hr).2))
        (List.map_congr_left fun r hr => congrArg (· :: qs.map (k r)) (Bool.not_eq_true' _ ▸ (List.mem_filter.mp hr).2))
    exact (join f A).trans (((half.1.map _).append (half.2.map _)).trans (join g B).symm)

theorem Like.yes {ρ σ φ : Type} {a : ρ → φ → Bool} {b : σ → φ → Bool} {S : List φ} {A : List ρ} {B : List σ}
    (h : Like a b S A B) : yes a A S = yes b B S := by
  have := h.countP_eq fun v => v.all id
  rw [List.countP_map, List.countP_map] at this
  have e {δ : Type} (k : δ → φ → Bool) (l : List δ) : Anchors.yes k l S = l.countP ((fun v => v.all id) ∘ fun r => S.map (k r)) :=
    List.countP_congr fun r _ => by show _ ↔ (S.map (k r)).all id = true; rw [List.all_map]; exact .rfl
  rw [e, e]; exact this

/-! ## Views share what they both see -/

variable {P : α → List (List α)} {xs : List α} {ks : List (α × α)} {k : Nat}

theorem answers_without {m : α} {qs : List (α × α)} (h : ∀ q ∈ qs, Sees m q) (w : List α) :
    answers qs (without m w) = answers qs w :=
  List.map_congr_left fun q hq => says_without (h q hq) w

/-- **Two views say the same to questions that both can be asked.** -/
theorem share (h : Parts k P xs) {m n : α} (hm : m ∈ xs) (hn : n ∈ xs) {qs : List (α × α)} (mq : ∀ q ∈ qs, Sees m q)
    (nq : ∀ q ∈ qs, Sees n q) : ((P m).map (answers qs)).Perm ((P n).map (answers qs)) := by
  by_cases e : m = n
  · rw [e]
  have := (h.agree m hm n hn e).map (answers qs)
  rw [List.map_map, List.map_map] at this
  rwa [show answers qs ∘ without n = answers qs from funext (answers_without nq),
    show answers qs ∘ without m = answers qs from funext (answers_without mq)] at this

theorem free_spec {qs : List (α × α)} (h : ∃ m ∈ xs, ∀ q ∈ qs, Sees m q) :
    ∃ m, free xs qs = some m ∧ m ∈ xs ∧ ∀ q ∈ qs, Sees m q := by
  obtain ⟨m, hm, hq⟩ := h
  match e : free xs qs with
  | none => exact absurd (decide_eq_true hq) (List.find?_eq_none.mp e m hm)
  | some n =>
    have s := List.find?_some e
    exact ⟨n, rfl, List.mem_of_find?_eq_some e, of_decide_eq_true s⟩

/-- **A row is found again from its answers to the anchors.** The rows may be words or given rows. -/
theorem row_of {ρ : Type} {f : ρ → Row α} {A : List ρ} (hA : Anchors P xs ks) {q : α × α}
    (room : ∃ n ∈ xs, ∀ k ∈ q :: ks, Sees n k)
    (like : ∀ n ∈ xs, (∀ k ∈ q :: ks, Sees n k) → ((P n).map (answers (q :: ks))).Perm (A.map fun r => (q :: ks).map (f r)))
    {r : ρ} (hr : r ∈ A) : row P xs ks (ks.map (f r)) q = f r q := by
  obtain ⟨n, e, hn, sn⟩ := free_spec room
  obtain ⟨w, hw, ew⟩ := List.mem_map.mp ((like n hn sn).mem_iff.mpr (List.mem_map_of_mem hr))
  have e₁ : says q w = f r q := (List.cons.inj ew).1
  have e₂ : answers ks w = ks.map (f r) := (List.cons.inj ew).2
  unfold row
  rw [e]
  show (match (P n).find? fun w => decide (answers ks w = ks.map (f r)) with | none => false | some w => says q w) = f r q
  match e' : (P n).find? fun w => decide (answers ks w = ks.map (f r)) with
  | none => exact absurd (decide_eq_true e₂) (List.find?_eq_none.mp e' w hw)
  | some v =>
    have s := List.find?_some e'
    have hv := of_decide_eq_true s
    have : says q v = says q w := Decidable.byContradiction fun ne =>
      hA n hn q ⟨sn, v, List.mem_of_find?_eq_some e', w, hw, hv.trans e₂.symm, ne⟩
    exact this.trans e₁

/-- There is a field that the anchors and one more question aren't about. -/
def Room (xs : List α) (ks : List (α × α)) : Prop := ∀ q, ∃ n ∈ xs, ∀ k ∈ q :: ks, Sees n k

/-- **Where the anchors can be asked, the candidate is right.** -/
theorem seen (h : Parts k P xs) (hA : Anchors P xs ks) (room : Room xs ks) {m : α} (hm : m ∈ xs) (mk : ∀ k ∈ ks, Sees m k)
    {qs : List (α × α)} (mq : ∀ q ∈ qs, Sees m q) :
    Like (fun w q => says q w) (fun r q => r q) qs (P m) (candidate P xs ks) := by
  obtain ⟨m₀, e, h₀, s₀⟩ := free_spec ⟨m, hm, mk⟩
  unfold Like candidate
  rw [e, List.map_map]
  have p := (share h hm h₀ mk s₀).map fun key => qs.map (row P xs ks key)
  rw [List.map_map, List.map_map] at p
  refine .trans (.of_eq (List.map_congr_left fun w hw => List.map_congr_left fun q hq => ?_)) p
  refine (row_of (f := fun w q => says q w) hA (room q) (fun n hn sn => ?_) hw).symm
  exact share h hn hm sn fun k hk => (List.mem_cons.mp hk).elim (· ▸ mq q hq) (mk k)

/-- **Rows that show the family are the candidate**, up to their order. -/
theorem unique (hA : Anchors P xs ks) (room : Room xs ks) {rows : List (Row α)} (hr : Shows P xs rows)
    (any : ∃ m ∈ xs, ∀ q ∈ ks, Sees m q) :
    rows.Perm (candidate P xs ks) := by
  obtain ⟨m₀, e, h₀, s₀⟩ := free_spec any
  unfold candidate
  rw [e]
  have p := (hr m₀ h₀ ks s₀).map (row P xs ks)
  rw [List.map_map, List.map_map] at p
  refine .trans (.of_eq ?_) p.symm
  refine (List.map_id rows).symm.trans (List.map_congr_left fun r hr' => funext fun q => ?_)
  exact (row_of (f := fun r => r) hA (room q) (fun n hn sn => hr n hn _ sn) hr').symm

theorem candidate_length (h : Parts k P xs) (any : ∃ m ∈ xs, ∀ q ∈ ks, Sees m q) : (candidate P xs ks).length = k := by
  obtain ⟨m₀, e, h₀, _⟩ := free_spec any
  unfold candidate
  rw [e, List.length_map, h.size m₀ h₀]

/-! ## Counting in the cells of two questions -/

/-- How many rows say `i` to `a`, `j` to `b`, and yes to all of `S`. -/
def cell {β Q : Type} (f : β → Q → Bool) (l : List β) (a b : Q) (i j : Bool) (S : List Q) : Nat :=
  l.countP fun r => f r a == i && f r b == j && S.all (f r)

section
variable {β γ Q : Type} {f : β → Q → Bool} {g : γ → Q → Bool} {l : List β} {l' : List γ} {a b q r : Q}

theorem countP_split (p c : β → Bool) (l : List β) :
    l.countP p = l.countP (fun x => c x && p x) + l.countP (fun x => !c x && p x) := by
  rw [← (List.filter_append_perm c l).countP_eq p, List.countP_append, List.countP_filter, List.countP_filter]
  exact congr (congrArg _ (List.countP_congr fun _ _ => by rw [Bool.and_comm])) (List.countP_congr fun _ _ => by rw [Bool.and_comm])

/-- A question splits into the two halves of another. -/
theorem half (a b : Q) (i : Bool) (S : List Q) :
    (l.countP fun r => f r a == i && S.all (f r)) = cell f l a b i false S + cell f l a b i true S := by
  rw [countP_split _ (fun r => f r b == false)]
  refine congr (congrArg _ (List.countP_congr fun r _ => ?_)) (List.countP_congr fun r _ => ?_) <;>
    cases f r a <;> cases f r b <;> cases i <;> cases S.all (f r) <;> decide

theorem half' (a b : Q) (j : Bool) (S : List Q) :
    (l.countP fun r => f r b == j && S.all (f r)) = cell f l a b false j S + cell f l a b true j S := by
  rw [countP_split _ (fun r => f r a == false)]
  refine congr (congrArg _ (List.countP_congr fun r _ => ?_)) (List.countP_congr fun r _ => ?_) <;>
    cases f r a <;> cases f r b <;> cases j <;> cases S.all (f r) <;> decide

/-- All rows are in the four cells. -/
theorem cells (a b : Q) (S : List Q) : yes f l S = cell f l a b false false S + cell f l a b false true S +
    (cell f l a b true false S + cell f l a b true true S) := by
  rw [← half a b, ← half a b]
  unfold yes
  rw [countP_split _ (fun r => f r a == false)]
  exact congrArg _ (List.countP_congr fun r _ => by cases f r a <;> cases S.all (f r) <;> decide)

/-- **In a cell of at most one row the two answers together are the product.** -/
theorem cell_one {i j : Bool} (h : cell f l a b i j [] ≤ 1) :
    cell f l a b i j [q, r] = cell f l a b i j [q] * cell f l a b i j [r] := by
  unfold cell at *
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.countP_cons, List.all_cons, List.all_nil, Bool.and_true] at h ih ⊢
    cases c : f t a == i && f t b == j with
    | false =>
      rw [c] at h
      simpa only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero] using ih (by simpa using h)
    | true =>
      rw [c] at h
      have z : (l.countP fun r => f r a == i && f r b == j) = 0 := by simp only [ite_true] at h; omega
      have z' (p : β → Bool) : (l.countP fun r => (f r a == i && f r b == j) && p r) = 0 :=
        Nat.le_zero.mp (z ▸ List.countP_mono_left fun r _ h => (Bool.and_eq_true_iff.mp h).1)
      rw [z' fun t => f t q && f t r, z' fun t => f t q, z' fun t => f t r]
      cases f t q <;> cases f t r <;> decide

/-- What two lists say alike, they say equally often. -/
theorem Like.count {S : List Q} (h : Like f g S l l') (p : List Bool → Bool) :
    (l.countP fun r => p (S.map (f r))) = l'.countP fun r => p (S.map (g r)) := by
  have := h.countP_eq p
  rwa [List.countP_map, List.countP_map] at this

/-- **The counting step.** Four rows in three or four cells. The two lists have equally many rows in each cell, equally many that
say yes to `q` and to `r` there, and equally many that say yes to both in all. Then equally many say yes to both in each cell. -/
theorem cells_same (size : l.length = 4) (h₀ : ∀ i j, cell f l a b i j [] = cell g l' a b i j [])
    (hq : ∀ i j, cell f l a b i j [q] = cell g l' a b i j [q]) (hr : ∀ i j, cell f l a b i j [r] = cell g l' a b i j [r])
    (hs : yes f l [q, r] = yes g l' [q, r])
    (three : ∀ i j i' j', (i, j) ≠ (i', j') → 0 < cell f l a b i j [] + cell f l a b i' j' []) (i j : Bool) :
    cell f l a b i j [q, r] = cell g l' a b i j [q, r] := by
  have one (i j) : cell f l a b i j [q, r] = cell g l' a b i j [q, r] ∨ 2 ≤ cell f l a b i j [] :=
    (Nat.lt_or_ge (cell f l a b i j []) 2).imp_left fun c => by
      have c := Nat.le_of_lt_succ c
      rw [cell_one c, cell_one (h₀ i j ▸ c), hq, hr]
  have all := cells (f := f) (l := l) a b []
  have len : yes f l [] = 4 := size ▸ List.countP_eq_length.mpr fun _ _ => rfl
  rw [cells a b, cells (f := g) a b] at hs
  have t₁ := three false false false true (by decide)
  have t₂ := three false false true false (by decide)
  have t₃ := three false false true true (by decide)
  have t₄ := three false true true false (by decide)
  have t₅ := three false true true true (by decide)
  have t₆ := three true false true true (by decide)
  have o₁ := one false false
  have o₂ := one false true
  have o₃ := one true false
  have o₄ := one true true
  cases i <;> cases j <;> omega

end

/-- Neither of two cells. -/
abbrev Off (i j i' j' x y : Bool) : Prop := (x, y) ≠ (i, j) ∧ (x, y) ≠ (i', j')

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Two cells that are left out leave two in which a question is constant, or both are equal, or opposite. -/
theorem two_cells : ∀ i j i' j' : Bool, (i, j) ≠ (i', j') →
    (∀ x y x' y', Off i j i' j' x y → Off i j i' j' x' y' → x = x') ∨ (∀ x y x' y', Off i j i' j' x y → Off i j i' j' x' y' → y = y') ∨
      (∀ x y, Off i j i' j' x y → x = y) ∨ ∀ x y, Off i j i' j' x y → x ≠ y := by decide

/-- **Different questions fill three of the four cells.** So no two cells are empty. -/
theorem Different.three {ws : List (List α)} {a b : α × α} (h : Different ws a b) (i j i' j' : Bool) (ne : (i, j) ≠ (i', j')) :
    0 < cell (fun w q => says q w) ws a b i j [] + cell (fun w q => says q w) ws a b i' j' [] := by
  refine Nat.pos_of_ne_zero fun z => ?_
  obtain ⟨z, z'⟩ := Nat.add_eq_zero_iff.mp z
  have pos {w : List α} (hw : w ∈ ws) : 0 < cell (fun w q => says q w) ws a b (says a w) (says b w) [] :=
    List.countP_pos_iff.mpr ⟨w, hw, by simp only [beq_self_eq_true, List.all_nil, Bool.and_self]⟩
  have on {w : List α} (hw : w ∈ ws) : (says a w, says b w) ≠ (i, j) ∧ (says a w, says b w) ≠ (i', j') := by
    constructor <;> intro e <;> obtain ⟨e₁, e₂⟩ := Prod.mk.inj e <;> have := pos hw <;> rw [e₁, e₂] at this <;> omega
  obtain ⟨⟨u₁, h₁, v₁, k₁, n₁⟩, ⟨u₂, h₂, v₂, k₂, n₂⟩, ⟨w₃, h₃, n₃⟩, w₄, h₄, n₄⟩ := h
  rcases two_cells i j i' j' ne with c | c | c | c
  · exact n₁ (c _ _ _ _ (on h₁) (on k₁))
  · exact n₂ (c _ _ _ _ (on h₂) (on k₂))
  · exact n₃ (c _ _ (on h₃))
  · exact c _ _ (on h₄) n₄

/-! ## The test is enough -/

/-- **Pairs of questions are enough.** Two presences cut the four words differently, and the anchors have both. If the candidate
says yes to any two questions as often as the words do, it shows the whole family. -/
theorem shows_of_pairs (h : Parts 4 P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) {x y : α} (hx : (x, x) ∈ ks) (hy : (y, y) ∈ ks)
    (hd : ∃ m ∈ xs, Sees m (x, x) ∧ Sees m (y, y) ∧ Different (P m) (x, x) (y, y)) (hA : Anchors P xs ks) (room : Room xs ks)
    (T : Pairs P xs (candidate P xs ks)) : Shows P xs (candidate P xs ks) := by
  have ne : x ≠ y := fun e => by
    obtain ⟨_, _, _, _, ⟨_, _, ⟨_, _, n⟩, _⟩⟩ := hd; exact n (e ▸ rfl)
  have any : ∃ m ∈ xs, ∀ q ∈ ks, Sees m q := (room (x, x)).imp fun _ h => ⟨h.1, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩
  have len := candidate_length h any
  -- two questions together with both presences: some view sees them
  have cell_eq {q r : α × α} {n : α} (hn' : n ∈ xs) (nx : Sees n (x, x)) (ny : Sees n (y, y)) (nq : Sees n q) (nr : Sees n r)
      (i j : Bool) :
      cell (fun w q => says q w) (P n) (x, x) (y, y) i j [q, r] = cell (fun r q => r q) (candidate P xs ks) (x, x)
          (y, y) i j [q, r] := by
    have one {q : α × α} (nq : Sees n q) : Like (fun w q => says q w) (fun r q => r q) [(x, x), (y, y), q] (P n)
        (candidate P xs ks) := by
      obtain ⟨n', h', s⟩ := room q
      have see {m : α} (mx : Sees m (x, x)) (my : Sees m (y, y)) (mq : Sees m q) :
          ∀ p ∈ [(x, x), (y, y), q], Sees m p := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact mx
        rcases List.mem_cons.mp hp with rfl | hp
        · exact my
        · exact List.mem_singleton.mp hp ▸ mq
      have sk : ∀ k ∈ ks, Sees n' k := fun k hk => s k (List.mem_cons_of_mem _ hk)
      have s' := see (sk _ hx) (sk _ hy) (s q List.mem_cons_self)
      exact (share h hn' h' (see nx ny nq) s').trans (seen h hA room h' sk s')
    have sq := one nq
    have sr := one nr
    refine cells_same (f := fun w q => says q w) (g := fun (r : Row α) q => r q) (a := (x, x)) (b := (y, y)) (h.size n hn')
        (fun i j => sq.count fun v => v.getD 0 false == i && v.getD 1 false == j && true)
      (fun i j => sq.count fun v => v.getD 0 false == i && v.getD 1 false == j && (v.getD 2 false && true))
      (fun i j => sr.count fun v => v.getD 0 false == i && v.getD 1 false == j && (v.getD 2 false && true)) ?_ ?_ i j
    · have := T n hn' q r nq nr
      unfold yes
      simpa only [List.all_cons, List.all_nil, Bool.and_true] using this
    · obtain ⟨m, hm, mx, my, D⟩ := hd
      have p : Like (fun w q => says q w) (fun w q => says q w) [(x, x), (y, y)] (P m) (P n) := share h hm hn'
        (List.forall_mem_cons.mpr ⟨mx, List.forall_mem_singleton.mpr my⟩)
            (List.forall_mem_cons.mpr ⟨nx, List.forall_mem_singleton.mpr ny⟩)
      have e (i j) : cell (fun w q => says q w) (P m) (x, x) (y, y) i j [] = cell (fun w q => says q w) (P n) (x, x) (y, y) i j [] :=
        p.count fun v => v.getD 0 false == i && v.getD 1 false == j && true
      exact fun i j i' j' ne => e i j ▸ e i' j' ▸ D.three i j i' j' ne
  -- so one presence together with two questions, wherever these three can be asked
  have three {z : α} (hz : z = x ∨ z = y) {q r : α × α} {m : α} (hm : m ∈ xs) (mz : m ≠ z) (mq : Sees m q) (mr : Sees m r) (i : Bool) :
      ((P m).countP fun w => says (z, z) w == i && [q, r].all fun q => says q w) =
        (candidate P xs ks).countP fun t => t (z, z) == i && [q, r].all t := by
    obtain ⟨n, hn', no⟩ := Extra.another (few := [x, y, q.1, q.2, r.1, r.2]) hn (Nat.lt_of_lt_of_le (by decide : 6 < 7) h₇)
    have ne' {p : α} (hp : p ∈ [x, y, q.1, q.2, r.1, r.2]) : n ≠ p := fun e => no (e ▸ hp)
    have nx : Sees n (x, x) := ⟨ne' (.head _), ne' (.head _)⟩
    have ny : Sees n (y, y) := ⟨ne' (.tail _ (.head _)), ne' (.tail _ (.head _))⟩
    have nq : Sees n q := ⟨ne' (.tail _ (.tail _ (.head _))), ne' (.tail _ (.tail _ (.tail _ (.head _))))⟩
    have nr : Sees n r := ⟨ne' (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), ne'
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    have nz : Sees n (z, z) := hz.elim (· ▸ nx) (· ▸ ny)
    have p : Like (fun w q => says q w) (fun w q => says q w) [(z, z), q, r] (P m) (P n) := share h hm hn'
      (List.forall_mem_cons.mpr ⟨⟨mz, mz⟩, List.forall_mem_cons.mpr ⟨mq, List.forall_mem_singleton.mpr mr⟩⟩)
      (List.forall_mem_cons.mpr ⟨nz, List.forall_mem_cons.mpr ⟨nq, List.forall_mem_singleton.mpr nr⟩⟩)
    refine (p.count fun v => v.getD 0 false == i && (v.getD 1 false && (v.getD 2 false && true))).trans ?_
    rcases hz with rfl | rfl
    · exact (half (f := fun w q => says q w) (z, z) (y, y) i [q, r]).trans ((congr (congrArg _ (cell_eq hn' nx ny nq nr i false))
        (cell_eq hn' nx ny nq nr i true)).trans (half (f := fun (r : Row α) q => r q) (z, z) (y, y) i [q, r]).symm)
    · exact (half' (f := fun w q => says q w) (x, x) (z, z) i [q, r]).trans ((congr (congrArg _ (cell_eq hn' nx ny nq nr false i))
        (cell_eq hn' nx ny nq nr true i)).trans (half' (f := fun (r : Row α) q => r q) (x, x) (z, z) i [q, r]).symm)
  intro m hm qs mq
  -- one of the presences can be asked here, and it cuts four words into at most three and three
  obtain ⟨z, hz, mz⟩ : ∃ z, (z = x ∨ z = y) ∧ m ≠ z := by
    by_cases c : m = x
    · exact ⟨y, .inr rfl, fun e => ne (c.symm.trans e)⟩
    · exact ⟨x, .inl rfl, c⟩
  have sz : Sees m (z, z) := ⟨mz, mz⟩
  have yes_eq : ((P m).countP fun w => says (z, z) w) = (candidate P xs ks).countP fun t => t (z, z) := by
    have := three hz hm mz sz sz true
    refine .trans (List.countP_congr fun w _ => ?_) (this.trans (List.countP_congr fun t _ => ?_))
    · cases e : says (z, z) w <;> simp only [List.all_cons, List.all_nil, e] <;> decide
    · cases e : t (z, z) <;> simp only [List.all_cons, List.all_nil, e] <;> decide
  have both : 0 < ((P m).countP fun w => says (z, z) w) ∧ 0 < (P m).countP fun w => !says (z, z) w := by
    obtain ⟨d, hd', dx, dy, D⟩ := hd
    obtain ⟨u, hu, v, hv, n⟩ : ∃ u ∈ P d, ∃ v ∈ P d, says (z, z) u ≠ says (z, z) v := hz.elim (· ▸ D.left) (· ▸ D.right)
    have p : Like (fun w q => says q w) (fun w q => says q w) [(z, z)] (P m) (P d) :=
      share h hm hd' (List.forall_mem_singleton.mpr sz) (List.forall_mem_singleton.mpr (hz.elim (· ▸ dx) (· ▸ dy)))
    have p₁ := p.count fun v => v.getD 0 false
    have p₀ := p.count fun v => !v.getD 0 false
    refine ⟨p₁ ▸ ?_, p₀ ▸ ?_⟩ <;> refine List.countP_pos_iff.mpr ?_ <;> cases eu : says (z, z) u <;> cases ev : says (z, z) v
    all_goals first
      | exact absurd (eu.trans ev.symm) n
      | exact ⟨u, hu, eu⟩
      | exact ⟨v, hv, ev⟩
      | exact ⟨u, hu, congrArg (!·) eu⟩
      | exact ⟨v, hv, congrArg (!·) ev⟩
  have sum {ρ : Type} (p : ρ → Bool) (l : List ρ) : l.countP p + l.countP (fun x => !p x) = l.length := by
    rw [← (List.filter_append_perm p l).length_eq, List.length_append, List.countP_eq_length_filter, List.countP_eq_length_filter]
  have halves (i : Bool) : (((P m).filter fun w => says (z, z) w == i).map fun w => qs.map fun q => says q w).Perm
      (((candidate P xs ks).filter fun t => t (z, z) == i).map fun t => qs.map t) := by
    have s₁ := sum (fun w => says (z, z) w) (P m)
    have s₂ := sum (fun t : Row α => t (z, z)) (candidate P xs ks)
    rw [h.size m hm] at s₁
    rw [len] at s₂
    have l₁ : ((P m).filter fun w => says (z, z) w == i).length = ((candidate P xs ks).filter fun t => t (z, z) == i).length ∧
        ((P m).filter fun w => says (z, z) w == i).length < 2 ^ 2 := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      cases i with
      | true => simp only [beq_true]; exact ⟨yes_eq, by omega⟩
      | false => simp only [beq_false]; exact ⟨by omega, by omega⟩
    refine few_rows (fun w q => says q w) (fun (t : Row α) q => t q) qs 2 _ _ l₁.1 l₁.2 fun S hS hq => ?_
    have go {q r : α × α} (hq : q ∈ qs) (hr : r ∈ qs) : yes (fun w q => says q w) ((P m).filter fun w => says (z, z) w == i) [q, r] =
        yes (fun (t : Row α) q => t q) ((candidate P xs ks).filter fun t => t (z, z) == i) [q, r] := by
      unfold yes
      rw [List.countP_filter, List.countP_filter]
      refine .trans (List.countP_congr fun _ _ => by rw [Bool.and_comm]) ((three hz hm mz (mq q hq) (mq r hr) i).trans
        (List.countP_congr fun _ _ => by rw [Bool.and_comm]))
    match S, hS, hq with
    | [], _, _ =>
      have len {ρ : Type} (k : ρ → α × α → Bool) (l : List ρ) : yes k l [] = l.length := List.countP_eq_length.mpr fun _ _ => rfl
      rw [len, len]; exact l₁.1
    | [q], _, hq =>
      have one {ρ : Type} (k : ρ → α × α → Bool) (l : List ρ) : yes k l [q] = yes k l [q, q] :=
        List.countP_congr fun x _ => by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self]
      rw [one, one]; exact go (hq q List.mem_cons_self) (hq q List.mem_cons_self)
    | [q, r], _, hq => exact go (hq q List.mem_cons_self) (hq r (List.mem_cons_of_mem _ List.mem_cons_self))
    | _ :: _ :: _ :: _, hS, _ => exact absurd hS (by simp only [List.length_cons]; omega)
  have join {ρ : Type} (p : ρ → Bool) (f : ρ → List Bool) (l : List ρ) :
      (l.map f).Perm (((l.filter fun x => p x == true).map f) ++ (l.filter fun x => p x == false).map f) := by
    rw [← List.map_append]
    simp only [beq_true, beq_false]
    exact (List.filter_append_perm p l).symm.map f
  exact (join _ _ _).trans (((halves true).append (halves false)).trans (join (fun t : Row α => t (z, z)) _ _).symm)

theorem Shows.pairs {rows : List (Row α)} (h : Shows P xs rows) : Pairs P xs rows := fun m hm q r mq mr => by
  have := (h m hm [q, r] (List.forall_mem_cons.mpr ⟨mq, List.forall_mem_singleton.mpr mr⟩)).yes
  unfold yes at this
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using this

/-- **If a pair fails the test, it needs every field together with the anchors.** -/
theorem covers (h : Parts k P xs) (hA : Anchors P xs ks) (room : Room xs ks) {m : α} (hm : m ∈ xs) {q r : α × α} (mq : Sees m q)
    (mr : Sees m r) (bad : (P m).countP (fun w => says q w && says r w) ≠ (candidate P xs ks).countP fun t => t q && t r) :
    ∀ n ∈ xs, ∃ p ∈ q :: r :: ks, ¬ Sees n p := fun n hn => Decidable.byContradiction fun no => bad <| by
  have s : ∀ p ∈ q :: r :: ks, Sees n p := fun p hp => Decidable.byContradiction fun c => no ⟨p, hp, c⟩
  have sq := s q List.mem_cons_self
  have sr := s r (List.mem_cons_of_mem _ List.mem_cons_self)
  have two {m : α} (mq : Sees m q) (mr : Sees m r) : ∀ p ∈ [q, r], Sees m p :=
    List.forall_mem_cons.mpr ⟨mq, List.forall_mem_singleton.mpr mr⟩
  have p : Like (fun w q => says q w) (fun (t : Row α) q => t q) [q, r] (P m) (candidate P xs ks) :=
    (share h hm hn (two mq mr) (two sq sr)).trans
      (seen h hA room hn (fun p hp => s p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) (two sq sr))
  have := p.yes
  unfold yes at this
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using this

/-- **Given words show what is left of them.** -/
theorem shows_words {rs : List (List α)} (h : ∀ m ∈ xs, (P m).Perm (rs.map (without m))) : Shows P xs (rs.map fun w q => says q w) :=
  fun m hm qs mq => by
    unfold Like
    refine ((h m hm).map _).trans (.of_eq ?_)
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => answers_without mq w

/-! ## There are anchors -/

/-- Whether two questions differ can be seen in any view that sees both. -/
theorem Different.move (h : Parts k P xs) {m n : α} (hm : m ∈ xs) (hn : n ∈ xs) {a b : α × α} (ma : Sees m a) (mb : Sees m b)
    (na : Sees n a) (nb : Sees n b) (D : Different (P m) a b) : Different (P n) a b := by
  have p := share h hm hn (List.forall_mem_cons.mpr ⟨ma, List.forall_mem_singleton.mpr mb⟩)
    (List.forall_mem_cons.mpr ⟨na, List.forall_mem_singleton.mpr nb⟩)
  have go {w : List α} (hw : w ∈ P m) : ∃ v ∈ P n, says a v = says a w ∧ says b v = says b w := by
    obtain ⟨v, hv, e⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map_of_mem hw))
    exact ⟨v, hv, (List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1⟩
  obtain ⟨⟨u₁, h₁, v₁, k₁, n₁⟩, ⟨u₂, h₂, v₂, k₂, n₂⟩, ⟨w₃, h₃, n₃⟩, w₄, h₄, n₄⟩ := D
  obtain ⟨a₁, i₁, e₁, _⟩ := go h₁
  obtain ⟨b₁, j₁, d₁, _⟩ := go k₁
  obtain ⟨a₂, i₂, _, e₂⟩ := go h₂
  obtain ⟨b₂, j₂, _, d₂⟩ := go k₂
  obtain ⟨a₃, i₃, e₃, d₃⟩ := go h₃
  obtain ⟨a₄, i₄, e₄, d₄⟩ := go h₄
  exact ⟨⟨a₁, i₁, b₁, j₁, e₁ ▸ d₁ ▸ n₁⟩, ⟨a₂, i₂, b₂, j₂, e₂ ▸ d₂ ▸ n₂⟩, ⟨a₃, i₃, e₃ ▸ d₃ ▸ n₃⟩, a₄, i₄, e₄ ▸ d₄ ▸ n₄⟩

/-- **Four words in three cells or more, and a question that splits one of them**: no two words say the same to all three. -/
theorem apart {ws : List (List α)} {o a b : α × α} (size : ws.length = 4) (D : Different ws a b) {u v : List α} (hu : u ∈ ws)
    (hv : v ∈ ws) (same : answers [a, b] u = answers [a, b] v) (ne : says o u ≠ says o v) : (ws.map (answers [o, a, b])).Nodup := by
  have sa : says a u = says a v := (List.cons.inj same).1
  have sb : says b u = says b v := (List.cons.inj (List.cons.inj same).2).1
  let n (i j x : Bool) : Nat := ws.countP fun w => says o w == x && (says a w == i && says b w == j)
  have split (i j) : cell (fun w q => says q w) ws a b i j [] = n i j true + n i j false := by
    unfold cell
    rw [countP_split _ (fun w => says o w)]
    exact congr (congrArg _ (List.countP_congr fun w _ => by simp only [List.all_nil, Bool.and_true, beq_true]))
      (List.countP_congr fun w _ => by simp only [List.all_nil, Bool.and_true, beq_false])
  have pos {w : List α} (hw : w ∈ ws) : 0 < n (says a w) (says b w) (says o w) :=
    List.countP_pos_iff.mpr ⟨w, hw, by simp only [beq_self_eq_true, Bool.and_self]⟩
  have two : 0 < n (says a u) (says b u) true ∧ 0 < n (says a u) (says b u) false := by
    have pu := pos hu
    have pv := pos hv
    rw [← sa, ← sb] at pv
    revert ne pu pv
    cases says o u <;> cases says o v <;> intro ne pu pv
    · exact absurd rfl ne
    · exact ⟨pv, pu⟩
    · exact ⟨pu, pv⟩
    · exact absurd rfl ne
  have all := cells (f := fun w q => says q w) (l := ws) a b []
  have len : yes (fun w q => says q w) ws [] = 4 := size ▸ List.countP_eq_length.mpr fun _ _ => rfl
  have t₁ := D.three false false false true (by decide)
  have t₂ := D.three false false true false (by decide)
  have t₃ := D.three false false true true (by decide)
  have t₄ := D.three false true true false (by decide)
  have t₅ := D.three false true true true (by decide)
  have t₆ := D.three true false true true (by decide)
  simp only [split] at all t₁ t₂ t₃ t₄ t₅ t₆
  have few (i j x) : n i j x ≤ 1 := by
    revert two
    cases says a u <;> cases says b u <;> intro two <;> cases i <;> cases j <;> cases x <;> omega
  refine List.nodup_iff_count.mpr fun key => ?_
  by_cases c : key ∈ ws.map (answers [o, a, b])
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp c
    refine Nat.le_trans (Nat.le_of_eq ?_) (few (says a w) (says b w) (says o w))
    unfold List.count
    rw [List.countP_map]
    refine List.countP_congr fun v _ => ?_
    show (answers [o, a, b] v == answers [o, a, b] w) = true ↔ _
    rw [beq_iff_eq, Bool.and_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    exact ⟨fun e => ⟨(List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1,
        (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1⟩,
      fun ⟨e₁, e₂, e₃⟩ => by
        show [says o v, says a v, says b v] = [says o w, says a w, says b w]
        rw [e₁, e₂, e₃]⟩
  · rw [List.count_eq_zero.mpr c]; exact Nat.zero_le _

omit [DecidableEq α] in
theorem mem_asks {q : α × α} : q ∈ asks xs ↔ q.1 ∈ xs ∧ q.2 ∈ xs := by
  refine List.mem_flatMap.trans ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨h₁, h₂⟩ => ⟨q.1, h₁, List.mem_map.mpr ⟨q.2, h₂, rfl⟩⟩⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  exact ⟨hx, hy⟩

/-- Only a question about fields that there are splits two words. -/
theorem Splits.asked (h : Parts k P xs) {m : α} (hm : m ∈ xs) {o : α × α} (s : Splits P ks m o) : o ∈ asks xs := by
  obtain ⟨_, u, hu, v, hv, _, ne⟩ := s
  have yes {w : List α} (hw : w ∈ P m) (y : says o w = true) : o ∈ asks xs :=
    mem_asks.mpr ⟨(h.over m hm w hw _ (Minority.says_mem y).1).1, (h.over m hm w hw _ (Minority.says_mem y).2).1⟩
  cases eu : says o u with
  | true => exact yes hu eu
  | false => cases ev : says o v with
    | true => exact yes hv ev
    | false => exact absurd (eu.trans ev.symm) ne

/-- Questions that tell all words of one view apart are anchors. -/
theorem anchors_of_nodup (h : Parts k P xs) {m : α} (hm : m ∈ xs) (mk : ∀ q ∈ ks, Sees m q) (d : ((P m).map (answers ks)).Nodup) :
    Anchors P xs ks := fun _ hn q ⟨sn, u, hu, v, hv, same, ne⟩ =>
  ne (congrArg (says q) (Bij.nodup_map_inj ((share h hm hn mk fun k hk => sn k
      (List.mem_cons_of_mem _ hk)).nodup_iff.mp d) u hu v hv same))

/-- The test, for questions about fields that there are. Words say no to every other one, and so does the candidate. -/
theorem pairs_of_asks (h : Parts k P xs) (T : ∀ m ∈ xs, ∀ q ∈ asks xs, ∀ r ∈ asks xs, Sees m q → Sees m r →
    (P m).countP (fun w => says q w && says r w) = (candidate P xs ks).countP fun t => t q && t r) :
    Pairs P xs (candidate P xs ks) := fun m hm q r mq mr => by
  have no {q : α × α} (hq : q ∉ asks xs) {m : α} (hm : m ∈ xs) {w : List α} (hw : w ∈ P m) : says q w = false :=
    Bool.eq_false_iff.mpr fun y => hq (mem_asks.mpr ⟨(h.over m hm w hw _ (Minority.says_mem y).1).1,
        (h.over m hm w hw _ (Minority.says_mem y).2).1⟩)
  have no' {q : α × α} (hq : q ∉ asks xs) (key : List Bool) : row P xs ks key q = false := by
    unfold row
    match e : free xs (q :: ks) with
    | none => rfl
    | some n =>
      show (match (P n).find? fun w => decide (answers ks w = key) with | none => false | some w => says q w) = false
      match e' : (P n).find? fun w => decide (answers ks w = key) with
      | none => rfl
      | some w => exact no hq (List.mem_of_find?_eq_some e) (List.mem_of_find?_eq_some e')
  have none_ {t : Row α} (ht : t ∈ candidate P xs ks) {q : α × α} (hq : q ∉ asks xs) : t q = false := by
    unfold candidate at ht
    match e : free xs ks with
    | none => rw [e] at ht; exact nomatch ht
    | some n =>
      rw [e] at ht
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
      exact no' hq _
  have zero {ρ : Type} {p : ρ → Bool} {l : List ρ} (h : ∀ x ∈ l, p x = false) : l.countP p = 0 :=
    Nat.eq_zero_of_not_pos fun c => by
      obtain ⟨x, hx, y⟩ := List.countP_pos_iff.mp c
      exact Bool.false_ne_true ((h x hx).symm.trans y)
  by_cases hq : q ∈ asks xs
  · by_cases hr : r ∈ asks xs
    · exact T m hm q hq r hr mq mr
    · rw [zero fun w hw => by rw [no hr hm hw, Bool.and_false], zero fun t ht => by rw [none_ ht hr, Bool.and_false]]
  · rw [zero fun w hw => by rw [no hq hm hw, Bool.false_and], zero fun t ht => by rw [none_ ht hq, Bool.false_and]]

/-- **Two different questions, and at most one that splits the cell of two, are anchors for four words.** -/
theorem anchor_spec (h : Parts 4 P xs) {a b : α × α} (hd : ∃ m ∈ xs, Sees m a ∧ Sees m b ∧ Different (P m) a b) :
    Anchors P xs (anchor P xs [a, b]) := by
  unfold anchor
  match e : (asks xs).find? fun o => decide (∃ m ∈ xs, Splits P [a, b] m o) with
  | none => exact fun m hm o s => absurd (decide_eq_true ⟨m, hm, s⟩) (List.find?_eq_none.mp e o (s.asked h hm))
  | some o =>
    have s := List.find?_some e
    obtain ⟨m, hm, so, u, hu, v, hv, same, ne⟩ := of_decide_eq_true s
    obtain ⟨d, hd, da, db, D⟩ := hd
    have D := D.move h hd hm da db (so a (List.mem_cons_of_mem _ List.mem_cons_self))
      (so b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    exact anchors_of_nodup h hm so (apart (h.size m hm) D hu hv same ne)

theorem anchor_eq (ks : List (α × α)) : anchor P xs ks = ks ∨ ∃ o, anchor P xs ks = o :: ks := by
  unfold anchor
  match (asks xs).find? fun o => decide (∃ m ∈ xs, Splits P ks m o) with
  | none => exact .inl rfl
  | some o => exact .inr ⟨o, rfl⟩

/-- Some field isn't used by a few questions. -/
theorem spare_field (hn : xs.Nodup) {qs : List (α × α)} {fs : List α} (hf : ∀ q ∈ qs, q.1 ∈ fs ∧ q.2 ∈ fs)
    (hl : fs.length < xs.length) :
    ∃ n ∈ xs, ∀ q ∈ qs, Sees n q := by
  obtain ⟨n, hn', no⟩ := Extra.another hn hl
  exact ⟨n, hn', fun q hq => ⟨fun e => no (e ▸ (hf q hq).1), fun e => no (e ▸ (hf q hq).2)⟩⟩

/-! ## Two different presences -/

/-- **Two presences that differ**: some fields `x` and `y` cut the words of a view differently. -/
def Two (P : α → List (List α)) (xs : List α) (x y : α) : Prop :=
  ∃ m ∈ xs, Sees m (x, x) ∧ Sees m (y, y) ∧ Different (P m) (x, x) (y, y)

instance (P : α → List (List α)) (xs : List α) (x y : α) : Decidable (Two P xs x y) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- **The four rows**, from two presences. -/
def glue₄ (P : α → List (List α)) (xs : List α) (x y : α) : List (Row α) := candidate P xs (anchor P xs [(x, x), (y, y)])

theorem anchor_room (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (x y : α) : Room xs (anchor P xs [(x, x), (y, y)]) := fun q => by
  rcases anchor_eq (P := P) (xs := xs) [(x, x), (y, y)] with e | ⟨o, e⟩ <;> rw [e]
  · exact spare_field hn (fs := [q.1, q.2, x, y]) (by simp) (Nat.lt_of_lt_of_le (by decide : 4 < 7) h₇)
  · exact spare_field hn (fs := [q.1, q.2, o.1, o.2, x, y]) (by simp) (Nat.lt_of_lt_of_le (by decide : 6 < 7) h₇)

section
variable {x y : α} (h : Parts 4 P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (hd : Two P xs x y)
include h hn h₇ hd

/-- **When four rows show the family**: exactly if the candidate says yes to any two questions as often as the words do. -/
theorem glued_iff : (∃ rows, Shows P xs rows) ↔ Pairs P xs (glue₄ P xs x y) := by
  have hA := anchor_spec h hd
  have room := anchor_room (P := P) hn h₇ x y
  have mem {p : α × α} (hp : p ∈ [(x, x), (y, y)]) : p ∈ anchor P xs [(x, x), (y, y)] := by
    rcases anchor_eq (P := P) (xs := xs) [(x, x), (y, y)] with e | ⟨o, e⟩ <;> rw [e]
    · exact hp
    · exact List.mem_cons_of_mem _ hp
  have enough := shows_of_pairs h hn h₇ (mem List.mem_cons_self) (mem (List.mem_cons_of_mem _ List.mem_cons_self)) hd hA room
  refine ⟨fun ⟨rows, s⟩ m hm q r mq mr => ?_, fun T => ⟨_, enough T⟩⟩
  have p := unique hA room s ((room (x, x)).imp fun _ h => ⟨h.1, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩)
  exact (s.pairs m hm q r mq mr).trans (p.countP_eq _)

/-- **They are these rows and no others.** -/
theorem glued_unique {rows : List (Row α)} (s : Shows P xs rows) : rows.Perm (glue₄ P xs x y) :=
  have room := anchor_room (P := P) hn h₇ x y
  unique (anchor_spec h hd) room s ((room (x, x)).imp fun _ h => ⟨h.1, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩)

/-- **With nine fields or more there are always four rows.** A failure uses at most eight. -/
theorem glued_nine (h₉ : 9 ≤ xs.length) : ∃ rows, Shows P xs rows :=
  (glued_iff h hn h₇ hd).mpr fun m hm q r mq mr => Decidable.byContradiction fun bad => by
    obtain ⟨n, hn', s⟩ : ∃ n ∈ xs, ∀ p ∈ q :: r :: anchor P xs [(x, x), (y, y)], Sees n p := by
      rcases anchor_eq (P := P) (xs := xs) [(x, x), (y, y)] with e | ⟨o, e⟩ <;> rw [e]
      · exact spare_field hn (fs := [q.1, q.2, r.1, r.2, x, y]) (by simp) (Nat.lt_of_lt_of_le (by decide : 6 < 9) h₉)
      · exact spare_field hn (fs := [q.1, q.2, r.1, r.2, o.1, o.2, x, y]) (by simp) (Nat.lt_of_lt_of_le (by decide : 8 < 9) h₉)
    obtain ⟨p, hp, c⟩ := covers h (anchor_spec h hd) (anchor_room hn h₇ x y) hm mq mr bad n hn'
    exact c (s p hp)

/-- **If the two presences are anchors by themselves there are always four rows**, with seven fields. -/
theorem glued_two (hA : Anchors P xs [(x, x), (y, y)]) : Shows P xs (candidate P xs [(x, x), (y, y)]) := by
  have room : Room xs [(x, x), (y, y)] := fun q =>
    spare_field hn (fs := [q.1, q.2, x, y]) (by simp) (Nat.lt_of_lt_of_le (by decide : 4 < 7) h₇)
  refine shows_of_pairs h hn h₇ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hd hA room
    fun m hm q r mq mr => Decidable.byContradiction fun bad => ?_
  obtain ⟨n, hn', s⟩ : ∃ n ∈ xs, ∀ p ∈ q :: r :: [(x, x), (y, y)], Sees n p :=
    spare_field hn (fs := [q.1, q.2, r.1, r.2, x, y]) (by simp) (Nat.lt_of_lt_of_le (by decide : 6 < 7) h₇)
  obtain ⟨p, hp, c⟩ := covers h hA room hm mq mr bad n hn'
  exact c (s p hp)

end

end Cleap.Trace.Obs.FieldsEnv.Anchors
