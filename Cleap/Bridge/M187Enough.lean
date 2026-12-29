import Cleap.Bridge.M162Clash
import Cleap.Bridge.M173Refute

/-!
# Cleap.Bridge.M187Enough: with enough steps one sum of rows finds every contradiction in fractions (step M187)

doc/TASK-LEAN-AFTER-1379.md M187; doc/reports/REPORT-M187.md. `M173Refute.oneSum` asks for one sum of the rows that can't hold. Every answer is checked, but nothing was known of an answer that is missing. Here it is:

* `Turn`: a step of the search, as `Tab.settle` chooses it: of the broken equations the one whose name comes first, and in it the first column that helps. `Run`: steps one after the other.
* **`Run.short`: steps that only move the first `k` names are fewer than `2 ^ k`.** The last of these names moves at most once, because a table where it enters and one where it leaves contradict each other (`Turn.bars`, `Turn.free`):
  the corner of the second satisfies the equations of the first, and all signs there are wrong. This is the argument for Bland's rule, but it needs no circle and no counting of tables: it is an induction that gives the number.
* `settle_ends`: so with a limit of `2 ^ (unknowns + facts) - 1` the search is never stopped by it. `settle_decides`: then it ends in a contradiction if and only if no fractions satisfy the facts.
* **`oneSum_complete`, `oneSum_iff`: with that limit `oneSum` answers if and only if no fractions of 0 or more satisfy the rows.**

There is no premise about the size of numbers, since the numbers here have none, and one about the rows: each has a coefficient for each unknown. The limit is one that suffices, not one that is needed.
**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M187Enough

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound hiding find rounds Limits Work
open Cleap.Bridge.M57Bits (numbers foldl_some enters_ok)
open Cleap.Bridge.M87Exact
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M162Clash
open Cleap.Bridge.M29Range (consOf)

variable {n k : Nat} {gs : List Con} {names : List Src} {t u : Tab} {p : Eqn} {q : Nat}

/-! ## The order of the names -/

theorem before_iff {s t : Src} : Src.before s t = true ↔ (Src.key s).1 < (Src.key t).1 ∨ ((Src.key s).1 = (Src.key t).1 ∧ (Src.key s).2 < (Src.key t).2) := by
  show (decide _ || (_ == _ && decide _)) = true ↔ _
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq]; rfl

theorem key_inj {s t : Src} (h1 : (Src.key s).1 = (Src.key t).1) (h2 : (Src.key s).2 = (Src.key t).2) : s = t := by
  cases s <;> cases t <;> first | exact congrArg _ h2 | cases h1

theorem before_irrefl (s : Src) : Src.before s s = false := Bool.eq_false_iff.mpr fun h => by rcases before_iff.mp h with h | h <;> omega

theorem before_trans {a b c : Src} (h1 : Src.before a b = true) (h2 : Src.before b c = true) : Src.before a c = true := by
  rcases before_iff.mp h1 with a | ⟨a, a'⟩ <;> rcases before_iff.mp h2 with b | ⟨b, b'⟩
  · exact before_iff.mpr (.inl (Nat.lt_trans a b))
  · exact before_iff.mpr (.inl (b ▸ a))
  · exact before_iff.mpr (.inl (a ▸ b))
  · exact before_iff.mpr (.inr ⟨a.trans b, Nat.lt_trans a' b'⟩)

/-- One name is the other or comes before it. -/
def Upto (s t : Src) : Prop := s = t ∨ Src.before s t = true

theorem Upto.trans {a b c : Src} (h1 : Upto a b) (h2 : Upto b c) : Upto a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact .inr h1
    · exact .inr (before_trans h1 h2)

theorem upto_of_not {s t : Src} (h : ¬ Src.before s t = true) : Upto t s := by
  have h1 := Nat.not_lt.mp fun c => h (before_iff.mpr (.inl c))
  rcases Nat.lt_or_eq_of_le h1 with a | a
  · exact .inr (before_iff.mpr (.inl a))
  · rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp fun c => h (before_iff.mpr (.inr ⟨a.symm, c⟩))) with b | b
    · exact .inr (before_iff.mpr (.inr ⟨a, b⟩))
    · exact .inl (key_inj a b)

/-- How many of the names come before `s`. -/
def rank (names : List Src) (s : Src) : Nat := names.countP (Src.before · s)

theorem count_lt {p p' : Src → Bool} (h : ∀ x, p x = true → p' x = true) {s : Src} (h1 : p s = false) (h2 : p' s = true) : ∀ {l : List Src}, s ∈ l → l.countP p < l.countP p'
  | x :: l, hs => by
    have all : l.countP p ≤ l.countP p' := by
      clear hs
      induction l with
      | nil => exact Nat.le_refl _
      | cons y l ih =>
        rw [List.countP_cons, List.countP_cons]
        cases e : p y with
        | false => rw [ite_eq_right Bool.false_ne_true]; omega
        | true => rw [h y e]; omega
    rw [List.countP_cons, List.countP_cons]
    by_cases e : s = x
    · subst e; rw [h1, h2, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]; omega
    · have := count_lt h h1 h2 ((List.mem_cons.mp hs).resolve_left e)
      cases e : p x with
      | false => rw [ite_eq_right Bool.false_ne_true]; omega
      | true => rw [h x e]; omega

theorem rank_lt {s t : Src} (hs : s ∈ names) (h : Src.before s t = true) : rank names s < rank names t :=
  count_lt (p := (Src.before · s)) (p' := (Src.before · t)) (fun _ h' => before_trans h' h) (before_irrefl s) h hs

theorem rank_small {s : Src} (hs : s ∈ names) : rank names s < names.length := by
  have h1 := count_lt (p := (Src.before · s)) (p' := fun _ => true) (fun _ _ => rfl) (before_irrefl s) rfl hs
  exact Nat.lt_of_lt_of_le h1 List.countP_le_length

theorem rank_upto {s t : Src} (hs : s ∈ names) (h : Upto s t) : rank names s ≤ rank names t := h.elim (fun e => e ▸ Nat.le_refl _) fun h => Nat.le_of_lt (rank_lt hs h)

theorem rank_inj {s t : Src} (hs : s ∈ names) (ht : t ∈ names) (h : rank names s = rank names t) : s = t := by
  by_cases e : Src.before s t = true
  · have := rank_lt hs e; omega
  · exact (upto_of_not e).elim Eq.symm fun h' => by have := rank_lt ht h'; omega

/-! ## Steps -/

/-- What the tables of a search have: exact divisions (step M87), names apart (step M97), one equation for a name (step M162), and only these names. -/
structure Fine (names : List Src) (t : Tab) : Prop where
  good : Good t
  clean : Clean t
  same : Same t
  columns : ∀ s ∈ t.columns, s ∈ names
  owners : ∀ r ∈ t.eqns, r.owner ∈ names

/-- **A step as the search takes it.** The equation `p` is broken at the corner, and the column `q` can mend it. Both names come first among those that would do. -/
structure Turn (t : Tab) (p : Eqn) (q : Nat) (s : Src) : Prop where
  mem : p ∈ t.eqns
  low : p.const < 0
  least : ∀ r ∈ t.eqns, r.const < 0 → Upto p.owner r.owner
  at_ : t.columns[q]? = some s
  neg : p.entries.getD q 0 < 0
  first : ∀ c x, t.columns[c]? = some x → p.entries.getD c 0 < 0 → Upto s x

theorem Turn.nz {s : Src} (h : Turn t p q s) : p.entries.getD q 0 ≠ 0 := Int.ne_of_lt h.neg

theorem Fine.enters (f : Fine names t) {s : Src} (h : Turn t p q s) : s ∈ names := f.columns s (List.mem_of_getElem? h.at_)

theorem Turn.column {s : Src} (h : Turn t p q s) : t.columns.getD q p.owner = s := by rw [List.getD_eq_getElem?_getD, h.at_]; rfl

theorem Fine.pivot (f : Fine names t) {s : Src} (h : Turn t p q s) : Fine names (t.pivot p q) := by
  refine ⟨f.good.pivot h.mem h.nz, f.clean.pivot f.good h.mem h.nz, f.same.pivot f.good f.clean h.mem h.nz, fun x hx => ?_, fun r hr => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact f.columns x hx
    · exact f.owners p h.mem
  · obtain ⟨_, _, _, hr⟩ := pivot_row hr
    rcases hr with ⟨_, _, _, ho, _⟩ | ⟨w, hw, _, ho, _⟩
    · rw [ho, h.column]; exact f.enters h
    · rw [ho]; exact f.owners w hw

/-- A broken equation's name is no column: there its constant would be 0. -/
theorem Fine.apart (f : Fine names t) (hp : p ∈ t.eqns) (h : p.const < 0) : p.owner ∉ t.columns := fun hm => by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hm
  have : p.const = 0 := (f.clean.own p hp c hc 0).trans (ite_eq_right (Nat.succ_ne_zero c).symm)
  omega

/-- **`len` steps from `t`, and all names that move are among the first `k`.** -/
inductive Run (names : List Src) (k : Nat) : Nat → Tab → Prop where
  | nil (t : Tab) : Run names k 0 t
  | cons {t : Tab} {p : Eqn} {q : Nat} {s : Src} {len : Nat} (turn : Turn t p q s) (leaves : rank names p.owner < k) (enters : rank names s < k)
      (rest : Run names k len (t.pivot p q)) : Run names k (len + 1) t

/-! ## One name can't leave and enter -/

/-- **Numbers that satisfy the table, 0 or less for the first `k` names, and 0 for the columns after the name of rank `k`, aren't above 0 for this name.** A name stands for the left side of its row, so more than 0 is broken. -/
def Bars (names : List Src) (k : Nat) (t : Tab) : Prop := ∀ (v : Src → Int) (h : Int) (x : Src), 0 < h → At v h t → (∀ s ∈ names, rank names s < k → v s ≤ 0) →
  (∀ s ∈ t.columns, k < rank names s → v s = 0) → x ∈ names → rank names x = k → v x ≤ 0

theorem view_pos : ∀ (xs : List Int) (C : Nat → Vec), (∀ c, 0 ≤ xs.getD c 0 * C c 0) → 0 ≤ view C xs 0 ∧ ∀ c, xs.getD c 0 * C c 0 ≤ view C xs 0
  | [], _, _ => ⟨Int.le_refl 0, fun c => by show 0 * _ ≤ 0; omega⟩
  | x :: xs, C, h => by
    obtain ⟨h1, h2⟩ := view_pos xs (fun c => C (c + 1)) fun c => h (c + 1)
    have h0 : 0 ≤ x * C 0 0 := h 0
    refine ⟨show 0 ≤ x * C 0 0 + view _ xs 0 by omega, fun c => ?_⟩
    cases c with
    | zero => show x * C 0 0 ≤ x * C 0 0 + view _ xs 0; omega
    | succ c => have := h2 c; show xs.getD c 0 * C (c + 1) 0 ≤ x * C 0 0 + view _ xs 0; omega

/-- **Where the name enters**, it is barred: all other parts of the equation have one sign, and the constant has it too. -/
theorem Turn.bars {x : Src} (f : Fine names t) (h : Turn t p q x) (hk : rank names x = k) (hp : rank names p.owner ≤ k) : Bars names k t := by
  intro v d y hd a low high hy hr
  obtain rfl : y = x := rank_inj hy (f.enters h) (hr.trans hk.symm)
  refine Int.not_lt.mp fun pos => ?_
  have own : v p.owner ≤ 0 := low _ (f.owners p h.mem) (Nat.lt_of_le_of_ne hp fun e =>
    f.apart h.mem h.low (rank_inj (f.owners p h.mem) hy (e.trans hk.symm) ▸ List.mem_of_getElem? h.at_))
  have h1 : t.den * v p.owner + (p.const * d + view (fun c => level v d t.columns (c + 1)) p.entries 0) = 0 := a p h.mem
  have h2 : view (fun c => level v d t.columns (c + 1)) p.entries 0 ≤ 0 := by
    have := view_neg 0 p.entries (fun c => level v d t.columns (c + 1)) (fun c _ => -(level v d t.columns (c + 1) 0)) fun _ _ => rfl
    have hz := (view_pos p.entries (fun c _ => -(level v d t.columns (c + 1) 0)) fun c => ?_).1
    · omega
    · show 0 ≤ p.entries.getD c 0 * -((t.columns.map v).getD c 0)
      rw [List.getD_eq_getElem?_getD (l := t.columns.map v), List.getElem?_map]
      cases e : t.columns[c]? with
      | none => show 0 ≤ _ * -0; rw [Int.neg_zero, Int.mul_zero]; exact Int.le_refl 0
      | some s =>
        show 0 ≤ p.entries.getD c 0 * -(v s)
        have hs := List.mem_of_getElem? e
        rcases Nat.lt_trichotomy (rank names s) k with c1 | c1 | c1
        · refine Int.mul_nonneg (Int.not_lt.mp fun hn => ?_) (Int.neg_nonneg_of_nonpos (low s (f.columns s hs) c1))
          have := rank_upto (f.enters h) (h.first c s e hn); omega
        · obtain rfl : s = y := rank_inj (f.columns s hs) hy (c1.trans hk.symm)
          obtain rfl := columns_eq f.clean.nodup e h.at_
          rw [Int.mul_neg, ← Int.neg_mul]; exact Int.mul_nonneg (by have := h.neg; omega) (Int.le_of_lt pos)
        · rw [high s hs c1, Int.neg_zero, Int.mul_zero]; exact Int.le_refl 0
  have h3 := Int.mul_nonneg (Int.le_of_lt f.good.pos) (Int.neg_nonneg_of_nonpos own)
  have h4 := Int.mul_pos (Int.neg_pos_of_neg h.low) hd
  rw [Int.mul_neg] at h3
  rw [Int.neg_mul] at h4
  omega

/-- **Where the name leaves**, it isn't barred: the corner itself has numbers for all names. -/
theorem Turn.free {s : Src} (f : Fine names t) (h : Turn t p q s) (hk : rank names p.owner = k) : ¬ Bars names k t := fun b => by
  have := b (value t) t.den p.owner f.good.pos (corner_at f.clean f.same) (fun s hs hr => ?_) (fun s hs _ => value_column f.clean hs) (f.owners p h.mem) hk
  · rw [value_owner f.same h.mem] at this; have := h.low; omega
  · unfold value
    split
    · next r e =>
      refine Int.neg_nonpos_of_nonneg (Int.not_lt.mp fun hn => ?_)
      have hr' := List.mem_of_find?_eq_some e
      have ho : r.owner = s := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == s) e)
      have := rank_upto (f.owners p h.mem) (h.least r hr' hn)
      rw [ho] at this; omega
    · exact Int.le_refl 0

/-- **A step of the names up to this one changes nothing about that.** -/
theorem Turn.bars_iff {s : Src} (f : Fine names t) (h : Turn t p q s) (h1 : rank names p.owner ≤ k) (h2 : rank names s ≤ k) : Bars names k (t.pivot p q) ↔ Bars names k t := by
  have hq := (List.getElem?_eq_some_iff.mp h.at_).1
  constructor
  · refine fun b v d x hd a low high => b v d x hd (a.forth f.good h.mem h.nz) low fun y hy hr => ?_
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact high y hy hr
    · omega
  · refine fun b v d x hd a low high => b v d x hd (a.back f.good f.same h.mem h.nz) low fun y hy hr => high y ?_ hr
    obtain ⟨c, hc⟩ := List.getElem?_of_mem hy
    refine List.mem_of_getElem? (i := c) ?_
    show (t.columns.set q p.owner)[c]? = _
    rw [List.getElem?_set_ne fun e => ?_]
    · exact hc
    · subst e; rw [h.at_] at hc; cases hc; omega

/-- **After it has moved, this name moves no more.** It has left and is a column, or it has entered and isn't one. -/
theorem Run.rest {x : Src} (hx : x ∈ names) (hk : rank names x = k) : ∀ {len : Nat} {t : Tab}, Fine names t → Run names (k + 1) len t →
    (¬ Bars names k t ∧ x ∈ t.columns) ∨ (Bars names k t ∧ x ∉ t.columns) → Run names k len t
  | _, _, _, .nil t, _ => .nil t
  | _, t, f, .cons (p := p) (q := q) (s := s) h h1 h2 r, c => by
    have hp : rank names p.owner ≠ k := fun e => c.elim (fun c => f.apart h.mem h.low (rank_inj (f.owners p h.mem) hx (e.trans hk.symm) ▸ c.2)) fun c => h.free f e c.1
    have hs : rank names s ≠ k := fun e => c.elim (fun c => c.1 (h.bars f e (Nat.le_of_lt_succ h1))) fun c => c.2 (rank_inj (f.enters h) hx (e.trans hk.symm) ▸ List.mem_of_getElem? h.at_)
    refine .cons h (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) hp) (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) hs) (Run.rest hx hk (f.pivot h) r ?_)
    have hb := h.bars_iff f (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
    refine c.imp (fun c => ⟨fun b => c.1 (hb.mp b), ?_⟩) fun c => ⟨hb.mpr c.1, fun hm => ?_⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem c.2
      refine List.mem_of_getElem? (i := i) ?_
      show (t.columns.set q p.owner)[i]? = _
      rw [List.getElem?_set_ne fun e => ?_]
      · exact hi
      · subst e; rw [h.at_] at hi; cases hi; exact hs hk
    · rcases List.mem_or_eq_of_mem_set hm with hm | e
      · exact c.2 hm
      · exact hp (e ▸ hk)

/-- **Steps that move only the first `k` names are fewer than `2 ^ k`.** -/
theorem Run.short : ∀ {k len : Nat} {t : Tab}, Fine names t → Run names k len t → len < 2 ^ k
  | 0, _, _, _, .nil _ => Nat.one_pos
  | 0, _, _, _, .cons _ h _ _ => absurd h (Nat.not_lt_zero _)
  | k + 1, len, t, f, r => by
    -- The steps before this name moves, and those after it.
    have parted : ∀ {len : Nat} {t : Tab}, Fine names t → Run names (k + 1) len t → Run names k len t ∨ ∃ a b t', len = a + 1 + b ∧ Run names k a t ∧ Fine names t' ∧ Run names k b t' := by
      intro len t f r
      induction r with
      | nil t => exact .inl (.nil t)
      | @cons t p q s len h h1 h2 r ih =>
        by_cases c : rank names p.owner < k ∧ rank names s < k
        · refine (ih (f.pivot h)).imp (.cons h c.1 c.2 ·) fun ⟨a, b, t', e, ha, ft, hb⟩ => ⟨a + 1, b, t', by rw [e, Nat.add_right_comm _ b], .cons h c.1 c.2 ha, ft, hb⟩
        · refine .inr ⟨0, len, t.pivot p q, by rw [Nat.zero_add, Nat.add_comm], .nil t, f.pivot h, ?_⟩
          have hq := (List.getElem?_eq_some_iff.mp h.at_).1
          have hb := h.bars_iff f (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
          by_cases e : rank names p.owner = k
          · refine Run.rest (f.owners p h.mem) e (f.pivot h) r (.inl ⟨fun b => h.free f e (hb.mp b), ?_⟩)
            exact List.mem_of_getElem? (i := q) (List.getElem?_set_self hq)
          · have e' : rank names s = k := Nat.le_antisymm (Nat.le_of_lt_succ h2) (Nat.not_lt.mp fun l => c ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) e, l⟩)
            refine Run.rest (f.enters h) e' (f.pivot h) r (.inr ⟨hb.mpr (h.bars f e' (Nat.le_of_lt_succ h1)), fun hm => ?_⟩)
            obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
            have hi : (t.columns.set q p.owner)[i]? = some s := hi
            rw [List.getElem?_set] at hi
            split at hi
            · exact e (Option.some.inj hi ▸ e')
            · next c => exact c (columns_eq f.clean.nodup h.at_ hi)
    rw [Nat.pow_succ]
    rcases parted f r with r | ⟨a, b, t', rfl, ha, ft, hb⟩
    · exact Nat.lt_of_lt_of_le (Run.short f r) (Nat.le_mul_of_pos_right _ (Nat.succ_pos 1))
    · have h1 := Run.short f ha; have h2 := Run.short ft hb; clear parted r ha hb; omega

/-! ## The search takes such steps -/

/-- What a fold finds that keeps the first name among those that are `ok`. -/
theorem fold_first {α β : Type} {name : α → Src} {ok : β → Prop} {this : β → α} {f : Option α → β → Option α} (dec : ∀ r, Decidable (ok r)) : ∀ {rs : List β} {b : Option α} {a : α}, rs.foldl f b = some a →
    (∀ b r, ¬ ok r → f b r = b) → (∀ r, ok r → f none r = some (this r)) → (∀ b r, ok r → f (some b) r = if Src.before (name (this r)) (name b) then some (this r) else some b) →
    (b = some a ∨ ∃ r ∈ rs, ok r ∧ a = this r) ∧ (∀ a', b = some a' → Upto (name a) (name a')) ∧ ∀ r ∈ rs, ok r → Upto (name a) (name (this r))
  | [], b, a, h, _, _, _ => ⟨.inl h, fun a' h' => .inl (congrArg name (Option.some.inj (h.symm.trans h'))), nofun⟩
  | r :: rs, b, a, h, skip, none_, some_ => by
    obtain ⟨h1, h2, h3⟩ := fold_first dec (show rs.foldl f (f b r) = some a from h) skip none_ some_
    match dec r with
    | isFalse c =>
      rw [skip b r c] at h1 h2
      exact ⟨h1.imp_right fun ⟨x, hx, y⟩ => ⟨x, .tail _ hx, y⟩, h2, fun x hx ho => (List.mem_cons.mp hx).elim (fun e => absurd (e ▸ ho) c) (h3 x · ho)⟩
    | isTrue c =>
      have key : (f b r = b ∨ f b r = some (this r)) ∧ (∀ a', b = some a' → Upto (name a) (name a')) ∧ Upto (name a) (name (this r)) := by
        cases b with
        | none => exact ⟨.inr (none_ r c), nofun, h2 _ (none_ r c)⟩
        | some b =>
          by_cases e : Src.before (name (this r)) (name b) = true
          · have e1 := (some_ b r c).trans (ite_eq_left e)
            exact ⟨.inr e1, fun a' h' => (h2 _ e1).trans (.inr (Option.some.inj h' ▸ e)), h2 _ e1⟩
          · have e1 := (some_ b r c).trans (ite_eq_right e)
            exact ⟨.inl e1, fun a' h' => Option.some.inj h' ▸ h2 _ e1, (h2 _ e1).trans (upto_of_not e)⟩
      refine ⟨?_, key.2.1, fun x hx ho => (List.mem_cons.mp hx).elim (fun e => e ▸ key.2.2) (h3 x · ho)⟩
      rcases h1 with h1 | ⟨x, hx, y⟩
      · exact key.1.elim (fun e => .inl (e.symm.trans h1)) fun e => .inr ⟨r, .head _, c, (Option.some.inj (e.symm.trans h1)).symm⟩
      · exact .inr ⟨x, .tail _ hx, y⟩

/-- The equation that the search mends next. -/
def worst (t : Tab) : Option Eqn := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
  if 0 ≤ r.const then best else match best with
  | some b => if Src.before r.owner b.owner then some r else best
  | none => some r

theorem worst_first (h : worst t = some p) : p ∈ t.eqns ∧ p.const < 0 ∧ ∀ r ∈ t.eqns, r.const < 0 → Upto p.owner r.owner := by
  obtain ⟨h1, _, h3⟩ := fold_first (name := Eqn.owner) (ok := fun r => r.const < 0) (this := id) (fun _ => inferInstance) h (fun b r c => ite_eq_left (Int.not_lt.mp c))
    (fun r c => ite_eq_right (Int.not_le.mpr c)) (fun b r c => ite_eq_right (Int.not_le.mpr c))
  rcases h1 with h1 | ⟨r, hr, c, rfl⟩
  · cases h1
  · exact ⟨hr, c, h3⟩

theorem enters_first (w : p.entries.length = t.columns.length) (h : t.enters p (· < 0) = some q) :
    ∃ s, t.columns[q]? = some s ∧ p.entries.getD q 0 < 0 ∧ ∀ c x, t.columns[c]? = some x → p.entries.getD c 0 < 0 → Upto s x := by
  unfold Tab.enters at h
  obtain ⟨⟨s, q'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h; clear h
  have h := fold_first (name := (·.1)) (ok := fun y : (Src × Int) × Nat => y.1.2 < 0) (this := fun y => (y.1.1, y.2)) (fun _ => inferInstance) hf
    (fun b ⟨⟨s, x⟩, j⟩ c => by exact ite_eq_left (congrArg not (decide_eq_false c))) (fun ⟨⟨s, x⟩, j⟩ c => by exact ite_eq_right fun e => Bool.false_ne_true ((congrArg not (decide_eq_true c)).symm.trans e))
    (fun b ⟨⟨s, x⟩, j⟩ c => by exact ite_eq_right fun e => Bool.false_ne_true ((congrArg not (decide_eq_true c)).symm.trans e))
  obtain ⟨h1, _, h3⟩ := h
  have val : ∀ {c : Nat} {x : Int}, p.entries[c]? = some x → p.entries.getD c 0 = x := fun e => by rw [List.getD_eq_getElem?_getD, e]; rfl
  rcases h1 with h1 | ⟨⟨⟨s', x⟩, j⟩, hr, c, e⟩
  · cases h1
  · cases e
    obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.mp (List.mem_zipIdx_iff_getElem?.mp hr)
    refine ⟨_, a, (val b).symm ▸ c, fun c y hc hn => ?_⟩
    have hl : c < p.entries.length := w ▸ (List.getElem?_eq_some_iff.mp hc).1
    exact h3 ((y, p.entries[c]), c) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr ⟨hc, List.getElem?_eq_getElem hl⟩)) (val (List.getElem?_eq_getElem hl) ▸ hn)

/-- `Tab.settle`, one step written out. -/
theorem settle_eq (fuel : Nat) (t : Tab) : t.settle fuel = match worst t with
    | none => (.reached t, fuel)
    | some r => match t.enters r (· < 0) with
      | none => (.clash t r, fuel)
      | some q => match fuel with
        | 0 => (.spent, 0)
        | fuel + 1 => (t.pivot r q).settle fuel := by
  conv => lhs; unfold Tab.settle
  rfl

/-- **A search that its limit stops has taken all its steps, and would take one more.** -/
theorem settle_run : ∀ (fuel : Nat) {t : Tab} {j : Nat}, Fine names t → t.settle fuel = (.spent, j) → Run names names.length (fuel + 1) t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t j f e
    rw [settle_eq] at e
    split at e
    · cases e
    · next p hw =>
      split at e
      · cases e
      · next q hq =>
        obtain ⟨h1, h2, h3⟩ := worst_first hw
        obtain ⟨s, h4, h5, h6⟩ := enters_first (f.good.wide p h1) hq
        have h : Turn t p q s := ⟨h1, h2, h3, h4, h5, h6⟩
        exact .cons h (rank_small (f.owners p h1)) (rank_small (f.enters h)) (.nil _)
  | succ fuel ih =>
    intro t j f e
    rw [settle_eq] at e
    split at e
    · cases e
    · next p hw =>
      split at e
      · cases e
      · next q hq =>
        obtain ⟨h1, h2, h3⟩ := worst_first hw
        obtain ⟨s, h4, h5, h6⟩ := enters_first (f.good.wide p h1) hq
        have h : Turn t p q s := ⟨h1, h2, h3, h4, h5, h6⟩
        exact .cons h (rank_small (f.owners p h1)) (rank_small (f.enters h)) (ih (f.pivot h) e)

/-! ## A round -/

/-- The names of a round: the unknowns and the facts. -/
def all (n : Nat) (st : State) : List Src := (List.range n).map .unknown ++ st.facts.map (·.1)

theorem all_length (n : Nat) (st : State) : (all n st).length = n + st.facts.length := by
  unfold all; rw [List.length_append, List.length_map, List.length_map, List.length_range]

theorem start_fine {st : State} (told : Told n gs st) : Fine (all n st) (M30Bound.start n st.facts) where
  good := (Fit.start told).real.good
  clean := (Fit.start told).real.clean
  same := (Fit.start told).same
  columns := fun _ hs => List.mem_append_left _ hs
  owners := fun r hr => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact List.mem_append_right _ (List.mem_map_of_mem hx)

/-- **With `2 ^ (unknowns + facts) - 1` steps the search is never stopped by its limit.** -/
theorem settle_ends {st : State} (told : Told n gs st) {fuel : Nat} (h : 2 ^ (n + st.facts.length) ≤ fuel + 1) (j : Nat) : (M30Bound.start n st.facts).settle fuel ≠ (.spent, j) := fun e => by
  have := (settle_run fuel (start_fine told) e).short (start_fine told)
  rw [all_length] at this; omega

/-- **Then it ends in a contradiction if there is one in fractions**, and at a corner if not. -/
theorem settle_decides {st : State} (told : Told n gs st) {fuel : Nat} (h : 2 ^ (n + st.facts.length) ≤ fuel + 1) :
    (∃ u r j, (M30Bound.start n st.facts).settle fuel = (.clash u r, j) ∧ Against (st.facts.map (·.2))) ∨
      ∃ u j, (M30Bound.start n st.facts).settle fuel = (.reached u, j) ∧ ¬ Against (st.facts.map (·.2)) := by
  match e : (M30Bound.start n st.facts).settle fuel with
  | (.clash u r, j) => exact .inl ⟨u, r, j, rfl, clash_against told e⟩
  | (.reached u, j) => exact .inr ⟨u, j, rfl, fun a => no_corner told a e⟩
  | (.spent, j) => exact absurd e (settle_ends told h j)

/-! ## The sum that it gives is accepted -/

theorem total_ok {look : Src → Except Why Row} : ∀ {ps : List (Int × Src)}, (∀ p ∈ ps, 0 ≤ p.1 ∧ ∃ r, look p.2 = .ok r) → ∃ r, total n look ps = .ok r
  | [], _ => ⟨_, rfl⟩
  | (m, s) :: ps, h => by
    obtain ⟨h1, r, h2⟩ := h (m, s) (.head _)
    obtain ⟨t, h3⟩ := total_ok fun p hp => h p (.tail _ hp)
    refine ⟨plus m r t, ?_⟩
    unfold total
    rw [ite_eq_right (Int.not_lt.mpr h1), h2, h3]

theorem lowest_nonneg {ps : List (Int × Src)} (h : ∀ p ∈ ps, 0 ≤ p.1) : ∀ p ∈ lowest ps, 0 ≤ p.1 := by
  intro p hp
  unfold lowest at hp
  dsimp only at hp
  split at hp
  · exact h p hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact Int.ediv_nonneg (h q hq) (Int.natCast_nonneg _)

/-- **The table's own equation, as a sum of rows, says that a number above 0 is 0 or less.** -/
theorem clash_sum {st : State} (told : Told n gs st) {fuel j : Nat} {u : Tab} {r : Eqn} (e : (M30Bound.start n st.facts).settle fuel = (.clash u r, j)) :
    ∃ row, total n (say n gs st.lines) (lowest ((u.den, r.owner) :: u.parts r)) = .ok row ∧ M70Before.Never row := by
  obtain ⟨f, hr, neg, none_⟩ := settle_clash (P := Fit n gs st) (fun t p q f hp nz => f.pivot hp nz) fuel (.start told) e
  let ρ := meaning n gs st
  have known : ∀ p ∈ (u.den, r.owner) :: u.parts r, 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
    cases hp with
    | head => exact ⟨Int.le_of_lt f.real.good.pos, (f.real.owners r hr).resolve_left (f.plain r hr)⟩
    | tail _ hp =>
      have hz := List.of_mem_zip (List.mem_filter.mp hp).1
      exact ⟨enters_none (f.real.good.wide r hr) none_ _ hz.1, f.real.columns _ hz.2⟩
  have low : ∀ p ∈ lowest ((u.den, r.owner) :: u.parts r), 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
    obtain ⟨q, hq, e⟩ := lowest_names _ p hp
    exact ⟨lowest_nonneg (fun p hp => (known p hp).1) p hp, e ▸ (known q hq).2⟩
  obtain ⟨row, h⟩ := total_ok (n := n) fun p hp => (⟨(low p hp).1, (low p hp).2.imp fun _ h => h.1⟩ : 0 ≤ p.1 ∧ ∃ r, say n gs st.lines p.2 = .ok r)
  obtain ⟨g, hg, h1⟩ := lowest_combine ((u.den, r.owner) :: u.parts r)
  have h2 : ∀ i, (g : Int) * vec row i = -(r.const * e0 i) := fun i => by
    rw [total_vec (ρ := ρ) (fun _ _ => say_even told.even) (fun p hp r' e' => ?_) h i, h1]
    · show u.den * ρ r.owner i + combine ρ (u.parts r) i = _
      rw [f.real.says.parts f.real.good.wide hr i]; show u.den * ρ r.owner i + (-(u.den * ρ r.owner i) - r.const * e0 i) = _; omega
    · obtain ⟨_, a, b⟩ := (low p hp).2
      rw [a] at e'; cases e'; exact b
  have hg : (0 : Int) < g := Int.ofNat_lt.mpr hg
  refine ⟨row, h, fun c hc => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
    have := h2 (i + 1)
    rw [show e0 (i + 1) = 0 from rfl, Int.mul_zero, Int.neg_zero, show vec row (i + 1) = c from (List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · 0) (List.getElem?_cons_succ.trans hi))] at this
    exact Int.le_of_eq ((Int.mul_eq_zero.mp this).resolve_left (Int.ne_of_gt hg)).symm
  · have := h2 0
    rw [show e0 0 = 1 from rfl, Int.mul_one, show vec row 0 = row.2 from rfl] at this
    exact Int.not_le.mp fun c => by have := Int.mul_nonneg (Int.le_of_lt hg) (Int.neg_nonneg_of_nonpos c); rw [Int.mul_neg] at this; omega

/-! ## `oneSum` -/

open Cleap.Bridge.M173Refute (oneSum)
open Cleap.Bridge.M160Replay (Wide)

variable {rows : List Row}

/-- The rows as a round begins with them. -/
def opening (rows : List Row) : State := ⟨[], rows.zipIdx.map fun (r, k) => (.row k, r), false⟩

theorem opening_told (hw : Wide n rows) : Told n (consOf rows) (opening rows) where
  even := ⟨nofun, fun f hf => by
    obtain ⟨⟨r, k⟩, h, rfl⟩ := List.mem_map.mp hf
    exact hw r (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h))⟩
  facts := fun f hf => by
    obtain ⟨⟨r, k⟩, h, rfl⟩ := List.mem_map.mp hf
    have h := List.mem_zipIdx_iff_getElem?.mp h
    exact M160Replay.find_row h (hw r (List.mem_of_getElem? h))

theorem opening_rows (rows : List Row) : (opening rows).facts.map (·.2) = rows := by
  show (rows.zipIdx.map _).map _ = rows
  rw [List.map_map]; exact List.zipIdx_map_fst ..

theorem opening_length (rows : List Row) : (opening rows).facts.length = rows.length := by
  show (rows.zipIdx.map _).length = _; rw [List.length_map, List.length_zipIdx]

/-- An answer is one contradiction of the search. -/
theorem oneSum_of_clash (hw : Wide n rows) {pivots j : Nat} {u : Tab} {r : Eqn} (e : (M30Bound.start n (opening rows).facts).settle pivots = (.clash u r, j)) : (oneSum pivots n rows).isSome = true := by
  obtain ⟨row, h, never⟩ := clash_sum (opening_told hw) e
  have h : derive n (M23Round.find n (consOf rows) [] 0) (.sum (lowest ((u.den, r.owner) :: u.parts r))) = .ok row := h
  have hp : push n (consOf rows) [] (.sum (lowest ((u.den, r.owner) :: u.parts r))) = some ([⟨.sum (lowest ((u.den, r.owner) :: u.parts r)), row⟩], .line 0, row) := by
    unfold push
    rw [show ([] : List Line).length = 0 from rfl, h]; rfl
  have right := M70Before.Right.push (n := n) (gs := consOf rows) (ls := []) nofun h
  have hc : check n (consOf rows) ⟨[⟨.sum (lowest ((u.den, r.owner) :: u.parts r)), row⟩], .line 0⟩ = none := M160Replay.check_one right.1 right.2 never
  unfold oneSum
  rw [show (M30Bound.start n (rows.zipIdx.map fun (r, k) => (Src.row k, r))).settle pivots = _ from e]
  dsimp only
  rw [hp]
  dsimp only
  rw [dite_eq_left hc]; rfl

/-- And there is no other. -/
theorem clash_of_oneSum {pivots : Nat} (h : (oneSum pivots n rows).isSome = true) : ∃ u r j, (M30Bound.start n (opening rows).facts).settle pivots = (.clash u r, j) := by
  unfold oneSum at h
  split at h
  · next u r j e => exact ⟨u, r, j, e⟩
  · cases h

/-- **Whatever the limit, an answer means that no fractions of 0 or more satisfy the rows.** So one that only whole numbers don't satisfy is never found. -/
theorem oneSum_against (hw : Wide n rows) {pivots : Nat} (h : (oneSum pivots n rows).isSome = true) : Against rows := by
  obtain ⟨u, r, j, e⟩ := clash_of_oneSum h
  exact opening_rows rows ▸ clash_against (opening_told hw) e

/-- **Every contradiction in fractions is found** if the limit is `2 ^ (unknowns + rows) - 1` or more. -/
theorem oneSum_complete (hw : Wide n rows) {pivots : Nat} (hp : 2 ^ (n + rows.length) ≤ pivots + 1) (a : Against rows) : (oneSum pivots n rows).isSome = true := by
  rcases settle_decides (opening_told hw) (fuel := pivots) (by rw [opening_length]; exact hp) with ⟨u, r, j, e, _⟩ | ⟨_, _, _, h⟩
  · exact oneSum_of_clash hw e
  · exact absurd a (by rw [opening_rows] at h; exact h)

/-- **What one sum can prove.** -/
theorem oneSum_iff (hw : Wide n rows) {pivots : Nat} (hp : 2 ^ (n + rows.length) ≤ pivots + 1) : (oneSum pivots n rows).isSome = true ↔ Against rows :=
  ⟨oneSum_against hw, oneSum_complete hw hp⟩

/-- **Under a smaller limit an answer is missing only where the search was stopped.** -/
theorem oneSum_missed (hw : Wide n rows) {pivots : Nat} (a : Against rows) (h : oneSum pivots n rows = none) : ∃ j, (M30Bound.start n (opening rows).facts).settle pivots = (.spent, j) := by
  match e : (M30Bound.start n (opening rows).facts).settle pivots with
  | (.spent, j) => exact ⟨j, rfl⟩
  | (.reached u, j) => exact absurd e (no_corner (opening_told hw) (by rw [opening_rows]; exact a))
  | (.clash u r, j) => have := oneSum_of_clash hw e; rw [h] at this; cases this

/-- So for each list of rows it can be decided whether fractions satisfy them. -/
def againstDec (hw : Wide n rows) : Decidable (Against rows) := decidable_of_iff _ (oneSum_iff hw (pivots := 2 ^ (n + rows.length)) (Nat.le_succ _))

end Cleap.Bridge.M187Enough
