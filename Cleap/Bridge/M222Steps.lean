import Cleap.Bridge.M213Second

/-!
# Cleap.Bridge.M222Steps: the way to the first corner takes at most as many steps as there are choices of columns (step M222, an experiment)

doc/TASK-LEAN-AFTER-1635.md M222; doc/reports/REPORT-M222.md. Step M187 bounds the steps of `Tab.settle` by `2 ^ k` for `k` names. With `c` columns it is the number of choices of `c` names among the `k`, by the same induction. For `x = y, x + y = 2z + 1` that is 35 and not 128 in the first round, and the command's 2,000 steps are enough only with it.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M222Steps

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M187Enough
open Cleap.Bridge.M204Bound (choose choose_mono choose_step)

variable {names : List Src} {n k : Nat} {gs : List Con} {t : Tab} {p : Eqn} {q : Nat}

/-- How many columns are among the first `k` names. -/
def among (names : List Src) (k : Nat) (cols : List Src) : Nat := cols.countP fun s => decide (rank names s < k)

/-- **A step within the first `k` names keeps their number among the columns.** -/
theorem among_set {k : Nat} {s x : Src} (hs : rank names s < k) (hx : rank names x < k) : ∀ {cols : List Src} {q : Nat}, cols[q]? = some s → among names k (cols.set q x) = among names k cols
  | [], _, h => nomatch h
  | y :: cols, 0, h => by
    cases h
    show List.countP _ (x :: cols) = List.countP _ (_ :: cols)
    rw [List.countP_cons_of_pos (p := fun s => decide (rank names s < k)) (decide_eq_true hx), List.countP_cons_of_pos (p := fun s => decide (rank names s < k)) (decide_eq_true hs)]
  | y :: cols, q + 1, h => by
    show List.countP _ (y :: cols.set q x) = List.countP _ (y :: cols)
    rw [List.countP_cons, List.countP_cons, show List.countP _ (cols.set q x) = List.countP _ cols from among_set hs hx h]

/-- The name of rank `k` counts one where it is a column, and nothing where it isn't. -/
theorem among_succ {x : Src} (hx : x ∈ names) (hk : rank names x = k) : ∀ {cols : List Src}, cols.Nodup → (∀ s ∈ cols, s ∈ names) →
    (x ∈ cols → among names (k + 1) cols = among names k cols + 1) ∧ (x ∉ cols → among names (k + 1) cols = among names k cols)
  | [], _, _ => ⟨nofun, fun _ => rfl⟩
  | y :: cols, hn, hm => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    obtain ⟨h1, h2⟩ := among_succ hx hk n2 fun s h => hm s (.tail _ h)
    show (_ → List.countP _ (y :: cols) = List.countP _ (y :: cols) + 1) ∧ (_ → List.countP _ (y :: cols) = List.countP _ (y :: cols))
    rw [List.countP_cons, List.countP_cons]
    have h1 : x ∈ cols → List.countP (fun s => decide (rank names s < k + 1)) cols = List.countP (fun s => decide (rank names s < k)) cols + 1 := h1
    have h2 : x ∉ cols → List.countP (fun s => decide (rank names s < k + 1)) cols = List.countP (fun s => decide (rank names s < k)) cols := h2
    by_cases e : y = x
    · subst e
      refine ⟨fun _ => ?_, fun h => absurd (.head _) h⟩
      rw [h2 n1, ite_eq_left (decide_eq_true (by omega)), ite_eq_right (fun h => by have := of_decide_eq_true h; omega)]
    · have ne : rank names y ≠ k := fun h => e (rank_inj (hm y (.head _)) hx (h.trans hk.symm))
      have same : (decide (rank names y < k + 1)) = decide (rank names y < k) := decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      rw [same]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h1 ((List.mem_cons.mp h).resolve_left fun h => e h.symm)]; omega
      · rw [h2 fun h' => h (.tail _ h')]

/-- **Steps that move only the first `k` names are fewer than the choices of columns among them.** -/
theorem run_short : ∀ {k len : Nat} {t : Tab}, Fine names t → Run names k len t → len < choose k (among names k t.columns)
  | 0, _, t, _, .nil _ => by
    have : among names 0 t.columns = 0 := by
      unfold M222Steps.among
      exact M95Reach.count_none fun s _ h => Nat.not_lt_zero _ (of_decide_eq_true h)
    rw [this]; exact Nat.one_pos
  | 0, _, _, _, .cons _ h _ _ => absurd h (Nat.not_lt_zero _)
  | k + 1, len, t, f, r => by
    -- The steps before this name moves, and those after it. In one of the two parts it is a column, and in the other one it isn't.
    have parted : ∀ {len : Nat} {t : Tab}, Fine names t → Run names (k + 1) len t → Run names k len t ∨ ∃ a b t' x, len = a + 1 + b ∧ x ∈ names ∧ rank names x = k ∧
        Run names k a t ∧ Fine names t' ∧ Run names k b t' ∧ among names (k + 1) t'.columns = among names (k + 1) t.columns ∧ (x ∈ t'.columns ↔ x ∉ t.columns) := by
      intro len t f r
      induction r with
      | nil t => exact .inl (.nil t)
      | @cons t p q s len h h1 h2 r ih =>
        have hc : among names (k + 1) (t.pivot p q).columns = among names (k + 1) t.columns := among_set h2 h1 h.at_
        have hq := (List.getElem?_eq_some_iff.mp h.at_).1
        by_cases c : rank names p.owner < k ∧ rank names s < k
        · refine (ih (f.pivot h)).imp (.cons h c.1 c.2 ·) fun ⟨a, b, t', x, e, hx, hk, ha, ft, hb, e1, e2⟩ =>
            ⟨a + 1, b, t', x, by rw [e, Nat.add_right_comm _ b], hx, hk, .cons h c.1 c.2 ha, ft, hb, e1.trans hc, e2.trans (not_congr ?_)⟩
          have np : p.owner ≠ x := fun e => by rw [e, hk] at c; exact Nat.lt_irrefl _ c.1
          have ns : s ≠ x := fun e => by rw [e, hk] at c; exact Nat.lt_irrefl _ c.2
          constructor
          · intro hm
            exact (List.mem_or_eq_of_mem_set hm).resolve_right fun e => np e.symm
          · intro hm
            obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
            refine List.mem_of_getElem? (i := i) ?_
            show (t.columns.set q p.owner)[i]? = _
            rw [List.getElem?_set_ne fun e => ?_]
            · exact hi
            · subst e; rw [h.at_] at hi; exact ns (Option.some.inj hi)
        · have hb := h.bars_iff f (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
          by_cases e : rank names p.owner = k
          · have enters : p.owner ∈ (t.pivot p q).columns := List.mem_of_getElem? (i := q) (List.getElem?_set_self hq)
            have out : p.owner ∉ t.columns := f.apart h.mem h.low
            refine .inr ⟨0, len, t.pivot p q, p.owner, by rw [Nat.zero_add, Nat.add_comm], f.owners p h.mem, e, .nil t, f.pivot h, ?_, hc, ⟨fun _ => out, fun _ => enters⟩⟩
            exact Run.rest (f.owners p h.mem) e (f.pivot h) r (.inl ⟨fun b => h.free f e (hb.mp b), enters⟩)
          · have e' : rank names s = k := Nat.le_antisymm (Nat.le_of_lt_succ h2) (Nat.not_lt.mp fun l => c ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) e, l⟩)
            have gone : s ∉ (t.pivot p q).columns := fun hm => by
              obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
              have hi : (t.columns.set q p.owner)[i]? = some s := hi
              rw [List.getElem?_set] at hi
              split at hi
              · exact e (Option.some.inj hi ▸ e')
              · next c => exact c (columns_eq f.clean.nodup h.at_ hi)
            refine .inr ⟨0, len, t.pivot p q, s, by rw [Nat.zero_add, Nat.add_comm], f.enters h, e', .nil t, f.pivot h, ?_, hc, ⟨fun hm => absurd hm gone, fun hm => absurd (List.mem_of_getElem? h.at_) hm⟩⟩
            exact Run.rest (f.enters h) e' (f.pivot h) r (.inr ⟨hb.mpr (h.bars f e' (Nat.le_of_lt_succ h1)), gone⟩)
    rcases parted f r with r | ⟨a, b, t', x, rfl, hx, hk, ha, ft, hb, e, io⟩
    · -- Nothing of rank `k` moves.
      have h := run_short f r
      clear parted
      have le : choose k (among names k t.columns) ≤ choose (k + 1) (among names (k + 1) t.columns) := by
        have mono : ∀ cols : List Src, cols.Nodup → (∀ s ∈ cols, s ∈ names) → among names (k + 1) cols = among names k cols ∨ among names (k + 1) cols = among names k cols + 1 := by
          intro cols hn hm
          by_cases c : ∃ x ∈ cols, rank names x = k
          · obtain ⟨x, h1, h2⟩ := c; exact .inr ((among_succ (hm x h1) h2 hn hm).1 h1)
          · refine .inl (List.countP_congr fun s hs => ?_)
            rw [decide_eq_true_iff, decide_eq_true_iff]
            have : rank names s ≠ k := fun h => c ⟨s, hs, h⟩
            constructor <;> intro h <;> omega
        rcases mono _ f.clean.nodup f.columns with e | e
        · rw [e]; exact choose_step _ _
        · rw [e]; exact Nat.le_add_right _ _
      exact Nat.lt_of_lt_of_le h le
    · have h1 := run_short f ha
      have h2 := run_short ft hb
      clear parted r ha hb
      obtain ⟨t1, t2⟩ := among_succ hx hk f.clean.nodup f.columns
      obtain ⟨u1, u2⟩ := among_succ hx hk ft.clean.nodup ft.columns
      by_cases c : x ∈ t.columns
      · have t1 := t1 c
        have u2 := u2 fun h => io.mp h c
        rw [t1]
        show _ < choose k _ + choose k _
        rw [show among names k t.columns + 1 = among names k t'.columns by omega]
        omega
      · have t2 := t2 c
        have u1 := u1 (io.mpr c)
        rw [show among names (k + 1) t.columns = among names k t'.columns + 1 by omega]
        show _ < choose k _ + choose k _
        rw [show among names k t'.columns + 1 = among names k t.columns by omega]
        omega

/-- **With this many steps the way to the first corner is never stopped by its limit.** -/
theorem settle_ends {st : State} (told : Told n gs st) {fuel : Nat} (h : choose (n + st.facts.length) n ≤ fuel + 1) (j : Nat) : (M30Bound.start n st.facts).settle fuel ≠ (.spent, j) := fun e => by
  have f := start_fine told
  have := run_short f (settle_run fuel f e)
  have cols : among (all n st) (all n st).length (M30Bound.start n st.facts).columns = n := by
    have : ∀ cols : List Src, (∀ s ∈ cols, s ∈ all n st) → among (all n st) (all n st).length cols = cols.length := fun cols h => by
      induction cols with
      | nil => rfl
      | cons y cols ih =>
        show List.countP _ (y :: cols) = _
        rw [List.countP_cons_of_pos (p := fun s => decide (rank (all n st) s < (all n st).length)) (decide_eq_true (rank_small (h y (.head _))))]
        exact congrArg (· + 1) (ih fun s hs => h s (.tail _ hs))
    rw [this _ f.columns]
    show ((List.range n).map Src.unknown).length = n
    rw [List.length_map, List.length_range]
  rw [cols, all_length] at this; omega

/-- Then it ends in a contradiction if there is one in fractions, and at a corner if not. -/
theorem settle_decides {st : State} (told : Told n gs st) {fuel : Nat} (h : choose (n + st.facts.length) n ≤ fuel + 1) :
    (∃ u r j, (M30Bound.start n st.facts).settle fuel = (.clash u r, j) ∧ Against (st.facts.map (·.2))) ∨
      ∃ u j, (M30Bound.start n st.facts).settle fuel = (.reached u, j) ∧ ¬ Against (st.facts.map (·.2)) := by
  match e : (M30Bound.start n st.facts).settle fuel with
  | (.clash u r, j) => exact .inl ⟨u, r, j, rfl, M162Clash.clash_against told e⟩
  | (.reached u, j) => exact .inr ⟨u, j, rfl, fun a => no_corner told a e⟩
  | (.spent, j) => exact absurd e (settle_ends told h j)

end Cleap.Bridge.M222Steps
