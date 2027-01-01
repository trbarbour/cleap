import Cleap.Bridge.M204Bound

/-!
# Cleap.Bridge.M223Steps: the way to the first corner never has the same columns twice (step M223, an experiment)

doc/TASK-LEAN-AFTER-1635.md M223; doc/reports/REPORT-M223.md. Step M187 bounds the steps of `Tab.settle` by `2 ^ k` for `k` names, which is far beyond the command's 2,000 steps in a third round. Step M204 counts the columns for the search for a bound. Here they are counted for the first corner.

* `Path.new`: **a way of one step or more ends with other columns than it began with.** The last name that moves does so once.
* `Path.short`: so there are fewer steps than choices of `n` names among all. `settle_decides`: with that many the search ends, in a contradiction if and only if no fractions satisfy the facts.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M223Steps

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M187Enough
open Cleap.Bridge.M204Bound (choose key key_mem key_length filter_picks picks picks_length nodup_le once mem_once once_nodup once_length choose_mono)

variable {names : List Src} {n k : Nat} {gs : List Con} {t u : Tab} {p : Eqn} {q : Nat} {s x : Src}

/-- Step M187's `Run`, with the table at its end. -/
inductive Path (names : List Src) (k : Nat) : Nat → Tab → Tab → Prop where
  | nil (t : Tab) : Path names k 0 t t
  | cons {t u : Tab} {p : Eqn} {q : Nat} {s : Src} {len : Nat} (turn : Turn t p q s) (leaves : rank names p.owner < k) (enters : rank names s < k)
      (rest : Path names k len (t.pivot p q) u) : Path names k (len + 1) t u

theorem path_of {len : Nat} (r : Run names k len t) : ∃ u, Path names k len t u := by
  induction r with
  | nil t => exact ⟨t, .nil t⟩
  | cons h h1 h2 _ ih => exact ih.imp fun _ => .cons h h1 h2

theorem Path.fine {len : Nat} (r : Path names k len t u) : Fine names t → Fine names u ∧ u.columns.length = t.columns.length := by
  induction r with
  | nil t => exact fun f => ⟨f, rfl⟩
  | cons h _ _ _ ih => exact fun f => ⟨(ih (f.pivot h)).1, (ih (f.pivot h)).2.trans List.length_set⟩

/-- A step changes nothing about the other names. -/
theorem turn_still (h : Turn t p q s) (hp : x ≠ p.owner) (hs : x ≠ s) : x ∈ (t.pivot p q).columns ↔ x ∈ t.columns := by
  constructor
  · exact fun hm => (List.mem_or_eq_of_mem_set hm).resolve_right hp
  · intro hm
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    refine List.mem_of_getElem? (i := i) ?_
    show (t.columns.set q p.owner)[i]? = _
    rw [List.getElem?_set_ne fun e => ?_]
    · exact hi
    · subst e; rw [h.at_] at hi; exact hs (Option.some.inj hi).symm

/-- The name that leaves is a column afterwards, and the one that enters isn't. -/
theorem turn_moves (f : Fine names t) (h : Turn t p q s) : p.owner ∉ t.columns ∧ p.owner ∈ (t.pivot p q).columns ∧ s ∈ t.columns ∧ s ∉ (t.pivot p q).columns := by
  have out := f.apart h.mem h.low
  have hq := (List.getElem?_eq_some_iff.mp h.at_).1
  refine ⟨out, List.mem_of_getElem? (i := q) (List.getElem?_set_self hq), List.mem_of_getElem? h.at_, fun hm => ?_⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  have hi : (t.columns.set q p.owner)[i]? = some s := hi
  rw [List.getElem?_set] at hi
  split at hi
  · exact out (Option.some.inj hi ▸ List.mem_of_getElem? h.at_)
  · next c => exact c (columns_eq f.clean.nodup h.at_ hi)

/-- **Names from rank `k` on don't move.** -/
theorem Path.still {len : Nat} (r : Path names k len t u) (hk : k ≤ rank names x) : x ∈ u.columns ↔ x ∈ t.columns := by
  induction r with
  | nil => exact Iff.rfl
  | cons h h1 h2 _ ih => exact ih.trans (turn_still h (fun e => by subst e; omega) fun e => by subst e; omega)

/-- **After it has moved, this name moves no more**: step M187's `Run.rest`, with the end. -/
theorem Path.rest (hx : x ∈ names) (hk : rank names x = k) {len : Nat} (r : Path names (k + 1) len t u) : Fine names t →
    (¬ Bars names k t ∧ x ∈ t.columns) ∨ (Bars names k t ∧ x ∉ t.columns) → Path names k len t u := by
  induction r with
  | nil t => exact fun _ _ => .nil t
  | @cons t u p q s len h h1 h2 _ ih =>
    intro f c
    have hp : x ≠ p.owner := fun e => c.elim (fun c => f.apart h.mem h.low (e ▸ c.2)) fun c => h.free f (e ▸ hk) c.1
    have hs : x ≠ s := fun e => c.elim (fun c => c.1 (h.bars f (e ▸ hk) (Nat.le_of_lt_succ h1))) fun c => c.2 (e ▸ List.mem_of_getElem? h.at_)
    have hb := h.bars_iff f (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
    have still := turn_still h hp hs
    refine .cons h (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) fun e => hp (rank_inj hx (f.owners p h.mem) (hk.trans e.symm)))
      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) fun e => hs (rank_inj hx (f.enters h) (hk.trans e.symm)))
      (ih (f.pivot h) (c.imp (fun c => ⟨fun b => c.1 (hb.mp b), still.mpr c.2⟩) fun c => ⟨hb.mpr c.1, fun hm => c.2 (still.mp hm)⟩))

/-- **The name of rank `k` doesn't move, or it ends on the other side.** -/
theorem Path.moved {len : Nat} (r : Path names (k + 1) len t u) : Fine names t → Path names k len t u ∨ ∃ x, x ∈ names ∧ (x ∈ u.columns ↔ x ∉ t.columns) := by
  suffices Fine names t → Path names k len t u ∨ ∃ x, x ∈ names ∧ rank names x = k ∧ (x ∈ u.columns ↔ x ∉ t.columns) from fun f => (this f).imp_right fun ⟨x, h1, _, h2⟩ => ⟨x, h1, h2⟩
  induction r with
  | nil t => exact fun _ => .inl (.nil t)
  | @cons t u p q s len h h1 h2 r ih =>
    intro f
    obtain ⟨m1, m2, m3, m4⟩ := turn_moves f h
    have hb := h.bars_iff f (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
    by_cases e : rank names p.owner = k
    · have r := r.rest (f.owners p h.mem) e (f.pivot h) (.inl ⟨fun b => h.free f e (hb.mp b), m2⟩)
      exact .inr ⟨_, f.owners p h.mem, e, ⟨fun _ => m1, fun _ => (r.still (Nat.le_of_eq e.symm)).mpr m2⟩⟩
    · by_cases e' : rank names s = k
      · have r := r.rest (f.enters h) e' (f.pivot h) (.inr ⟨hb.mpr (h.bars f e' (Nat.le_of_lt_succ h1)), m4⟩)
        exact .inr ⟨_, f.enters h, e', ⟨fun hm => absurd ((r.still (Nat.le_of_eq e'.symm)).mp hm) m4, fun hm => absurd m3 hm⟩⟩
      · refine (ih (f.pivot h)).imp (.cons h (by omega) (by omega)) fun ⟨x, hx, hk, hm⟩ => ⟨x, hx, hk, hm.trans (not_congr (turn_still h ?_ ?_))⟩
        · exact fun c => e (c ▸ hk)
        · exact fun c => e' (c ▸ hk)

/-- **A way of one step or more ends with other columns.** -/
theorem Path.new : ∀ {k len : Nat} {t : Tab}, Path names k (len + 1) t u → Fine names t → ¬ ∀ x, x ∈ u.columns ↔ x ∈ t.columns
  | 0, _, _, .cons _ h _ _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, r, f => fun same => (r.moved f).elim (fun r => r.new f same) fun ⟨x, _, h⟩ =>
    have out : x ∉ _ := fun m => h.mp ((same x).mpr m) m
    out ((same x).mp (h.mpr out))

theorem fine_once (f : Fine names t) : Fine (once names) t :=
  { f with columns := fun s h => mem_once.mpr (f.columns s h), owners := fun r h => mem_once.mpr (f.owners r h) }

/-- The tables of the way have different columns. Step M204's `Walk.keys` for this search. -/
theorem Path.keys {len : Nat} (r : Path names k len t u) : Fine names t →
    ∃ ks : List (List Src), ks.length = len + 1 ∧ ks.Nodup ∧ ∀ c ∈ ks, ∃ m v, Path names k m t v ∧ c = key (once names) v := by
  induction r with
  | nil t => exact fun _ => ⟨[key (once names) t], rfl, List.nodup_cons.mpr ⟨nofun, .nil⟩, fun _ h => ⟨0, t, .nil t, List.mem_singleton.mp h⟩⟩
  | @cons t u p q s len h h1 h2 _ ih =>
    intro f
    obtain ⟨ks, e, nd, all⟩ := ih (f.pivot h)
    refine ⟨key (once names) t :: ks, congrArg (· + 1) e, List.nodup_cons.mpr ⟨fun hm => ?_, nd⟩, fun c hc => ?_⟩
    · obtain ⟨m, v, w, ek⟩ := all _ hm
      exact (Path.cons h h1 h2 w).new f fun x => by rw [← key_mem (fine_once (w.fine (f.pivot h)).1), ← ek, key_mem (fine_once f)]
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨0, t, .nil t, rfl⟩
      · obtain ⟨m, v, w, ek⟩ := all c hc
        exact ⟨m + 1, v, .cons h h1 h2 w, ek⟩

/-- **Fewer steps than there are choices of columns among the names.** -/
theorem Path.short {len : Nat} (r : Path names k len t u) (f : Fine names t) : len < choose names.length t.columns.length := by
  obtain ⟨ks, e, nd, all⟩ := r.keys f
  have := nodup_le (ys := picks (once names) t.columns.length) nd fun c hc => by
    obtain ⟨m, v, w, rfl⟩ := all c hc
    have hl := (key_length (once_nodup names) (fine_once (w.fine f).1)).trans (w.fine f).2
    have := filter_picks (v.columns.contains ·) (once names)
    rwa [show ((once names).filter (v.columns.contains ·)).length = t.columns.length from hl] at this
  rw [picks_length] at this
  have := choose_mono t.columns.length (once_length names)
  omega

/-! ## A round -/

/-- The steps that are always enough for the first corner of a round with `m` facts, and for the bound of one unknown. -/
def way (n m : Nat) : Nat := choose (n + m) n - 1

theorem way_mono {m m' : Nat} (h : m ≤ m') : way n m ≤ way n m' := Nat.sub_le_sub_right (choose_mono n (Nat.add_le_add_left h n)) 1

/-- **With that many steps the limit never stops the search**, and it ends in a contradiction if there is one in fractions, and at a corner if not. -/
theorem settle_decides {st : State} (told : Told n gs st) {fuel : Nat} (h : way n st.facts.length ≤ fuel) :
    (∃ u r j, (M30Bound.start n st.facts).settle fuel = (.clash u r, j) ∧ Against (st.facts.map (·.2))) ∨
      ∃ u j, (M30Bound.start n st.facts).settle fuel = (.reached u, j) ∧ ¬ Against (st.facts.map (·.2)) := by
  match e : (M30Bound.start n st.facts).settle fuel with
  | (.clash u r, j) => exact .inl ⟨u, r, j, rfl, M162Clash.clash_against told e⟩
  | (.reached u, j) => exact .inr ⟨u, j, rfl, fun a => no_corner told a e⟩
  | (.spent, j) =>
    have f := start_fine told
    obtain ⟨u, r⟩ := path_of (settle_run fuel f e)
    have := r.short f
    rw [all_length, show (M30Bound.start n st.facts).columns.length = n by show ((List.range n).map Src.unknown).length = n; rw [List.length_map, List.length_range]] at this
    unfold way at h
    exact absurd this (by omega)

end Cleap.Bridge.M223Steps
