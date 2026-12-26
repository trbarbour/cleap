import Cleap.Bridge.M68Thin
import Cleap.Bridge.M78Compare

/-!
# Cleap.Bridge.M94Again: when a failed search for an order can be used again after step M78's cleaning (step M94, an experiment)

doc/TASK-LEAN-AFTER-811.md M94; doc/reports/REPORT-M94.md. Step M68 uses a failure again after rows are added, if no rows are left out or only those with the same coefficients. Step M78's
cleaner compares rows up to a factor, and an added row can take an obstruction away (`M94Tests`). So here is what can still be used. **No rule and no table reads this module.**

* `seek`: step M43's search with a cleaner. `seek_order`, `seek_dead`: what an order and a full search without one say of the driver.
* **Equality**: `refused_same`: if the cleaned rows are the same, a refused order stays refused. `seek_same`: the statement for a failed search, with the limits it may be used for.
* `push`: one row more, compared with the cleaned rows only. `clean_push`: that is the cleaning of all rows. `push_idle`: when nothing changes. Then every reply stands, whatever the search.
* `key`: the cleaned rows in a fixed order, to look a system up. `key_iff`: the same key exactly for the same cleaned rows.
* **Inclusion** isn't enough. It is with one hidden unknown, if the cleaned rows are included (`one_hidden`), and with step M42's rule `simple` after a division (`same_reuse`), which leaves out fewer rows.
* `blocked_none`: a coefficient other than 0, 1 and -1 for each hidden unknown refuses all orders, with any cleaner and any limit.
* **Contradictions are another matter**: `empty_more`, `impossible_only`, `impossible_out`. They are about solutions, and stay when rows are added. A failure never says that there is none.
-/

namespace Cleap.Bridge.M94Again

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain (leaves)
open Cleap.Bridge.M42Thin (Rule simple negative simple_lefts)
open Cleap.Bridge.M43Order (Cand Policy Reach Found look look_ready look_all tries tries_order tries_dead Places erase_length perm_erase)
open Cleap.Bridge.M52Norm (Cleaner norm normal go run go_of_run)
open Cleap.Bridge.M68Reuse (having split_parts split_small lefts)
open Cleap.Bridge.M68Thin (Under Once)
open Cleap.Bridge.M78Compare (cleaner scaled scaled_ordered beats impossible clean_cons clean_nodup perm_of_mem go_perm mem_clean)

variable {R : Cleaner} {pol : Policy} {t : Reach} {limit limit' links n : Nat} {hidden order : List Nat} {rows rows' : List Row}

/-! ## The driver -/

/-- One link of step M52's driver, and the rest. -/
theorem go_cons {names order : List Nat} {x after : Nat} {rows : List Row} :
    (∃ r, go R limit names (x :: order) after rows = .ok r) ↔ x ∈ names ∧ ∃ p, split (names.idxOf x) 0 rows = .ok p ∧ leaves p ≤ limit ∧
      ∃ r, go R limit (names.erase x) order (after + 1) (R.clean p.project) = .ok r := by
  constructor
  · rintro ⟨r, h⟩
    unfold go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i hl
          split at h
          · cases h
          · rename_i r' hr; exact ⟨hx, p, hp, hl, r', hr⟩
        · cases h
    · cases h
  · rintro ⟨hx, p, hp, hl, r, hr⟩
    unfold go
    rw [ite_eq_left hx]
    split
    · rename_i h; rw [hp] at h; cases h
    · rename_i q hq
      rw [hp] at hq; cases hq
      rw [ite_eq_left hl, hr]
      exact ⟨_, rfl⟩

theorem run_go : (∃ r, run R limit n order rows = .ok r) ↔ ∃ r, go R limit (List.range n) order 0 (R.clean rows) = .ok r :=
  ⟨fun ⟨_, h⟩ => ⟨_, go_of_run h⟩, fun ⟨r, h⟩ => ⟨⟨r.1, r.2⟩, by unfold run; rw [h]⟩⟩

/-! ## The search -/

/-- **Step M43's search, with the rows cleaned after each link.** -/
def search (R : Cleaner) (pol : Policy) (t : Reach) (limit : Nat) : (k : Nat) → (names hidden : List Nat) → (rows : List Row) → (left : Nat) → Found × Nat
  | 0, _, _, _, left => (.order [], left)
  | k + 1, names, hidden, rows, left =>
    let l := look limit names rows hidden
    tries (fun c left => search R pol t limit k (names.erase c.name) (hidden.erase c.name) (R.clean c.parts.project) left) l.unsupported l.wide (t.of (pol.sort l.cands)) left

theorem search_order : ∀ {k : Nat} {names hidden : List Nat} {rows : List Row} {left l : Nat} {xs : List Nat},
    hidden.length = k → Places names hidden → search R pol t limit k names hidden rows left = (.order xs, l) →
    xs.Perm hidden ∧ ∀ after, ∃ r, go R limit names xs after rows = .ok r
  | 0, _, hidden, _, _, _, _, hk, _, h => by cases h; cases List.eq_nil_of_length_eq_zero hk; exact ⟨.nil, fun _ => ⟨_, rfl⟩⟩
  | k + 1, names, hidden, rows, left, l, xs, hk, hp, h => by
    obtain ⟨c, hc, ys, _, _, rfl, hs⟩ := tries_order h
    obtain ⟨hx, h1, h2⟩ := look_ready c ((pol.same _ _).mp (Reach.of_mem hc))
    obtain ⟨h3, h4⟩ := search_order (erase_length hx hk) (hp.erase hx) hs
    exact ⟨(h3.cons _).trans (perm_erase hx).symm, fun after => go_cons.mpr ⟨hp.there _ hx, c.parts, h1, h2, h4 _⟩⟩

theorem search_dead : ∀ {k : Nat} {names hidden : List Nat} {rows : List Row} {left l u w : Nat},
    hidden.length = k → search R pol .all limit k names hidden rows left = (.dead u w, l) → ∀ {limit' : Nat}, limit' ≤ limit ∨ w = 0 →
    ∀ {order : List Nat} {after : Nat}, order.Perm hidden → ¬ ∃ r, go R limit' names order after rows = .ok r
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by cases h
  | k + 1, names, hidden, rows, left, l, u, w, hk, h, limit', hw, order, after, ho => by
    obtain ⟨h1, h2⟩ := tries_dead h
    cases order with
    | nil => rw [← ho.length_eq] at hk; cases hk
    | cons x order =>
      intro hr
      obtain ⟨-, p, hp, hl, hr⟩ := go_cons.mp hr
      have hx : x ∈ hidden := ho.mem_iff.mp (.head _)
      rcases look_all (limit := limit) x hx p hp with ⟨-, hc⟩ | ⟨h3, h4⟩
      · obtain ⟨_, _, _, b, hs, hb⟩ := h2 _ ((pol.same _ _).mpr hc)
        exact search_dead (erase_length hx hk) hs (hw.imp id fun e => by omega) (ho.trans (perm_erase hx)).cons_inv hr
      · rcases hw with hw | hw <;> omega

/-- The search on rows that are clean already, with the links that are left. **It sees nothing but these rows and its limits.** -/
def seekClean (R : Cleaner) (pol : Policy) (t : Reach) (limit links n : Nat) (hidden : List Nat) (rows : List Row) : Found × Nat :=
  search R pol t limit hidden.length (List.range n) hidden rows links

/-- **An order for the unknowns `hidden` out of `n`**, or why there is none. -/
def seek (R : Cleaner) (pol : Policy) (t : Reach) (limit links n : Nat) (hidden : List Nat) (rows : List Row) : Found × Nat :=
  seekClean R pol t limit links n hidden (R.clean rows)

theorem seek_order {xs : List Nat} {l : Nat} (hn : hidden.Nodup) (hh : ∀ x ∈ hidden, x < n) (h : seek R pol t limit links n hidden rows = (.order xs, l)) :
    xs.Perm hidden ∧ ∃ r, run R limit n xs rows = .ok r :=
  let ⟨h1, h2⟩ := search_order rfl ⟨hn, fun x hx => List.mem_range.mpr (hh x hx)⟩ h
  ⟨h1, run_go.mpr (h2 0)⟩

/-- **After a full search without a result every order is refused**, within the limit on rows, and with any limit if no unknown was refused for its rows. -/
theorem seek_dead {u w l : Nat} (h : seek R pol .all limit links n hidden rows = (.dead u w, l)) (hw : limit' ≤ limit ∨ w = 0) (ho : order.Perm hidden) :
    ¬ ∃ r, run R limit' n order rows = .ok r := fun hr => search_dead rfl h hw ho (run_go.mp hr)

/-! ## The same cleaned rows -/

/-- The cleaned rows are the same ones. The original rows needn't be. -/
def Same (rows rows' : List Row) : Prop := ∀ r, r ∈ cleaner.clean rows ↔ r ∈ cleaner.clean rows'

theorem Same.symm (h : Same rows rows') : Same rows' rows := fun r => (h r).symm

theorem Same.perm (h : Same rows rows') : (cleaner.clean rows).Perm (cleaner.clean rows') := perm_of_mem (clean_nodup scaled_ordered _) (clean_nodup scaled_ordered _) h

/-- **An order comes to the end in both cases or in neither.** Step M78 has this if the divided rows are the same, before any is left out. -/
theorem goes_same (h : Same rows rows') : (∃ r, run cleaner limit n order rows = .ok r) ↔ ∃ r, run cleaner limit n order rows' = .ok r := by
  have key : ∀ {rows rows' : List Row}, Same rows rows' → (∃ r, run cleaner limit n order rows = .ok r) → ∃ r, run cleaner limit n order rows' = .ok r := fun h hr => by
    obtain ⟨r, hr⟩ := run_go.mp hr
    obtain ⟨r', hr', -⟩ := go_perm h.perm hr
    exact run_go.mpr ⟨r', hr'⟩
  exact ⟨key h, key h.symm⟩

/-- **A failure for the same cleaned rows**: with the same limit or a smaller one, and with any limit if no unknown was refused for its rows. -/
theorem seek_same {u w l : Nat} (h : seek cleaner pol .all limit links n hidden rows = (.dead u w, l)) (hs : Same rows rows') (hw : limit' ≤ limit ∨ w = 0) (ho : order.Perm hidden) :
    ¬ ∃ r, run cleaner limit' n order rows' = .ok r := fun hr => seek_dead h hw ho ((goes_same hs).mpr hr)

/-! ## One row more -/

/-- **A row more, after the cleaning.** Only the cleaned rows are compared with it. -/
def push (s : Row) (kept : List Row) : List Row :=
  let r := norm s
  if negative r || kept.any (beats · r) then kept else r :: kept.filter fun q => !beats r q

/-- **It is the cleaning of all rows**, so nothing else has to be stored. -/
theorem clean_push (s : Row) (rows : List Row) : cleaner.clean (s :: rows) = push s (cleaner.clean rows) := rfl

/-- The row changes nothing. -/
def idle (s : Row) (kept : List Row) : Bool := let r := norm s; negative r || kept.any (beats · r)

/-- **The test is exact.** -/
theorem push_idle {s : Row} {kept : List Row} : push s kept = kept ↔ idle s kept = true := by
  unfold push idle
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i hc; exact hc
    · rename_i hc
      have hm : norm s ∈ kept := h ▸ .head _
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hm, scaled_ordered.refl _⟩)
  · intro h; exact ite_eq_left h

/-- **The test and the new rows in one pass**: nothing if the row changes nothing. -/
def pushNew (s : Row) (kept : List Row) : Option (List Row) :=
  let r := norm s
  if negative r || kept.any (beats · r) then none else some (r :: kept.filter fun q => !beats r q)

theorem pushNew_push (s : Row) (kept : List Row) : push s kept = (pushNew s kept).getD kept := by
  unfold push pushNew
  dsimp only
  split <;> rfl

theorem pushNew_idle {s : Row} {kept : List Row} : pushNew s kept = none ↔ idle s kept = true := by
  unfold pushNew idle
  dsimp only
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨nofun, fun h' => absurd h' h⟩

/-- **After a row that changes nothing every search gives the same reply**, also a greedy one and one that ran out of links, if its limits are the same. -/
theorem seek_idle {s : Row} (h : idle s (cleaner.clean rows) = true) : seek cleaner pol t limit links n hidden (s :: rows) = seek cleaner pol t limit links n hidden rows := by
  unfold seek; rw [clean_push, push_idle.mpr h]

/-- The same, for a row that is added anywhere: then the order of the cleaned rows can differ, and the statement is about the driver. -/
theorem idle_same {s : Row} {as bs : List Row} (h : idle s (cleaner.clean (as ++ bs)) = true) : Same (as ++ bs) (as ++ s :: bs) := fun r => by
  rw [← push_idle.mpr h, ← clean_push]
  exact (M78Compare.cleaner_perm fun r => ((List.perm_middle (a := s) (l₁ := as) (l₂ := bs)).symm.map norm).mem_iff).mem_iff

/-! ## Looking a system up -/

/-- In step M78's order of rows. -/
def place (r : Row) : List Row → List Row
  | [] => [r]
  | s :: rows => if M78Compare.first r s then r :: s :: rows else s :: place r rows

/-- **The cleaned rows in a fixed order.** -/
def sorted : List Row → List Row
  | [] => []
  | r :: rows => place r (sorted rows)

def key (rows : List Row) : List Row := sorted (cleaner.clean rows)

theorem place_perm (r : Row) : ∀ rows : List Row, (place r rows).Perm (r :: rows)
  | [] => .refl _
  | s :: rows => by
    unfold place; split
    · exact .refl _
    · exact ((place_perm r rows).cons s).trans (.swap r s rows)

theorem sorted_perm : ∀ rows : List Row, (sorted rows).Perm rows
  | [] => .nil
  | r :: rows => (place_perm r _).trans ((sorted_perm rows).cons r)

def Before (r s : Row) : Prop := M78Compare.first r s = true

theorem place_sorted {r : Row} : ∀ {rows : List Row}, rows.Pairwise Before → (place r rows).Pairwise Before
  | [], _ => List.pairwise_cons.mpr ⟨nofun, .nil⟩
  | s :: rows, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    unfold place; split
    · rename_i hf
      exact .cons (List.forall_mem_cons.mpr ⟨hf, fun q hq => M78Compare.lex_trans hf (h1 q hq)⟩) h
    · rename_i hf
      refine .cons (fun q hq => ?_) (place_sorted h2)
      cases (place_perm r rows).mem_iff.mp hq with
      | head => exact (M78Compare.lex_total _ _).resolve_left hf
      | tail _ hq => exact h1 q hq

theorem sorted_sorted : ∀ rows : List Row, (sorted rows).Pairwise Before
  | [] => .nil
  | _ :: rows => place_sorted (sorted_sorted rows)

/-- Two lists in this order with the same members, as often. -/
theorem sorted_unique : ∀ {xs ys : List Row}, xs.Pairwise Before → ys.Pairwise Before → xs.Perm ys → xs = ys
  | [], _, _, _, h => (List.nil_perm.mp h).symm
  | x :: xs, [], _, _, h => nomatch h.length_eq
  | x :: xs, y :: ys, hx, hy, h => by
    have hx := List.pairwise_cons.mp hx
    have hy := List.pairwise_cons.mp hy
    have e : x = y := by
      rcases List.mem_cons.mp (h.mem_iff.mp (.head _)) with e | h1
      · exact e
      · rcases List.mem_cons.mp (h.mem_iff.mpr (.head _)) with e | h2
        · exact e.symm
        · exact M78Compare.first_antisymm (hx.1 y h2) (hy.1 x h1)
    subst e
    rw [sorted_unique hx.2 hy.2 h.cons_inv]

/-- **The key is exact**: two systems have the same one if and only if their cleaned rows are the same. -/
theorem key_iff : key rows = key rows' ↔ Same rows rows' := by
  constructor
  · intro h r
    rw [← (sorted_perm (cleaner.clean rows)).mem_iff, ← (sorted_perm (cleaner.clean rows')).mem_iff]
    unfold key at h; rw [h]
  · exact fun h => sorted_unique (sorted_sorted _) (sorted_sorted _) ((sorted_perm _).trans (h.perm.trans (sorted_perm _).symm))

/-! ## More rows, with a weaker cleaner -/

/-- Divide each row, and leave out what has the same coefficients as a stronger row. -/
def sameOnly : Cleaner := normal simple

theorem ceil_mono {a b : Int} {g : Nat} (hg : 0 < g) (h : a ≤ b) : M23Round.ceil a g ≤ M23Round.ceil b g := by
  unfold M23Round.ceil Diff.ceilDiv
  exact Int.neg_le_neg (Int.ediv_le_ediv (Int.natCast_pos.mpr hg) (Int.neg_le_neg h))

theorem Under.norm {as bs : List Row} (h : Under as bs) : Under (as.map M52Norm.norm) (bs.map M52Norm.norm) := fun r hr => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨s, hs, e, hl⟩ := h q hq
  refine ⟨_, List.mem_map_of_mem hs, ?_⟩
  unfold M52Norm.norm
  rw [e]
  split
  · exact ⟨e, hl⟩
  · rename_i h0; exact ⟨congrArg (List.map _) e, ceil_mono (Nat.pos_of_ne_zero h0) hl⟩

theorem same_fewer (hl : limit' ≤ limit) : ∀ {order names : List Nat} {after : Nat} {as bs : List Row}, Once as → Under as bs →
    (∃ r, go sameOnly limit' names order after bs = .ok r) → ∃ r, go sameOnly limit names order after as = .ok r
  | [], _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | x :: _, names, _, as, bs, ho, h, hr => by
    obtain ⟨hx, q, hq, hn, hr⟩ := go_cons.mp hr
    obtain ⟨hs, q0, q1, q2⟩ := split_parts hq
    obtain ⟨p, hp⟩ := split_small (rows := as) (i := names.idxOf x) 0 fun l hm => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨s, hs', e, -⟩ := h r hr
      exact e ▸ hs _ (List.mem_map.mpr ⟨s, hs', rfl⟩)
    obtain ⟨-, p0, p1, p2⟩ := split_parts hp
    have key : Under p.project q.project := Under.project (p0 ▸ q0 ▸ h.having _ _) (p1 ▸ q1 ▸ h.having _ _) (p2 ▸ q2 ▸ h.having _ _)
    refine go_cons.mpr ⟨hx, p, hp, Nat.le_trans ?_ (Nat.le_trans hn hl), same_fewer hl (simple_lefts _) (Under.norm key).clean hr⟩
    unfold leaves
    rw [p0, p1, p2, q0, q1, q2]
    exact Nat.add_le_add (Nat.add_le_add (h.having_length ho _ _) (h.having_length ho _ _)) (Nat.mul_le_mul (h.having_length ho _ _) (h.having_length ho _ _))

/-- **With this cleaner added rows don't help**: it is enough that each old row has a new one with the same coefficients that asks for as much. -/
theorem same_reuse {fewer more : List Row} (h : ¬ ∃ r, run sameOnly limit n order fewer = .ok r) (hm : Under fewer more) (hl : limit' ≤ limit) :
    ¬ ∃ r, run sameOnly limit' n order more = .ok r := fun hr =>
  h (run_go.mpr (same_fewer hl (simple_lefts _) (Under.norm hm).clean (run_go.mp hr)))

/-! ## More rows, with one hidden unknown -/

/-- Different members of `bs`: there are at most as many. -/
theorem subset_length {α : Type} : ∀ {as bs : List α}, as.Pairwise (· ≠ ·) → (∀ a ∈ as, a ∈ bs) → as.length ≤ bs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, bs, hn, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hn
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem (h a (.head _))
    have ih := subset_length (bs := xs ++ ys) h2 fun b hb => by
      rcases List.mem_append.mp (h b (.tail _ hb)) with hb' | hb'
      · exact List.mem_append_left _ hb'
      · cases hb' with
        | head => exact absurd rfl (h1 _ hb)
        | tail _ hb' => exact List.mem_append_right _ hb'
    rw [List.length_append] at ih ⊢
    rw [List.length_cons, List.length_cons]; omega

/-- **With one hidden unknown it is enough that all cleaned rows are still there.** There is only one elimination, and nothing is left out before its rows are counted. With two hidden
unknowns this is false (`M94Tests`). -/
theorem one_hidden {x : Nat} (hm : ∀ r ∈ cleaner.clean rows, r ∈ cleaner.clean rows') (hl : limit' ≤ limit) (h : ¬ ∃ r, run cleaner limit n [x] rows = .ok r) :
    ¬ ∃ r, run cleaner limit' n [x] rows' = .ok r := fun hr => by
  obtain ⟨hx, q, hq, hn, -⟩ := go_cons.mp (run_go.mp hr)
  obtain ⟨hs, q0, q1, q2⟩ := split_parts hq
  obtain ⟨p, hp⟩ := split_small (rows := cleaner.clean rows) (i := (List.range n).idxOf x) 0 fun l hl => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    exact hs _ (List.mem_map.mpr ⟨r, hm r hr, rfl⟩)
  obtain ⟨-, p0, p1, p2⟩ := split_parts hp
  refine h (run_go.mpr (go_cons.mpr ⟨hx, p, hp, Nat.le_trans ?_ (Nat.le_trans hn hl), _, rfl⟩))
  have key : ∀ c : Int, (having ((List.range n).idxOf x) c (cleaner.clean rows)).length ≤ (having ((List.range n).idxOf x) c (cleaner.clean rows')).length := fun c => by
    unfold M68Reuse.having
    rw [List.length_map, List.length_map]
    refine subset_length ((clean_nodup scaled_ordered _).sublist List.filter_sublist) fun r hr => ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
    exact List.mem_filter.mpr ⟨hm r h1, h2⟩
  unfold leaves
  rw [p0, p1, p2, q0, q1, q2]
  exact Nat.add_le_add (Nat.add_le_add (key 0) (key 1)) (Nat.mul_le_mul (key (-1)) (key 1))

/-! ## Every unknown is blocked -/

/-- Each hidden unknown has a coefficient other than 0, 1 and -1. -/
def blocked (n : Nat) (hidden : List Nat) (kept : List Row) : Bool :=
  hidden.all fun x => kept.any fun r => let c := cAt r.1 ((List.range n).idxOf x); !(decide (c = 0) || decide (c = -1) || decide (c = 1))

/-- **Then no order can begin**, with any cleaner and any limit. The test looks at the cleaned rows once, and needs no old failure. -/
theorem blocked_none (h0 : hidden ≠ []) (h : blocked n hidden (R.clean rows) = true) (ho : order.Perm hidden) : ¬ ∃ r, run R limit n order rows = .ok r := fun hr => by
  cases order with
  | nil => exact h0 (List.nil_perm.mp ho)
  | cons x order =>
    obtain ⟨-, p, hp, -⟩ := go_cons.mp (run_go.mp hr)
    obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h x (ho.mem_iff.mp (.head _)))
    dsimp only at hc
    rcases (split_parts hp).1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩) with e | e | e <;> rw [e] at hc <;> exact absurd hc (by decide)

/-! ## Contradictions -/

/-- **A system without a solution has none with more rows**, whatever they are. So this can be stored and used for every larger system. -/
theorem empty_more {y : List Nat} (h : ¬ Holds rows y) (hm : ∀ r ∈ rows, r ∈ rows') : ¬ Holds rows' y := fun hy => h fun r hr => hy r (hm r hr)

/-- **If a divided row can't hold, one such row is all that is left**, and no numbers satisfy the system. -/
theorem impossible_only {r : Row} (hr : r ∈ rows) (h : impossible (norm r) = true) :
    (∃ s, cleaner.clean rows = [s] ∧ impossible s = true) ∧ ∀ y, ¬ Holds rows y := by
  refine ⟨?_, fun y hy => M78Compare.impossible_ok h y ((M52Norm.norm_iff r y).mpr (hy r hr))⟩
  have alone : ∀ {s : Row}, impossible s = true → negative s = false := fun {s} hs => by
    refine Bool.eq_false_iff.mpr fun hn => ?_
    have h1 := (M42Thin.negative_iff.mp hn).2
    have h2 := (M78Compare.impossible_iff.mp hs).2
    omega
  obtain ⟨s, hs, hb⟩ := M78Compare.clean_covers scaled_ordered (norm r) (List.mem_map_of_mem hr) (alone h)
  have hi : impossible s = true := M78Compare.impossible_of_covers (M78Compare.beats_iff.mp hb).1 h
  have only : ∀ q ∈ cleaner.clean rows, impossible q = true := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := (mem_clean scaled_ordered).mp hq
    obtain ⟨h4, h5, h6⟩ := (mem_clean scaled_ordered).mp hs
    cases hq' : impossible q with
    | true => rfl
    | false =>
      have e := h3 s h4 h5 (M78Compare.beats_iff.mpr ⟨.inl hi, fun hc => by rw [M78Compare.impossible_of_covers hc hi] at hq'; cases hq'⟩)
      rw [← e, hi] at hq'; cases hq'
  have all : ∀ q ∈ cleaner.clean rows, q = s := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := (mem_clean scaled_ordered).mp hq
    obtain ⟨h4, h5, h6⟩ := (mem_clean scaled_ordered).mp hs
    rcases M78Compare.lex_total (M78Compare.rank s) (M78Compare.rank q) with hf | hf
    · exact (h3 s h4 h5 (M78Compare.beats_iff.mpr ⟨.inl hi, fun _ => hf⟩)).symm
    · exact h6 q h1 h2 (M78Compare.beats_iff.mpr ⟨.inl (only q hq), fun _ => hf⟩)
  have hn := clean_nodup scaled_ordered (rows.map norm)
  refine ⟨s, ?_, hi⟩
  change ∀ q ∈ scaled.clean (rows.map norm), q = s at all
  change s ∈ scaled.clean (rows.map norm) at hs
  show scaled.clean (rows.map norm) = [s]
  generalize scaled.clean (rows.map norm) = xs at hs hn all
  match xs with
  | [] => cases hs
  | [q] => rw [all q (.head _)]
  | q :: q' :: xs => exact absurd ((all q (.head _)).trans (all q' (.tail _ (.head _))).symm) ((List.pairwise_cons.mp hn).1 q' (.head _))

/-- **A contradiction that shows up after some links is one of the original rows.** The order needn't take all hidden unknowns out. -/
theorem impossible_out {r : M52Norm.Result R rows} (h : run R limit n order rows = .ok r) {s : Row} (hs : s ∈ r.out) (hi : impossible s = true) {z : List Nat} (hz : z.length = n) :
    ¬ Holds rows z := fun hy => by
  have hf := (M52Norm.go_spec (go_of_run h)).2.1
  rw [List.length_range] at hf
  exact M78Compare.impossible_ok hi _ (M52Norm.forget_holds r.chain hf hz ((R.ok _ _).mpr hy) s hs)

end Cleap.Bridge.M94Again
