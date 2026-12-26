import Cleap.Bridge.M43Order

/-!
# Cleap.Bridge.M68Reuse: when a failed search for an order also settles more rows (step M68, an experiment)

doc/TASK-LEAN-AFTER-726.md M68; doc/reports/REPORT-M68.md. Step M43 looks for an order in which step M35 can take the hidden unknowns out. Here: **if it tried
every order and none comes to the end, then none does after rows are added**, for the same unknowns and the same limit on rows or a smaller one.

* `Goes`: whether step M35 comes to the end depends on the coefficients only (`go_goes`). The constants of the rows make no difference.
* `Within`: some of the rows of a list, in any order, each as often as it is there at most. `Within.link`: one elimination keeps this. It is the step of the proof.
* `goes_fewer`: what comes to the end with more rows does with fewer. `find_reuse`: the statement for a failed search. `find_again`: a new search finds nothing.
* `Clear`, `find_reuse_any`: if no unknown was refused for the number of rows, **which rows there are is enough**, however often, and for every limit.

**A failure says nothing about the solutions**, neither here nor in step M43. No cache is made, and no rule and no table reads this module.
-/

namespace Cleap.Bridge.M68Reuse

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain
open Cleap.Bridge.M43Order

/-! ## Coefficients are enough -/

/-- The coefficients of each row. -/
def lefts (rows : List Row) : List (List Int) := rows.map (·.1)

/-- Those with `c` for the unknown at `i`, without it. -/
def part (i : Nat) (c : Int) (ls : List (List Int)) : List (List Int) := (ls.filter fun l => decide (cAt l i = c)).map (without i)

/-- One elimination, on coefficients. -/
def link (i : Nat) (ls : List (List Int)) : List (List Int) := part i 0 ls ++ part i 1 ls ++ (part i (-1) ls).flatMap fun l => (part i 1 ls).map (plus l)

/-- What step M29 supports. -/
def Small (i : Nat) (ls : List (List Int)) : Prop := ∀ l ∈ ls, cAt l i = 0 ∨ cAt l i = -1 ∨ cAt l i = 1

/-- The rows with the coefficient `c` for the unknown at `i`, without it. -/
def having (i : Nat) (c : Int) (rows : List Row) : List Row := (rows.filter fun r => decide (cAt r.1 i = c)).map fun r => (without i r.1, r.2)

theorem having_cons (i : Nat) (c : Int) (r : Row) (rows : List Row) :
    having i c (r :: rows) = if cAt r.1 i = c then (without i r.1, r.2) :: having i c rows else having i c rows := by
  unfold having
  rw [List.filter_cons]
  by_cases h : cAt r.1 i = c
  · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by rw [decide_eq_false h]; exact Bool.false_ne_true)]

theorem having_lefts (i : Nat) (c : Int) : ∀ rows : List Row, lefts (having i c rows) = part i c (lefts rows) := fun rows => by
  unfold lefts having part
  rw [List.filter_map, List.map_map, List.map_map]; rfl

/-- **The parts of step M29, as filters**, and it refuses only a coefficient. -/
theorem split_parts {i : Nat} : ∀ {rows : List Row} {j : Nat} {p : Parts}, split i j rows = .ok p →
    Small i (lefts rows) ∧ p.free = having i 0 rows ∧ p.lowers = having i (-1) rows ∧ p.uppers = having i 1 rows
  | [], _, _, h => by cases h; exact ⟨nofun, rfl, rfl, rfl⟩
  | r :: rows, j, p, h => by
    show Small i (r.1 :: lefts rows) ∧ _
    rw [having_cons, having_cons, having_cons]
    unfold split at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨h1, h2, h3, h4⟩ := split_parts hq
      rw [hc, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
      exact ⟨List.forall_mem_cons.mpr ⟨.inl hc, h1⟩, congrArg (_ :: ·) h2, h3, h4⟩
    · split at h
      · rename_i hc
        obtain ⟨q, hq, rfl⟩ := map_ok h
        obtain ⟨h1, h2, h3, h4⟩ := split_parts hq
        rw [hc, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
        exact ⟨List.forall_mem_cons.mpr ⟨.inr (.inl hc), h1⟩, h2, congrArg (_ :: ·) h3, h4⟩
      · split at h
        · rename_i hc
          obtain ⟨q, hq, rfl⟩ := map_ok h
          obtain ⟨h1, h2, h3, h4⟩ := split_parts hq
          rw [hc, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
          exact ⟨List.forall_mem_cons.mpr ⟨.inr (.inr hc), h1⟩, h2, h3, congrArg (_ :: ·) h4⟩
        · cases h

theorem split_lefts {i j : Nat} {rows : List Row} {p : Parts} (h : split i j rows = .ok p) :
    Small i (lefts rows) ∧ lefts p.free = part i 0 (lefts rows) ∧ lefts p.lowers = part i (-1) (lefts rows) ∧ lefts p.uppers = part i 1 (lefts rows) := by
  obtain ⟨h1, h2, h3, h4⟩ := split_parts h
  rw [h2, h3, h4]; exact ⟨h1, having_lefts .., having_lefts .., having_lefts ..⟩

theorem split_small {i : Nat} : ∀ {rows : List Row} (j : Nat), Small i (lefts rows) → ∃ p, split i j rows = .ok p
  | [], _, _ => ⟨_, rfl⟩
  | r :: rows, j, h => by
    obtain ⟨p, hp⟩ := split_small (j + 1) fun l hl => h l (.tail _ hl)
    unfold split
    dsimp only
    rw [hp]
    by_cases h0 : cAt r.1 i = 0
    · rw [ite_eq_left h0]; exact ⟨_, rfl⟩
    · by_cases h1 : cAt r.1 i = -1
      · rw [ite_eq_right h0, ite_eq_left h1]; exact ⟨_, rfl⟩
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left (((h r.1 (.head _)).resolve_left h0).resolve_left h1)]; exact ⟨_, rfl⟩

theorem project_lefts {p : Parts} : lefts p.project = lefts p.free ++ lefts p.uppers ++ (lefts p.lowers).flatMap fun l => (lefts p.uppers).map (plus l) := by
  unfold lefts Parts.project
  rw [List.map_append, List.map_append, List.map_flatMap, List.flatMap_map]
  congr 1
  refine congrArg (List.flatMap · p.lowers) (funext fun l => ?_)
  rw [List.map_map, List.map_map]; rfl

theorem split_link {i j : Nat} {rows : List Row} {p : Parts} (h : split i j rows = .ok p) :
    lefts p.project = link i (lefts rows) ∧ leaves p = (link i (lefts rows)).length := by
  obtain ⟨-, h2, h3, h4⟩ := split_lefts h
  have e : lefts p.project = link i (lefts rows) := by rw [project_lefts, h2, h3, h4]; rfl
  exact ⟨e, by rw [← e, ← project_length]; exact (List.length_map ..).symm⟩

/-- **The end is reached**, in a statement about coefficients alone. -/
def Goes (limit : Nat) : (names order : List Nat) → List (List Int) → Prop
  | _, [], _ => True
  | names, x :: order, ls => x ∈ names ∧ Small (names.idxOf x) ls ∧ (link (names.idxOf x) ls).length ≤ limit ∧ Goes limit (names.erase x) order (link (names.idxOf x) ls)

/-- **Step M35's driver comes to the end exactly if that holds.** So the constants make no difference. -/
theorem go_goes {limit : Nat} : ∀ {order names : List Nat} {after : Nat} {rows : List Row},
    (∃ r, go limit names order after rows = .ok r) ↔ Goes limit names order (lefts rows)
  | [], _, _, _ => ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
  | x :: order, names, after, rows => by
    rw [go_cons]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨p, hp, hl, hr⟩
      obtain ⟨h1, h2⟩ := split_link hp
      exact ⟨(split_lefts hp).1, h2 ▸ hl, h1 ▸ go_goes.mp hr⟩
    · rintro ⟨hs, hl, hr⟩
      obtain ⟨p, hp⟩ := split_small 0 hs
      obtain ⟨h1, h2⟩ := split_link hp
      exact ⟨p, hp, h2.symm ▸ hl, go_goes.mpr (h1.symm ▸ hr)⟩

/-! ## Fewer rows -/

/-- **`as` is a part of `bs`**: some of its members, in another order perhaps, and each as often as in `bs` at most. -/
def Within {α : Type} (as bs : List α) : Prop := ∃ cs : List α, as.Perm cs ∧ cs.Sublist bs

namespace Within

variable {α β : Type} {as bs : List α}

theorem refl (as : List α) : Within as as := ⟨as, .refl _, .refl _⟩
theorem of_perm (h : as.Perm bs) : Within as bs := ⟨bs, h, .refl _⟩
theorem of_sublist (h : as.Sublist bs) : Within as bs := ⟨as, .refl _, h⟩
theorem length_le (h : Within as bs) : as.length ≤ bs.length := let ⟨_, h1, h2⟩ := h; h1.length_eq ▸ h2.length_le
theorem subset (h : Within as bs) : ∀ a ∈ as, a ∈ bs := fun _ ha => let ⟨_, h1, h2⟩ := h; h2.subset (h1.mem_iff.mp ha)
theorem map (f : α → β) (h : Within as bs) : Within (as.map f) (bs.map f) := let ⟨_, h1, h2⟩ := h; ⟨_, h1.map f, h2.map f⟩
/-- A row more, wherever it is. -/
theorem insert (a : α) (as bs : List α) : Within (as ++ bs) (as ++ a :: bs) := of_sublist ((List.Sublist.refl as).append (.cons a (.refl bs)))

end Within

theorem part_sublist {i : Nat} {c : Int} {as bs : List (List Int)} (h : as.Sublist bs) : (part i c as).Sublist (part i c bs) := (h.filter _).map _
theorem part_perm {i : Nat} {c : Int} {as bs : List (List Int)} (h : as.Perm bs) : (part i c as).Perm (part i c bs) := (h.filter _).map _

theorem sums_sublist {us vs : List (List Int)} (hu : us.Sublist vs) : ∀ {ks ls : List (List Int)}, ks.Sublist ls →
    (ks.flatMap fun l => us.map (plus l)).Sublist (ls.flatMap fun l => vs.map (plus l))
  | _, _, .slnil => .slnil
  | _, _, .cons l h => by rw [List.flatMap_cons]; exact (sums_sublist hu h).trans (List.sublist_append_right ..)
  | _, _, .cons_cons l h => by rw [List.flatMap_cons, List.flatMap_cons]; exact (hu.map _).append (sums_sublist hu h)

theorem sums_perm_left (us : List (List Int)) {ks ls : List (List Int)} (h : ks.Perm ls) :
    (ks.flatMap fun l => us.map (plus l)).Perm (ls.flatMap fun l => us.map (plus l)) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sums_perm_right {us vs : List (List Int)} (h : us.Perm vs) : ∀ ls : List (List Int),
    (ls.flatMap fun l => us.map (plus l)).Perm (ls.flatMap fun l => vs.map (plus l))
  | [] => .nil
  | l :: ls => by rw [List.flatMap_cons, List.flatMap_cons]; exact (h.map _).append (sums_perm_right h ls)

/-- **One elimination keeps a part a part.** The sums of two rows are those of the smaller list and perhaps more. -/
theorem Within.link {as bs : List (List Int)} (h : Within as bs) (i : Nat) : Within (link i as) (link i bs) := by
  obtain ⟨cs, h1, h2⟩ := h
  refine ⟨M68Reuse.link i cs, ?_, ?_⟩
  · exact ((part_perm h1).append (part_perm h1)).append ((sums_perm_left _ (part_perm h1)).trans (sums_perm_right (part_perm h1) _))
  · exact ((part_sublist h2).append (part_sublist h2)).append (sums_sublist (part_sublist h2) (part_sublist h2))

/-- **What comes to the end with more rows does with fewer**, with the same order and at least the same limit. -/
theorem goes_fewer {limit limit' : Nat} (hl : limit' ≤ limit) : ∀ {order names : List Nat} {as bs : List (List Int)}, Within as bs →
    Goes limit' names order bs → Goes limit names order as
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, _, h, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, fun l hm => h2 l (h.subset l hm), Nat.le_trans (h.link _).length_le (Nat.le_trans h3 hl), goes_fewer hl (h.link _) h4⟩

/-! ## Without the number of rows -/

/-- Coefficients alone: no unknown on the way has another one than 0, 1 and -1. -/
def Clear : (names order : List Nat) → List (List Int) → Prop
  | _, [], _ => True
  | names, x :: order, ls => x ∈ names ∧ Small (names.idxOf x) ls ∧ Clear (names.erase x) order (link (names.idxOf x) ls)

theorem Goes.more {limit limit' : Nat} (hl : limit ≤ limit') {order names : List Nat} {ls : List (List Int)} (h : Goes limit names order ls) :
    Goes limit' names order ls := goes_fewer hl (.refl _) h

/-- **It is step M35 with some limit.** -/
theorem clear_iff : ∀ {order names : List Nat} {ls : List (List Int)}, Clear names order ls ↔ ∃ limit, Goes limit names order ls
  | [], _, _ => ⟨fun _ => ⟨0, trivial⟩, fun _ => trivial⟩
  | _ :: _, _, _ => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨m, hm⟩ := clear_iff.mp h3
      exact ⟨_, h1, h2, Nat.le_max_left _ m, hm.more (Nat.le_max_right _ m)⟩
    · rintro ⟨m, h1, h2, -, h4⟩; exact ⟨h1, h2, clear_iff.mpr ⟨m, h4⟩⟩

theorem mem_part {i : Nat} {c : Int} {ls : List (List Int)} {s : List Int} : s ∈ part i c ls ↔ ∃ l ∈ ls, cAt l i = c ∧ without i l = s := by
  unfold part
  rw [List.mem_map]
  exact exists_congr fun l => by rw [List.mem_filter, decide_eq_true_iff, and_assoc]

theorem mem_link {i : Nat} {ls : List (List Int)} {s : List Int} :
    s ∈ link i ls ↔ (s ∈ part i 0 ls ∨ s ∈ part i 1 ls) ∨ ∃ l ∈ part i (-1) ls, ∃ u ∈ part i 1 ls, plus l u = s := by
  unfold link
  rw [List.mem_append, List.mem_append, List.mem_flatMap]
  exact or_congr_right (exists_congr fun l => and_congr_right fun _ => List.mem_map)

theorem link_subset {i : Nat} {as bs : List (List Int)} (h : ∀ l ∈ as, l ∈ bs) : ∀ s ∈ link i as, s ∈ link i bs := fun s hs => by
  have hp : ∀ {c : Int} {t : List Int}, t ∈ part i c as → t ∈ part i c bs := fun ht => by
    obtain ⟨l, hl, e⟩ := mem_part.mp ht; exact mem_part.mpr ⟨l, h l hl, e⟩
  refine mem_link.mpr ((mem_link.mp hs).imp (.imp hp hp) ?_)
  rintro ⟨l, hl, u, hu, e⟩; exact ⟨l, hp hl, u, hp hu, e⟩

/-- **Here only which rows there are matters**, and not how often each is there. -/
theorem clear_subset : ∀ {order names : List Nat} {as bs : List (List Int)}, (∀ l ∈ as, l ∈ bs) → Clear names order bs → Clear names order as
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, _, h, ⟨h1, h2, h3⟩ => ⟨h1, fun l hm => h2 l (h l hm), clear_subset (link_subset h) h3⟩

/-! ## Failures -/

variable {pol pol' : Policy} {t' : Reach} {limit limit' links links' n u w l : Nat} {hidden hidden' order : List Nat} {fewer more : List Row}

/-- **A full search without a result settles every list with more rows**: step M35 refuses every order of the same unknowns, with the same limit or a smaller one. The
coefficients of the old rows have to be a part of those of the new ones. Their constants may have changed. -/
theorem find_reuse (h : find pol .all limit links n hidden fewer = (.exhausted u w, l)) (hm : Within (lefts fewer) (lefts more)) (hl : limit' ≤ limit)
    (hp : order.Perm hidden) : ¬ ∃ r, run limit' n order more = .ok r := fun hr =>
  find_exhausted h (.inl (Nat.le_refl _)) hp (go_goes.mpr (goes_fewer hl hm (go_goes.mp hr)))

/-- **If no unknown was refused for the number of rows, for every limit**, and then a row may be there less often than before. -/
theorem find_reuse_any (h : find pol .all limit links n hidden fewer = (.exhausted u 0, l)) (hm : ∀ s ∈ lefts fewer, s ∈ lefts more) (hp : order.Perm hidden) :
    ¬ ∃ r, run limit' n order more = .ok r := fun hr => by
  obtain ⟨m, hm⟩ := clear_iff.mp (clear_subset hm (clear_iff.mpr ⟨_, go_goes.mp hr⟩))
  exact find_exhausted h (.inr rfl) hp (go_goes.mpr hm)

/-- **So another search finds no order**, whatever its policy, its reach, its limit on links and the way the unknowns are listed. -/
theorem find_again (hno : ∀ order : List Nat, order.Perm hidden → ¬ ∃ r, run limit' n order more = .ok r) (hh : hidden'.Perm hidden)
    {xs : List Nat} {perm : xs.Perm hidden'} {r : Result more} {ok : run limit' n xs more = .ok r} :
    (find pol' t' limit' links' n hidden' more).1 ≠ .chain xs perm r ok := fun _ => hno xs (perm.trans hh) ⟨r, ok⟩

end Cleap.Bridge.M68Reuse
