import Cleap.Bridge.REP100Two
import Cleap.Bridge.REP93Support
import Cleap.Bridge.REP95Reduce

/-!
# Cleap.Bridge.REP109Rest: what two extra lists have to do with each other (step REP109)

doc/TASK-LEAN-AFTER-1033.md; doc/REVIEW-LEAN-AFTER-1033.md; doc/DESIGN.md D24, D33, Q22. A table with two tails too many has
two extra lists `p` and `q` (step REP100). No tail can be left out, so `p` is absent, and `q` is absent too or empty.

* **`lone`**: without a field that `q` has and `p` hasn't, the whole tails that are left are a table with one tail too many
  in the sense of step REP74, and `p` is the one that is absent. So what is known of one absent tail holds for `p`.
* `common`, **`common_tight`**: each field of both gives a tight face. `common_room`: long lists have many common
  fields.
* `same_fields`: when each field of `q` that isn't in `p` would make `p` longer than it is.
* **`Residue`**: the cases that are left, as one statement. **`residue`**: a table with two tails too many is one of
  them, or one of its tails can be left out. What is known of one absent tail (`four`) and of tight faces (`tight`) are premises here.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

open Cleap.Trace.Obs.FieldsEnv.Extra (OneMore)

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-! ## Without a field of only one list -/

/-- **One absent list alone**: leave out the tails with a field `x` that only `q` has. -/
theorem lone (S : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) (ho : [] ∈ ws) (hp : ∀ y ∈ p, y ∈ xs)
    (hq : ∀ y ∈ q, y ∈ xs) (a : p ∉ ws) {x : α} (hx : x ∈ q) (no : x ∉ p) :
    FieldsEnv.Surplus (keep (without x xs) ws) p (without x xs) := by
  obtain ⟨O, e⟩ := (faces S hn h₅ ho hp hq (hq x hx)).2.2.1 no hx
  have h₄ : 4 ≤ (without x xs).length := by have := without_length hn (hq x hx); omega
  have := O.surplus (hn.sublist List.filter_sublist) h₄ (mem_keep.mpr ⟨ho, nofun⟩)
    (e.symm ▸ fun h => a (mem_keep.mp h).1)
  rwa [e] at this

/-- The two lists can change places. -/
theorem Surplus.swap (S : Surplus ws xs [p, q]) : Surplus ws xs [q, p] :=
  ⟨S.nodup, S.over, fun m hm => (S.all m hm).trans ((List.Perm.swap ..).append_right _)⟩

/-! ## Common fields -/

/-- The fields that both lists have. -/
def common (p q : List α) : List α := p.filter fun x => decide (x ∈ q)

theorem mem_common {x : α} : x ∈ common p q ↔ x ∈ p ∧ x ∈ q := by
  rw [common, List.mem_filter, decide_eq_true_iff]

/-- **Each common field gives a tight face.** -/
theorem common_tight (S : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) (ho : [] ∈ ws)
    (hp : ∀ y ∈ p, y ∈ xs) (hq : ∀ y ∈ q, y ∈ xs) : ∀ m ∈ common p q, Tight (keep (without m xs) ws) (without m xs) :=
  fun m hm => by
    obtain ⟨h₁, h₂⟩ := mem_common.mp hm
    refine (face_tight S hn ho (fun r hr => ?_) (by have := without_length hn (hp m h₁); omega)).mpr fun r hr => ?_ <;>
      rcases List.mem_cons.mp hr with e | hr
    · exact e ▸ hp
    · exact List.mem_singleton.mp hr ▸ hq
    · exact e ▸ h₁
    · exact List.mem_singleton.mp hr ▸ h₂

omit [DecidableEq α] in
theorem split_length (f : α → Bool) : ∀ l : List α, (l.filter f).length + (l.filter fun x => !f x).length = l.length
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons, List.filter_cons, List.length_cons, ← split_length f l]
    cases f x
    · exact (Nat.add_assoc ..).symm
    · exact Nat.add_right_comm ..

/-- Two long lists have many common fields. -/
theorem common_room (hp : p.Nodup) (hq : q.Nodup) (op : ∀ y ∈ p, y ∈ xs) (oq : ∀ y ∈ q, y ∈ xs) :
    p.length + q.length ≤ xs.length + (common p q).length := by
  have h := split_length (fun x => decide (x ∈ q)) p
  have only {x : α} (hx : x ∈ p.filter fun x => !decide (x ∈ q)) : x ∈ p ∧ x ∉ q :=
    ⟨(List.mem_filter.mp hx).1, fun a => by
      have := (List.mem_filter.mp hx).2
      rw [decide_eq_true a] at this; cases this⟩
  have := length_le_of_nodup (xs := xs) (List.nodup_append.mpr ⟨hp.sublist (List.filter_sublist (p := fun x => !decide (x ∈ q))),
    hq, fun x hx y hy e => (only hx).2 (e ▸ hy)⟩) fun x hx => (List.mem_append.mp hx).elim (fun h => op x (only h).1) (oq x)
  rw [List.length_append] at this
  unfold common
  omega

/-- A list that has all fields of a longer or equal one has just these. -/
theorem same_fields (hq : q.Nodup) (h : ∀ x ∈ q, x ∈ p) (hl : p.length ≤ q.length) (x : α) :
    x ∈ p ↔ x ∈ q :=
  ⟨fun hx => Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hq⟩) fun y hy => (List.mem_cons.mp hy).elim (· ▸ hx) (h y)
    rw [List.length_cons] at this
    exact Nat.not_succ_le_self _ (Nat.le_trans this hl), h x⟩

/-! ## What is left -/

/-- **The cases that are left.** The tails are different, two lists account for the surplus, and `p` is absent.
* `one`: `q` is empty, and `p` has two fields or more.
* `three`: `q` is absent too, and both have the same three fields.
* `long`: `q` is absent too, both have four fields or more, and at most four are common. -/
inductive Case (ws : List (List α)) (p q : List α) : Prop
  | one (empty : q = []) (two : 2 ≤ p.length)
  | three (absent : q ∉ ws) (hp : p.length = 3) (hq : q.length = 3) (same : ∀ x, x ∈ p ↔ x ∈ q)
  | long (absent : q ∉ ws) (hp : 4 ≤ p.length) (hq : 4 ≤ q.length) (few : (common p q).length ≤ 4)

structure Residue (ws : List (List α)) (xs p q : List α) : Prop where
  table : TwoMore ws xs
  distinct : ws.Nodup
  surplus : Surplus ws xs [p, q]
  hp : p.Nodup ∧ ∀ x ∈ p, x ∈ xs
  hq : q.Nodup ∧ ∀ x ∈ q, x ∈ xs
  absent : p ∉ ws
  case : Case ws p q

/-- The empty tail is there. -/
theorem Residue.empty (h : Residue ws xs p q) : [] ∈ ws := h.table.passes.1

/-- One list is empty: the other has two fields or more. -/
theorem empty_two (S : Surplus ws xs [p, []]) (hn : xs.Nodup) (hd : ws.Nodup) (h₁ : xs ≠ []) (hp : ∀ x ∈ p, x ∈ xs)
    (a : p ∉ ws) : 2 ≤ p.length := by
  obtain ⟨_, ho, one⟩ := Support.Glued.empty_once (rs := [p, []]) S.all hn hd S.nodup h₁
    (List.mem_cons_of_mem _ List.mem_cons_self)
  match p, a, hp, one with
  | [], a, _, _ => exact absurd ho a
  | [x], _, hp, one => exact absurd List.mem_cons_self (one x (hp x List.mem_cons_self))
  | _ :: _ :: _, _, _, _ => exact Nat.le_add_left ..

/-- **The reduction.** Without any field, one absent tail has four fields or more (`four`), and at most four faces are tight
(`tight`). Then a table with two tails too many has a tail that can be left out, or is one of the cases above. -/
theorem residue (T : TwoMore ws xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length)
    (four : ∀ x ∈ xs, ∀ (vs : List (List α)) (w : List α), w.Nodup → (∀ y ∈ w, y ∈ without x xs) →
      FieldsEnv.Surplus vs w (without x xs) → 4 ≤ w.length)
    (tight : ∀ ms : List α, ms.Nodup → (∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) → ms.length ≤ 4) :
    (∃ v ∈ ws, OneMore (ws.erase v) xs) ∨ ∃ p q, Residue ws xs p q := by
  have h₅ : 5 ≤ xs.length := Nat.le_trans (by decide) h₇
  have ho : [] ∈ ws := T.passes.1
  obtain ⟨S, hp, hq⟩ := T.surplus hn h₇
  revert S hp hq
  generalize (extras ws xs).1 = p
  generalize (extras ws xs).2 = q
  intro S hp hq
  have h₁ : xs ≠ [] := fun e => by rw [e] at h₅; cases h₅
  rcases T.cases S hn h₅ with ⟨v, hv, _, O⟩ | ⟨_, hd, h | h | h⟩
  · exact .inl ⟨v, hv, O⟩
  · obtain ⟨ap, aq, np, nq⟩ := h
    have he : [] ∉ [p, q] := fun h => (List.mem_cons.mp h).elim (fun e => np e.symm) fun h =>
      nq (List.mem_singleton.mp h).symm
    have lp : 3 ≤ p.length := Support.Glued.long (rs := [p, q]) S.all hn hd S.nodup ho he List.mem_cons_self hp.1 hp.2 ap
    have lq : 3 ≤ q.length := Support.Glued.long (rs := [p, q]) S.all hn hd S.nodup ho he
      (List.mem_cons_of_mem _ List.mem_cons_self) hq.1 hq.2 aq
    have fp : ∀ x ∈ q, x ∉ p → 4 ≤ p.length := fun x hx no =>
      four x (hq.2 x hx) _ p hp.1 (fun y hy => mem_without.mpr ⟨hp.2 y hy, fun e => no (e ▸ hy)⟩)
        (lone S hn h₅ ho hp.2 hq.2 ap hx no)
    have fq : ∀ x ∈ p, x ∉ q → 4 ≤ q.length := fun x hx no =>
      four x (hp.2 x hx) _ q hq.1 (fun y hy => mem_without.mpr ⟨hq.2 y hy, fun e => no (e ▸ hy)⟩)
        (lone S.swap hn h₅ ho hq.2 hp.2 aq hx no)
    have few := tight (common p q) (hp.1.sublist List.filter_sublist)
      (common_tight S hn (Nat.le_trans (by decide) h₅) ho hp.2 hq.2)
    refine .inr ⟨p, q, T, hd, S, hp, hq, ap, ?_⟩
    by_cases e : p.length = 3
    · have sub : ∀ x ∈ q, x ∈ p := fun x hx => Decidable.byContradiction fun no => by have := fp x hx no; omega
      have same := same_fields hq.1 sub (e ▸ lq)
      refine .three aq e (Nat.le_antisymm (e ▸ length_le_of_nodup hq.1 sub) lq) same
    by_cases e' : q.length = 3
    · have sub : ∀ x ∈ p, x ∈ q := fun x hx => Decidable.byContradiction fun no => by have := fq x hx no; omega
      exact absurd (Nat.le_antisymm (e' ▸ length_le_of_nodup hp.1 sub) lp) e
    · exact .long aq (Nat.lt_of_le_of_ne lp (Ne.symm e)) (Nat.lt_of_le_of_ne lq (Ne.symm e')) few
  · obtain ⟨rfl, aq, _⟩ := h
    exact .inr ⟨q, [], T, hd, S.swap, hq, hp, aq, .one rfl (empty_two S.swap hn hd h₁ hq.2 aq)⟩
  · obtain ⟨rfl, ap, _⟩ := h
    exact .inr ⟨p, [], T, hd, S, hp, hq, ap, .one rfl (empty_two S hn hd h₁ hp.2 ap)⟩

end Cleap.Trace.Obs.FieldsEnv.Rest
