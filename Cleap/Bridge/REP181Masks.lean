import Cleap.Bridge.REP73Absent
import Cleap.Bridge.REP169Table
import Cleap.Bridge.REP171Anchors

/-!
# Cleap.Bridge.REP181Masks: four different patterns of fields leave four fields that are everywhere (step REP181)

doc/TASK-LEAN-AFTER-1508.md; doc/NOTE-LEAN-1508-MASKS.md; doc/DESIGN.md D24, D33, Q22. Each word has a **mask**, the fields that are in
it. Four full masks, all different, give the masks of each view, and each question has an answer in each of the four slots. When do four
global rows fail to show the views?

* `mask`, `Masks`, `Marks`: the common wording of steps REP180 to REP184. Here they are premises; step REP180 is to prove them.
* `Right`: the answers of the four slots, for all questions at once. `right_of_marks` gets them from the marks, without choice.
* `Collapses`: without the field `g` two of the four masks are the same. `Fails`: two questions get two yes in one mask of a view as often
  as they shouldn't.
* **`fails_collapses`**: if two questions fail, each field that they aren't about collapses, also where another view sees the failure.
* **`rows_show`**: if no two questions fail, the four rows show the views.
* `forest`, `connected`, `profiles`: finite facts on three edges between four slots, by the kernel.
* **`four_masks`**: the rows show the views, or there is a `Tree`: three fields collapse, by three edges that connect the four slots. The
  other four are the fields of two order questions that have none in common. None of them varies.
* **`Tree.everywhere`, `Tree.faces`**: if each field is in some mask, these four are in every word, so their faces are tight. That is the
  premise of step REP94's `two_kinds`. **`Tree.sizes`**: the four masks have one of eight lists of sizes.
-/

namespace Cleap.Trace.Obs.FieldsEnv.FourMasks

open Minority (says Sees says_without)
open Anchors (few_rows share asks)
open Four (Parts Shows Everywhere)

variable {α : Type} [DecidableEq α]

/-! ## The shared wording -/

/-- The fields of a word, in the order of `xs`. So two words with the same fields have the same mask. -/
def mask (xs : List α) (w : List α) : List α := xs.filter fun x => decide (x ∈ w)

/-- **The masks of four slots**: what the words of each view have, is what the masks have without the field, as multisets. -/
structure Masks (P : α → List (List α)) (xs : List α) (ms : List (List α)) : Prop where
  four : ms.length = 4
  own : ∀ d ∈ ms, mask xs d = d
  shows : ∀ m ∈ xs, ((P m).map (mask xs)).Perm (ms.map (without m))

/-- **The marks of one question**: an answer in each slot, right in each view that sees the question. How often a full mask `d` is
marked is `rs.countP fun r => decide (r.1 = d) && r.2`. Masks that become equal in a view have their counts added. -/
structure Marks (P : α → List (List α)) (xs : List α) (ms : List (List α)) (q : α × α) (rs : List (List α × Bool)) : Prop where
  slots : (rs.map Prod.fst).Perm ms
  shows : ∀ m ∈ xs, Sees m q → ((P m).map fun w => (mask xs w, says q w)).Perm (rs.map fun r => (without m r.1, r.2))

/-! ## Lists with keys -/

section
variable {β γ κ δ Q : Type} [DecidableEq κ] {A : List β} {B : List γ} {k : β → κ} {k' : γ → κ}

/-- What two lists show together with a key, they show for each key. -/
theorem of_key {φ : β → δ} {ψ : γ → δ} (h : (A.map fun w => (k w, φ w)).Perm (B.map fun d => (k' d, ψ d))) (c : κ) :
    ((A.filter fun w => decide (k w = c)).map φ).Perm ((B.filter fun d => decide (k' d = c)).map ψ) := by
  have := (h.filter fun p => decide (p.1 = c)).map Prod.snd
  rw [List.filter_map, List.filter_map, List.map_map, List.map_map] at this
  exact this

/-- **What two lists show for each key, they show.** -/
theorem by_key {φ : β → δ} {ψ : γ → δ} : ∀ (n : Nat) {A : List β} {B : List γ}, A.length ≤ n → (A.map k).Perm (B.map k') →
    (∀ c ∈ B.map k', ((A.filter fun w => decide (k w = c)).map φ).Perm ((B.filter fun d => decide (k' d = c)).map ψ)) →
    (A.map φ).Perm (B.map ψ)
  | _, [], B, _, e, _ => by
    have := e.length_eq
    rw [List.length_map, List.length_map] at this
    rw [List.length_eq_zero_iff.mp this.symm]
    exact .refl _
  | 0, _ :: _, _, l, _, _ => absurd l (Nat.not_succ_le_zero _)
  | n + 1, w :: A, B, l, e, h => by
    have split {β : Type} (k : β → κ) (φ : β → δ) (A : List β) (c : κ) : (A.map φ).Perm
        ((A.filter fun w => decide (k w = c)).map φ ++ (A.filter fun w => !decide (k w = c)).map φ) := by
      rw [← List.map_append]; exact (List.filter_append_perm _ A).symm.map φ
    have mem : k w ∈ B.map k' := e.mem_iff.mp List.mem_cons_self
    refine (split k φ (w :: A) (k w)).trans (((h _ mem).append (by_key n ?_ ?_ fun c hc => ?_)).trans (split k' ψ B (k w)).symm)
    · rw [List.filter_cons, decide_eq_true rfl]
      exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_succ_le_succ l)
    · have := e.filter fun x => !decide (x = k w)
      rwa [List.filter_map, List.filter_map] at this
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hd, ne⟩ := List.mem_filter.mp hd
      have ne : k' d ≠ k w := of_decide_eq_false (Bool.not_eq_true' .. |>.mp ne)
      have drop {β : Type} (k : β → κ) (A : List β) {a : κ} (ne : k' d ≠ a) :
          (A.filter fun w => !decide (k w = a)).filter (fun w => decide (k w = k' d)) = A.filter fun w => decide (k w = k' d) := by
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases c : k x = k' d
        · rw [decide_eq_true c, decide_eq_false (c ▸ ne)]; rfl
        · rw [decide_eq_false c]; rfl
      rw [drop k _ ne, drop k' _ ne]
      exact h _ (List.mem_map_of_mem hd)

/-- **Where each key is there once, the answers to single questions give all of them together.** -/
theorem joint {f : β → Q → Bool} {g : γ → Q → Bool} {qs : List Q}
    (h : ∀ q ∈ qs, (A.map fun w => (k w, f w q)).Perm (B.map fun d => (k' d, g d q))) (hk : (A.map k).Perm (B.map k'))
    (inj : ∀ d ∈ B, ∀ e ∈ B, k' d = k' e → d = e) :
    (A.map fun w => (k w, qs.map (f w))).Perm (B.map fun d => (k' d, qs.map (g d))) := by
  let F (c : κ) : κ × List Bool := (c, match B.find? fun d => decide (k' d = c) with | none => [] | some d => qs.map (g d))
  have found {d : γ} (hd : d ∈ B) : F (k' d) = (k' d, qs.map (g d)) := by
    show (_, _) = _
    match e : B.find? fun e => decide (k' e = k' d) with
    | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp e d hd)
    | some e' =>
      have s := List.find?_some e
      have s := of_decide_eq_true s
      rw [inj e' (List.mem_of_find?_eq_some e) d hd s]
  have p := hk.map F
  rw [List.map_map, List.map_map] at p
  refine (List.Perm.of_eq (List.map_congr_left fun w hw => ?_)).trans (p.trans (.of_eq (List.map_congr_left fun d hd => found hd)))
  obtain ⟨d, hd, e⟩ := List.mem_map.mp (hk.mem_iff.mp (List.mem_map_of_mem hw))
  show _ = F (k w)
  rw [← e, found hd]
  refine congrArg _ (List.map_congr_left fun q hq => ?_)
  obtain ⟨d', hd', e'⟩ := List.mem_map.mp ((h q hq).mem_iff.mp (List.mem_map_of_mem hw))
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
  rw [← e₂, inj d' hd' d hd (e₁.trans e.symm)]

/-- Two yes in one key. -/
def both (k : β → κ) (f : β → Q → Bool) (A : List β) (c : κ) (q r : Q) : Nat :=
  A.countP fun w => decide (k w = c) && (f w q && f w r)

/-- Few rows of one key: single questions are enough for one row, and two questions for three. -/
theorem key_rows {f : β → Q → Bool} {g : γ → Q → Bool} {qs : List Q} {c : κ} (hk : (A.map k).Perm (B.map k'))
    (h : (∀ q ∈ qs, (A.map fun w => (k w, f w q)).Perm (B.map fun d => (k' d, g d q))) ∧ B.countP (fun d => decide (k' d = c)) < 2 ∨
      (∀ q ∈ qs, ∀ r ∈ qs, both k f A c q r = both k' g B c q r) ∧ B.countP (fun d => decide (k' d = c)) < 4) :
    ((A.filter fun w => decide (k w = c)).map fun w => qs.map (f w)).Perm
      ((B.filter fun d => decide (k' d = c)).map fun d => qs.map (g d)) := by
  have len : (A.filter fun w => decide (k w = c)).length = (B.filter fun d => decide (k' d = c)).length := by
    have := hk.countP_eq fun x => decide (x = c)
    rw [List.countP_map, List.countP_map] at this
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact this
  have nil {ρ : Type} (f : ρ → Q → Bool) (l : List ρ) : Anchors.yes f l [] = l.length := List.countP_eq_length.mpr fun _ _ => rfl
  rcases h with ⟨h, l⟩ | ⟨h, l⟩ <;> rw [List.countP_eq_length_filter, ← len] at l
  · refine few_rows f g qs 1 _ _ len l fun S hS hq => ?_
    match S, hS, hq with
    | [], _, _ => rw [nil, nil, len]
    | [q], _, hq =>
      have := (of_key (h q (hq q List.mem_cons_self)) c).countP_eq fun b => b && true
      rw [List.countP_map, List.countP_map] at this
      exact this
    | _ :: _ :: _, hS, _ => exact absurd hS (by simp only [List.length_cons]; omega)
  · refine few_rows f g qs 2 _ _ len l fun S hS hq => ?_
    have two {ρ : Type} (k : ρ → κ) (f : ρ → Q → Bool) (l : List ρ) (q r : Q) :
        Anchors.yes f (l.filter fun w => decide (k w = c)) [q, r] = both k f l c q r := by
      unfold Anchors.yes both
      rw [List.countP_filter]
      exact List.countP_congr fun x _ => by simp only [List.all_cons, List.all_nil, Bool.and_true]; rw [Bool.and_comm]
    match S, hS, hq with
    | [], _, _ => rw [nil, nil, len]
    | [q], _, hq =>
      have one {ρ : Type} (k : ρ → Q → Bool) (l : List ρ) : Anchors.yes k l [q] = Anchors.yes k l [q, q] :=
        List.countP_congr fun x _ => by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self]
      rw [one, one, two, two]
      exact h q (hq q List.mem_cons_self) q (hq q List.mem_cons_self)
    | [q, r], _, hq => rw [two, two]; exact h q (hq q List.mem_cons_self) r (hq r (.tail _ List.mem_cons_self))
    | _ :: _ :: _ :: _, hS, _ => exact absurd hS (by simp only [List.length_cons]; omega)

theorem both_of {f : β → Q → Bool} {g : γ → Q → Bool} {q r : Q} (h : (A.map fun w => (k w, [q, r].map (f w))).Perm
    (B.map fun d => (k' d, [q, r].map (g d)))) (c : κ) : both k f A c q r = both k' g B c q r := by
  have := h.countP_eq fun p => decide (p.1 = c) && (p.2.getD 0 false && p.2.getD 1 false)
  rw [List.countP_map, List.countP_map] at this
  exact this

end

/-! ## Masks -/

section
variable {P : α → List (List α)} {xs : List α} {ms : List (List α)} {m g : α} {q r : α × α} {a : List α → α × α → Bool}

theorem mask_without (w : List α) : mask xs (without g w) = without g (mask xs w) := by
  unfold mask
  show _ = List.filter _ (List.filter _ _)
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases c : x ∈ w
  · by_cases e : x = g
    · rw [decide_eq_true e, decide_eq_false fun h => (mem_without.mp h).2 e]; rfl
    · rw [decide_eq_false e, decide_eq_true c, decide_eq_true (mem_without.mpr ⟨c, e⟩)]; rfl
  · rw [decide_eq_false c, decide_eq_false fun h => c (mem_without.mp h).1, Bool.and_false]

theorem without_comm (d : List α) : without g (without m d) = without m (without g d) := by
  show List.filter _ (List.filter _ _) = List.filter _ (List.filter _ _)
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun x _ => Bool.and_comm ..

/-- Two masks that agree outside `g` are the same without it. -/
theorem same_without {d e : List α} (hd : mask xs d = d) (he : mask xs e = e) (h : ∀ x, x ≠ g → (x ∈ d ↔ x ∈ e)) :
    without g d = without g e := by
  rw [← hd, ← he, ← mask_without, ← mask_without]
  refine List.filter_congr fun x _ => decide_eq_decide.mpr ?_
  rw [mem_without, mem_without]
  exact ⟨fun ⟨a, n⟩ => ⟨(h x n).mp a, n⟩, fun ⟨a, n⟩ => ⟨(h x n).mpr a, n⟩⟩

theorem same_mask {d e : List α} (hd : mask xs d = d) (he : mask xs e = e) (h : ∀ x, x ∈ d ↔ x ∈ e) : d = e := by
  rw [← hd, ← he]; exact List.filter_congr fun x _ => decide_eq_decide.mpr (h x)

theorem agree_off {d e : List α} (h : without g d = without g e) {x : α} (n : x ≠ g) : x ∈ d ↔ x ∈ e :=
  ⟨fun a => (mem_without.mp (h ▸ mem_without.mpr ⟨a, n⟩)).1, fun a => (mem_without.mp (h ▸ mem_without.mpr ⟨a, n⟩)).1⟩

/-- **The answers of the four slots**, each question for itself, together with the masks. -/
def Right (P : α → List (List α)) (xs : List α) (ms : List (List α)) (a : List α → α × α → Bool) : Prop :=
  ∀ m ∈ xs, ∀ q, Sees m q → ((P m).map fun w => (mask xs w, says q w)).Perm (ms.map fun d => (without m d, a d q))

/-- **Without the field two different masks are the same.** -/
def Collapses (ms : List (List α)) (g : α) : Prop := ∃ d ∈ ms, ∃ e ∈ ms, d ≠ e ∧ without g d = without g e

instance : Decidable (Collapses ms g) := inferInstanceAs (Decidable (∃ _ ∈ _, ∃ _ ∈ _, _))

/-- **Two questions fail** in the mask `c` of the view `m`: the words say yes to both not as often as the slots do. -/
def Fails (P : α → List (List α)) (xs : List α) (ms : List (List α)) (a : List α → α × α → Bool) (m : α) (q r : α × α) (c : List α) :
    Prop := both (mask xs) (fun w q => says q w) (P m) c q r ≠ both (without m) a ms c q r

instance (c : List α) : Decidable (Fails P xs ms a m q r c) := inferInstanceAs (Decidable (_ ≠ _))

/-- Answers for finitely many questions at once. -/
theorem pick {β γ : Type} [DecidableEq β] [Inhabited γ] {R : β → γ → Prop} (h : ∀ q, ∃ c, R q c) :
    ∀ l : List β, ∃ f : β → γ, ∀ q ∈ l, R q (f q)
  | [] => ⟨fun _ => default, nofun⟩
  | b :: l => by
    obtain ⟨f, hf⟩ := pick h l
    obtain ⟨c, hc⟩ := h b
    refine ⟨fun q => if q = b then c else f q, fun q hq => ?_⟩
    show R q (if q = b then c else f q)
    by_cases e : q = b
    · rw [ite_eq_left e, e]; exact hc
    · rw [ite_eq_right e]; exact hf q ((List.mem_cons.mp hq).resolve_left e)

theorem fst_once {κ : Type} : ∀ {rs : List (κ × Bool)}, (rs.map Prod.fst).Nodup → ∀ {d : κ} {b c : Bool}, (d, b) ∈ rs → (d, c) ∈ rs → b = c
  | [], _, _, _, _, h, _ => nomatch h
  | r :: rs, n, d, b, c, h, h' => by
    obtain ⟨no, n⟩ := List.nodup_cons.mp n
    rcases List.mem_cons.mp h with e | h <;> rcases List.mem_cons.mp h' with e' | h'
    · exact (Prod.mk.inj (e.trans e'.symm)).2
    · exact (no (List.mem_map.mpr ⟨_, h', (congrArg Prod.fst e : d = r.1)⟩)).elim
    · exact (no (List.mem_map.mpr ⟨_, h, (congrArg Prod.fst e' : d = r.1)⟩)).elim
    · exact fst_once n h h'

/-- **The marks give the slots' answers**, if the masks are different. -/
theorem right_of_marks (hd : ms.Nodup) (all : ∀ x, x ∈ xs) (h : ∀ q, ∃ rs, Marks P xs ms q rs) : ∃ a, Right P xs ms a := by
  obtain ⟨f, hf⟩ := pick h (asks xs)
  refine ⟨fun d q => decide ((d, true) ∈ f q), fun m hm q sq => ?_⟩
  have M := hf q (List.mem_flatMap.mpr ⟨q.1, all _, List.mem_map_of_mem (all q.2)⟩)
  refine (M.shows m hm sq).trans ?_
  have p := M.slots.map fun d => (without m d, decide ((d, true) ∈ f q))
  rw [List.map_map] at p
  refine .trans (.of_eq (List.map_congr_left fun s hs => ?_)) p
  refine congrArg (Prod.mk _) ?_
  have n : ((f q).map Prod.fst).Nodup := M.slots.nodup_iff.mpr hd
  cases e : s.2 with
  | true => exact (decide_eq_true (show (s.1, true) ∈ f q from e ▸ hs)).symm
  | false => exact (decide_eq_false fun t => Bool.noConfusion ((fst_once n t (show (s.1, false) ∈ f q from e ▸ hs)))).symm

/-! ## Two questions that fail -/

/-- **If two questions fail, each field that they aren't about collapses.** -/
theorem fails_collapses (h : Parts 4 P xs) (M : Masks P xs ms) (hd : ms.Nodup) (R : Right P xs ms a) {c : List α} (hm : m ∈ xs) (mq : Sees m q)
    (mr : Sees m r) (bad : Fails P xs ms a m q r c) (hg : g ∈ xs) (gq : Sees g q) (gr : Sees g r) : Collapses ms g :=
  Decidable.byContradiction fun no => bad <| by
  have inj : ∀ d ∈ ms, ∀ e ∈ ms, without g d = without g e → d = e := fun d hd e he s =>
    Decidable.byContradiction fun ne => no ⟨d, hd, e, he, ne, s⟩
  have two {m : α} (mq : Sees m q) (mr : Sees m r) : ∀ p ∈ [q, r], Sees m p :=
    List.forall_mem_cons.mpr ⟨mq, List.forall_mem_singleton.mpr mr⟩
  have J := joint (f := fun w q => says q w) (g := a) (qs := [q, r]) (fun p hp => R g hg p (two gq gr p hp)) (M.shows g hg) inj
  by_cases e : m = g
  · subst e; exact both_of J c
  by_cases small : ms.countP (fun d => decide (without m d = c)) < 2
  · -- one slot: single questions are enough
    have := (key_rows (f := fun w q => says q w) (g := a) (qs := [q, r]) (M.shows m hm)
      (.inl ⟨fun p hp => R m hm p (two mq mr p hp), small⟩)).countP_eq fun l => l.getD 0 false && l.getD 1 false
    rw [List.countP_map, List.countP_map, List.countP_filter, List.countP_filter] at this
    unfold both
    refine .trans (List.countP_congr fun _ _ => ?_) (this.trans (List.countP_congr fun _ _ => ?_)) <;> rw [Bool.and_comm] <;> exact .rfl
  -- two slots, which differ in `m` only: no other slot is the same without `m` and `g`
  obtain ⟨d, hd', d', hd'', dc, dc', i, o⟩ : ∃ d ∈ ms, ∃ d' ∈ ms, without m d = c ∧ without m d' = c ∧ m ∈ d ∧ m ∉ d' := by
    match f : ms.filter (fun d => decide (without m d = c)) with
    | [] => rw [List.countP_eq_length_filter, f] at small; exact absurd (Nat.zero_lt_succ _) small
    | [_] => rw [List.countP_eq_length_filter, f] at small; exact absurd (Nat.lt_succ_self _) small
    | d :: d' :: l =>
      have mem {x} (hx : x ∈ d :: d' :: l) : x ∈ ms ∧ without m x = c :=
        have := List.mem_filter.mp (f ▸ hx : x ∈ ms.filter _)
        ⟨this.1, of_decide_eq_true this.2⟩
      have ne : d ≠ d' := fun e =>
        (List.nodup_cons.mp (f ▸ hd.sublist List.filter_sublist : (d :: d' :: l).Nodup)).1 (e ▸ List.mem_cons_self)
      obtain ⟨h₁, e₁⟩ := mem (.head _)
      obtain ⟨h₂, e₂⟩ := mem (.tail _ (.head _))
      have off : ¬ (m ∈ d ↔ m ∈ d') := fun s => ne (same_mask (M.own d h₁) (M.own d' h₂) fun x => by
        by_cases e : x = m
        · rw [e]; exact s
        · exact agree_off (e₁.trans e₂.symm) e)
      by_cases i : m ∈ d
      · exact ⟨d, h₁, d', h₂, e₁, e₂, i, fun j => off ⟨fun _ => j, fun _ => i⟩⟩
      · exact ⟨d', h₂, d, h₁, e₂, e₁, Decidable.byContradiction fun j => off ⟨fun a => (i a).elim, fun a => (j a).elim⟩, i⟩
  have wide : ∀ e ∈ ms, (without m e = c ↔ without g (without m e) = without g c) := fun e' he => by
    refine ⟨congrArg _, fun s => ?_⟩
    have to {t : List α} (ht : t ∈ ms) (tc : without m t = c) (st : m ∈ e' ↔ m ∈ t) : without m e' = c := by
      refine (congrArg _ (inj e' he t ht (same_without (M.own e' he) (M.own t ht) fun x n => ?_))).trans tc
      by_cases e : x = m
      · rw [e]; exact st
      · have a := agree_off (s.trans (congrArg _ tc.symm)) n
        rw [mem_without, mem_without] at a
        exact ⟨fun b => (a.mp ⟨b, e⟩).1, fun b => (a.mpr ⟨b, e⟩).1⟩
    by_cases j : m ∈ e'
    · exact to hd' dc ⟨fun _ => i, fun _ => j⟩
    · exact to hd'' dc' ⟨fun a => (j a).elim, fun a => (o a).elim⟩
  have T : ((P m).map fun w => (without g (mask xs w), [q, r].map fun p => says p w)).Perm
      (ms.map fun d => (without g (without m d), [q, r].map (a d))) := by
    have p₁ := (h.agree m hm g hg e).map fun w => (mask xs w, [q, r].map fun p => says p w)
    have p₂ := J.map fun s => (without m s.1, s.2)
    rw [List.map_map, List.map_map] at p₁ p₂
    refine .trans (.of_eq (List.map_congr_left fun w _ => ?_)) (p₁.trans (.trans (.of_eq (List.map_congr_left fun w _ => ?_))
      (p₂.trans (.of_eq (List.map_congr_left fun d _ => ?_)))))
    · exact Prod.ext (mask_without w).symm (List.map_congr_left fun p hp => (says_without (two gq gr p hp) w).symm)
    · exact Prod.ext (mask_without w) (List.map_congr_left fun p hp => says_without (two mq mr p hp) w)
    · exact Prod.ext (without_comm d) rfl
  refine .trans (List.countP_congr fun w hw => ?_) ((both_of (f := fun w q => says q w) (g := a) T (without g c)).trans
    (List.countP_congr fun d hd => ?_))
  · obtain ⟨d, hd, s⟩ := List.mem_map.mp ((M.shows m hm).mem_iff.mp (List.mem_map_of_mem hw))
    show (decide (mask xs w = c) && _) = true ↔ (decide (without g (mask xs w) = without g c) && _) = true
    rw [← s, decide_eq_decide.mpr (wide d hd)]
  · rw [decide_eq_decide.mpr (wide d hd)]

/-- At most two different masks are the same without a field. -/
theorem key_two (hd : ms.Nodup) (own : ∀ d ∈ ms, mask xs d = d) (c : List α) :
    ms.countP (fun d => decide (without m d = c)) ≤ 2 := by
  rw [List.countP_eq_length_filter]
  have mem {x} (hx : x ∈ ms.filter fun d => decide (without m d = c)) : x ∈ ms ∧ without m x = c :=
    ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
  have n : ((ms.filter fun d => decide (without m d = c)).map fun d => decide (m ∈ d)).Nodup := by
    refine List.pairwise_map.mpr ((hd.sublist List.filter_sublist).imp_of_mem fun {d e} hd he ne s => ne ?_)
    obtain ⟨h₁, e₁⟩ := mem hd
    obtain ⟨h₂, e₂⟩ := mem he
    refine same_mask (own _ h₁) (own _ h₂) fun x => ?_
    by_cases e : x = m
    · rw [e]; exact decide_eq_decide.mp s
    · exact agree_off (e₁.trans e₂.symm) e
  have := length_le_of_nodup n (xs := [true, false]) fun b _ => by cases b <;> decide
  rwa [List.length_map] at this

/-- **If no two questions fail, the four rows show the views.** -/
theorem rows_show (M : Masks P xs ms) (hd : ms.Nodup)
    (ok : ∀ m ∈ xs, ∀ q r, Sees m q → Sees m r → ∀ c ∈ ms.map (without m), ¬ Fails P xs ms a m q r c) :
    Shows P xs (ms.map a) := fun m hm qs sees => by
  unfold Four.Like
  rw [List.map_map]
  refine by_key (k := mask xs) (k' := without m) _ (Nat.le_refl _) (M.shows m hm) fun c hc => ?_
  exact key_rows (f := fun w q => says q w) (g := a) (M.shows m hm) (.inr ⟨fun q hq r hr => Decidable.byContradiction fun bad =>
    ok m hm q r (sees q hq) (sees r hr) c hc bad, Nat.lt_of_le_of_lt (key_two hd M.own c) (by decide)⟩)

end

/-! ## Three edges between four slots -/

/-- What the four slots say of a field. -/
abbrev Col := Bool × Bool × Bool × Bool

def Col.at (c : Col) : Nat → Bool
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2.1
  | _ => c.2.2.2

/-- The pairs of slots. -/
def edges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def cols : List Col := let b := [false, true]; b.flatMap fun x => b.flatMap fun y => b.flatMap fun z => b.map fun t => (x, y, z, t)

theorem mem_cols (c : Col) : c ∈ cols := by
  obtain ⟨a, b, c, d⟩ := c; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The two slots of an edge say the same. -/
def Same (e : Nat × Nat) (c : Col) : Prop := c.at e.1 = c.at e.2

instance (e : Nat × Nat) (c : Col) : Decidable (Same e c) := inferInstanceAs (Decidable (_ = _))

/-- **The edges connect the four slots**: what is the same along each of them is the same everywhere. With three edges this is a tree. -/
def Connects (e₁ e₂ e₃ : Nat × Nat) : Prop := ∀ c ∈ cols, Same e₁ c → Same e₂ c → Same e₃ c → ∀ i < 4, c.at i = c.at 0

/-- **Three edges with a field each connect the slots**: the field differs along its own edge, and along no other. -/
theorem forest : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, ∀ e₃ ∈ edges, (∃ c ∈ cols, ¬ Same e₁ c ∧ Same e₂ c ∧ Same e₃ c) →
    (∃ c ∈ cols, ¬ Same e₂ c ∧ Same e₁ c ∧ Same e₃ c) → (∃ c ∈ cols, ¬ Same e₃ c ∧ Same e₁ c ∧ Same e₂ c) → Connects e₁ e₂ e₃ := by
  unfold Connects; decide +kernel

/-- What is the same everywhere is the same along each edge. -/
theorem flat : ∀ e ∈ edges, ∀ c ∈ cols, (∀ i < 4, c.at i = c.at 0) → Same e c := by decide +kernel

/-- Numbers in order. -/
def put (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: l => bif Nat.ble n m then n :: m :: l else m :: put n l

def ordered (l : List Nat) : List Nat := l.foldr put []

/-- **The eight lists of sizes** of the note. -/
def profiles : List (List Nat) :=
  [[4, 5, 5, 5], [4, 5, 5, 6], [4, 5, 6, 6], [4, 5, 6, 7], [5, 5, 6, 6], [5, 5, 6, 7], [5, 6, 6, 7], [6, 6, 6, 7]]

/-- The size of a mask with four more fields. -/
def size (c₁ c₂ c₃ : Col) (i : Nat) : Nat := (c₁.at i).toNat + ((c₂.at i).toNat + ((c₃.at i).toNat + 4))

/-- **Three edges with a field each allow these sizes only.** -/
theorem eight : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, ∀ e₃ ∈ edges, ∀ c₁ ∈ cols, (¬ Same e₁ c₁ ∧ Same e₂ c₁ ∧ Same e₃ c₁) →
    ∀ c₂ ∈ cols, (¬ Same e₂ c₂ ∧ Same e₁ c₂ ∧ Same e₃ c₂) → ∀ c₃ ∈ cols, (¬ Same e₃ c₃ ∧ Same e₁ c₃ ∧ Same e₂ c₃) →
      ordered ((List.range 4).map (size c₁ c₂ c₃)) ∈ profiles := by decide +kernel

/-! ## The tree -/

section
variable {P : α → List (List α)} {xs : List α} {ms : List (List α)} {m g : α} {q r : α × α} {a : List α → α × α → Bool}

/-- The mask of a slot. -/
def slot (ms : List (List α)) (i : Nat) : List α := ms.getD i []

/-- In which slots a field is. -/
def col (ms : List (List α)) (x : α) : Col :=
  (decide (x ∈ slot ms 0), decide (x ∈ slot ms 1), decide (x ∈ slot ms 2), decide (x ∈ slot ms 3))

/-- **The field is the label of the edge**: the two masks are different, and without the field they are the same. -/
def Joins (ms : List (List α)) (g : α) (e : Nat × Nat) : Prop :=
  slot ms e.1 ≠ slot ms e.2 ∧ without g (slot ms e.1) = without g (slot ms e.2)

/-- **What is left if four different masks don't give four rows**: three fields `g₁`, `g₂`, `g₃` are the labels of three edges that
connect the slots, and two questions about the four other fields fail. -/
structure Tree (P : α → List (List α)) (xs : List α) (ms : List (List α)) (a : List α → α × α → Bool) (g₁ g₂ g₃ : α) (q r : α × α) :
    Prop where
  fields : xs.Perm [g₁, g₂, g₃, q.1, q.2, r.1, r.2]
  joined : ∃ e₁ ∈ edges, ∃ e₂ ∈ edges, ∃ e₃ ∈ edges, (Joins ms g₁ e₁ ∧ Joins ms g₂ e₂ ∧ Joins ms g₃ e₃) ∧ Connects e₁ e₂ e₃
  fail : ∃ m ∈ xs, ∃ c, (Sees m q ∧ Sees m r) ∧ Fails P xs ms a m q r c
  constant : ∀ x ∈ [q.1, q.2, r.1, r.2], ∀ d ∈ ms, ∀ e ∈ ms, x ∈ d → x ∈ e

theorem col_at (ms : List (List α)) (x : α) : ∀ {i : Nat}, i < 4 → (col ms x).at i = decide (x ∈ slot ms i)
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left ..))

theorem edges_lt : ∀ e ∈ edges, e.1 < 4 ∧ e.2 < 4 := by decide

omit [DecidableEq α] in
theorem slot_mem (h₄ : ms.length = 4) {i : Nat} (hi : i < 4) : slot ms i ∈ ms := by
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h₄ ▸ hi)]
  exact List.getElem_mem _

omit [DecidableEq α] in
theorem slot_of (h₄ : ms.length = 4) {d : List α} (hd : d ∈ ms) : ∃ i < 4, slot ms i = d := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hd
  refine ⟨i, h₄ ▸ hi, ?_⟩
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact e

/-- An edge between two slots, in one of the two directions. -/
theorem edge_of (i : Nat) (hi : i < 4) (j : Nat) (hj : j < 4) (ne : i ≠ j) : (i, j) ∈ edges ∨ (j, i) ∈ edges :=
  have h : ∀ i ∈ List.range 4, ∀ j ∈ List.range 4, i ≠ j → (i, j) ∈ edges ∨ (j, i) ∈ edges := by decide
  h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) ne

/-- **A field that collapses is the label of an edge.** -/
theorem Collapses.joins (h₄ : ms.length = 4) (h : Collapses ms g) : ∃ e ∈ edges, Joins ms g e := by
  obtain ⟨d, hd, e, he, ne, s⟩ := h
  obtain ⟨i, hi, rfl⟩ := slot_of h₄ hd
  obtain ⟨j, hj, rfl⟩ := slot_of h₄ he
  rcases edge_of i hi j hj fun e => ne (e ▸ rfl) with h | h
  · exact ⟨_, h, ne, s⟩
  · exact ⟨_, h, ne.symm, s.symm⟩

theorem Joins.other {e : Nat × Nat} (he : e ∈ edges) (h : Joins ms g e) {x : α} (n : x ≠ g) : Same e (col ms x) := by
  unfold Same
  rw [col_at _ _ (edges_lt e he).1, col_at _ _ (edges_lt e he).2]
  exact decide_eq_decide.mpr (agree_off h.2 n)

theorem Joins.own (h₄ : ms.length = 4) (own : ∀ d ∈ ms, mask xs d = d) {e : Nat × Nat} (he : e ∈ edges) (h : Joins ms g e) :
    ¬ Same e (col ms g) := fun s => by
  have l := edges_lt e he
  unfold Same at s
  rw [col_at _ _ l.1, col_at _ _ l.2] at s
  refine h.1 (same_mask (own _ (slot_mem h₄ l.1)) (own _ (slot_mem h₄ l.2)) fun x => ?_)
  by_cases c : x = g
  · rw [c]; exact decide_eq_decide.mp s
  · exact agree_off h.2 c

/-- Three edges with different labels connect the slots. -/
theorem joined (h₄ : ms.length = 4) (own : ∀ d ∈ ms, mask xs d = d) {g₁ g₂ g₃ : α} (n₁ : g₁ ≠ g₂) (n₂ : g₁ ≠ g₃) (n₃ : g₂ ≠ g₃)
    {e₁ e₂ e₃ : Nat × Nat} (h₁ : e₁ ∈ edges) (h₂ : e₂ ∈ edges) (h₃ : e₃ ∈ edges) (j₁ : Joins ms g₁ e₁) (j₂ : Joins ms g₂ e₂)
    (j₃ : Joins ms g₃ e₃) : Connects e₁ e₂ e₃ :=
  forest e₁ h₁ e₂ h₂ e₃ h₃ ⟨_, mem_cols (col ms g₁), j₁.own h₄ own h₁, j₂.other h₂ n₁, j₃.other h₃ n₂⟩
    ⟨_, mem_cols (col ms g₂), j₂.own h₄ own h₂, j₁.other h₁ n₁.symm, j₃.other h₃ n₃⟩
    ⟨_, mem_cols (col ms g₃), j₃.own h₄ own h₃, j₁.other h₁ n₂.symm, j₂.other h₂ n₃.symm⟩

/-- **Two questions that fail leave a tree.** -/
theorem tree_of_fails (h : Parts 4 P xs) (hx : xs.Nodup) (h₇ : xs.length = 7) (M : Masks P xs ms) (hd : ms.Nodup)
    (R : Right P xs ms a) {c : List α} (hm : m ∈ xs) (mq : Sees m q) (mr : Sees m r) (bad : Fails P xs ms a m q r c) :
    ∃ g₁ g₂ g₃, Tree P xs ms a g₁ g₂ g₃ q r := by
  let p (g : α) : Bool := decide (Sees g q ∧ Sees g r)
  have split := List.filter_append_perm p xs
  have sum := split.length_eq
  rw [List.length_append, h₇] at sum
  have on : ∀ x ∈ xs.filter (fun x => !p x), x ∈ [q.1, q.2, r.1, r.2] := fun x hx => by
    have no : ¬ (Sees x q ∧ Sees x r) := of_decide_eq_false (Bool.not_eq_true' .. |>.mp (List.mem_filter.mp hx).2)
    refine Decidable.byContradiction fun out => no ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    exact ⟨⟨out.1, out.2.1⟩, out.2.2.1, out.2.2.2⟩
  have nd : (xs.filter fun x => !p x).Nodup := hx.sublist List.filter_sublist
  have four := length_le_of_nodup nd on
  have four : (xs.filter fun x => !p x).length ≤ 4 := four
  have col {g : α} (hg : g ∈ xs.filter p) : ∃ e ∈ edges, Joins ms g e :=
    have ⟨hg, s⟩ := List.mem_filter.mp hg
    (fails_collapses h M hd R hm mq mr bad hg (of_decide_eq_true s).1 (of_decide_eq_true s).2).joins M.four
  have out : (xs.filter p).Nodup := hx.sublist List.filter_sublist
  match f : xs.filter p with
  | [] | [_] | [_, _] => rw [f] at sum; exfalso; simp only [List.length_cons, List.length_nil] at sum; omega
  | g₁ :: g₂ :: g₃ :: rest =>
    rw [f] at out col split sum
    have o₁ := List.nodup_cons.mp out
    have o₂ := List.nodup_cons.mp o₁.2
    have o₃ := List.nodup_cons.mp o₂.2
    have n₁ : g₁ ≠ g₂ := fun e => o₁.1 (e ▸ .head _)
    have n₂ : g₁ ≠ g₃ := fun e => o₁.1 (e ▸ .tail _ (.head _))
    have n₃ : g₂ ≠ g₃ := fun e => o₂.1 (e ▸ .head _)
    obtain ⟨e₁, h₁, j₁⟩ := col (.head _)
    obtain ⟨e₂, h₂, j₂⟩ := col (.tail _ (.head _))
    obtain ⟨e₃, h₃, j₃⟩ := col (.tail _ (.tail _ (.head _)))
    have C := joined M.four M.own n₁ n₂ n₃ h₁ h₂ h₃ j₁ j₂ j₃
    have still {x : α} (x₁ : x ≠ g₁) (x₂ : x ≠ g₂) (x₃ : x ≠ g₃) := C _ (mem_cols (FourMasks.col ms x)) (j₁.other h₁ x₁) (j₂.other h₂ x₂)
      (j₃.other h₃ x₃)
    match rest with
    | g₄ :: _ =>
      -- a fourth label would be constant
      obtain ⟨e₄, h₄, j₄⟩ := col (.tail _ (.tail _ (.tail _ (.head _))))
      exact (j₄.own M.four M.own h₄ (flat e₄ h₄ _ (mem_cols _) (still (fun e => o₁.1 (e ▸ .tail _ (.tail _ (.head _))))
        (fun e => o₂.1 (e ▸ .tail _ (.head _))) fun e => o₃.1 (e ▸ .head _)))).elim
    | [] =>
      have len : [q.1, q.2, r.1, r.2].length ≤ (xs.filter fun x => !p x).length := by
        simp only [List.length_cons, List.length_nil] at sum ⊢; omega
      have rest := Gap.all_of nd on len
      refine ⟨g₁, g₂, g₃, split.symm.trans (rest.symm.append_left [g₁, g₂, g₃]), ⟨e₁, h₁, e₂, h₂, e₃, h₃, ⟨j₁, j₂, j₃⟩, C⟩,
        ⟨m, hm, c, ⟨mq, mr⟩, bad⟩, fun x hx d hd e he xd => ?_⟩
      have s := of_decide_eq_false (Bool.not_eq_true' .. |>.mp (List.mem_filter.mp (rest.mem_iff.mp hx)).2)
      have ne {g : α} (hg : g ∈ [g₁, g₂, g₃]) : x ≠ g := fun e => s (e ▸ of_decide_eq_true (List.mem_filter.mp (f ▸ hg : g ∈ xs.filter p)).2)
      have t := still (ne (.head _)) (ne (.tail _ (.head _))) (ne (.tail _ (.tail _ (.head _))))
      obtain ⟨i, hi, rfl⟩ := slot_of M.four hd
      obtain ⟨j, hj, rfl⟩ := slot_of M.four he
      have u := (t i hi).trans (t j hj).symm
      rw [col_at _ _ hi, col_at _ _ hj] at u
      exact (decide_eq_decide.mp u).mp xd

/-- **Four different masks**: the four rows show the views, or there is a tree. -/
theorem four_masks (h : Parts 4 P xs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (M : Masks P xs ms) (hd : ms.Nodup)
    (K : ∀ q, ∃ rs, Marks P xs ms q rs) :
    (∃ rows, Shows P xs rows) ∨ ∃ a, Right P xs ms a ∧ ∃ g₁ g₂ g₃ q r, Tree P xs ms a g₁ g₂ g₃ q r := by
  obtain ⟨a, R⟩ := right_of_marks hd all K
  have ask (q : α × α) : q ∈ asks xs := List.mem_flatMap.mpr ⟨q.1, all _, List.mem_map_of_mem (all q.2)⟩
  by_cases B : ∃ m ∈ xs, ∃ q ∈ asks xs, ∃ r ∈ asks xs, (Sees m q ∧ Sees m r) ∧ ∃ c ∈ ms.map (without m), Fails P xs ms a m q r c
  · obtain ⟨m, hm, q, _, r, _, ⟨mq, mr⟩, c, _, bad⟩ := B
    obtain ⟨g₁, g₂, g₃, T⟩ := tree_of_fails h hx h₇ M hd R hm mq mr bad
    exact .inr ⟨a, R, g₁, g₂, g₃, q, r, T⟩
  · exact .inl ⟨_, rows_show M hd fun m hm q r mq mr c hc bad => B ⟨m, hm, q, ask q, r, ask r, ⟨mq, mr⟩, c, hc, bad⟩⟩

variable {g₁ g₂ g₃ : α}

/-- **The four fields are in every mask**, if each field is in some. -/
theorem Tree.full (T : Tree P xs ms a g₁ g₂ g₃ q r) (some : ∀ x ∈ xs, ∃ d ∈ ms, x ∈ d) :
    ∀ x ∈ [q.1, q.2, r.1, r.2], ∀ d ∈ ms, x ∈ d := fun x hx d hd => by
  obtain ⟨e, he, xe⟩ := some x (T.fields.mem_iff.mpr (List.mem_append_right [g₁, g₂, g₃] hx))
  exact T.constant x hx e he d hd xe

/-- **So they are in every word** where they can be. -/
theorem Tree.everywhere (M : Masks P xs ms) (T : Tree P xs ms a g₁ g₂ g₃ q r) (some : ∀ x ∈ xs, ∃ d ∈ ms, x ∈ d) :
    ∀ x ∈ [q.1, q.2, r.1, r.2], Everywhere P xs x := fun x hx m hm ne w hw => by
  obtain ⟨d, hd, e⟩ := List.mem_map.mp ((M.shows m hm).mem_iff.mp (List.mem_map_of_mem hw))
  have : x ∈ mask xs w := e ▸ mem_without.mpr ⟨T.full some x hx d hd, ne.symm⟩
  exact of_decide_eq_true (List.mem_filter.mp this).2

theorem Tree.nodup (T : Tree P xs ms a g₁ g₂ g₃ q r) (hx : xs.Nodup) : [q.1, q.2, r.1, r.2].Nodup :=
  (T.fields.nodup_iff.mp hx).sublist (List.sublist_append_right [g₁, g₂, g₃] _)

/-- **Their four faces are tight**, for a table with four tails too many. This is the premise of step REP94's `two_kinds`. -/
theorem Tree.faces {ws : List (List α)} (W : Rest.More 4 ws xs) (hx : xs.Nodup) (h₃ : 3 ≤ xs.length) (M : Masks (Extra.spare ws xs) xs ms)
    (T : Tree (Extra.spare ws xs) xs ms a g₁ g₂ g₃ q r) (some : ∀ x ∈ xs, ∃ d ∈ ms, x ∈ d) :
    ∀ x ∈ [q.1, q.2, r.1, r.2], Tight (keep (without x xs) ws) (without x xs) := fun x hm =>
  Four.present_tight W hx h₃ (T.fields.mem_iff.mpr (List.mem_append_right [g₁, g₂, g₃] hm)) (T.everywhere M some x hm)

/-- **The sizes of the four masks**, in order, are one of eight lists. -/
theorem Tree.sizes (hx : xs.Nodup) (M : Masks P xs ms) (T : Tree P xs ms a g₁ g₂ g₃ q r) (some : ∀ x ∈ xs, ∃ d ∈ ms, x ∈ d) :
    ordered (ms.map List.length) ∈ profiles := by
  obtain ⟨e₁, h₁, e₂, h₂, e₃, h₃, ⟨j₁, j₂, j₃⟩, _⟩ := T.joined
  have n := List.nodup_cons.mp (T.fields.nodup_iff.mp hx)
  have n' := List.nodup_cons.mp n.2
  have n₁ : g₁ ≠ g₂ := fun e => n.1 (e ▸ .head _)
  have n₂ : g₁ ≠ g₃ := fun e => n.1 (e ▸ .tail _ (.head _))
  have n₃ : g₂ ≠ g₃ := fun e => n'.1 (e ▸ .head _)
  have E := eight e₁ h₁ e₂ h₂ e₃ h₃ _ (mem_cols (col ms g₁)) ⟨j₁.own M.four M.own h₁, j₂.other h₂ n₁, j₃.other h₃ n₂⟩
    _ (mem_cols (col ms g₂)) ⟨j₂.own M.four M.own h₂, j₁.other h₁ n₁.symm, j₃.other h₃ n₃⟩
    _ (mem_cols (col ms g₃)) ⟨j₃.own M.four M.own h₃, j₁.other h₁ n₂.symm, j₂.other h₂ n₃.symm⟩
  have one {i : Nat} (hi : i < 4) : (slot ms i).length = size (col ms g₁) (col ms g₂) (col ms g₃) i := by
    have hd := slot_mem M.four hi
    have full := fun x hx => T.full some x hx _ hd
    have e := T.fields.countP_eq fun x => decide (x ∈ slot ms i)
    rw [List.countP_eq_length_filter, show xs.filter (fun x => decide (x ∈ slot ms i)) = slot ms i from M.own _ hd] at e
    unfold size
    rw [e, col_at _ _ hi, col_at _ _ hi, col_at _ _ hi]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true (full _ (.head _)), decide_eq_true (full _ (.tail _ (.head _))),
      decide_eq_true (full _ (.tail _ (.tail _ (.head _)))), decide_eq_true (full _ (.tail _ (.tail _ (.tail _ (.head _))))), ite_true]
    cases decide (g₁ ∈ slot ms i) <;> cases decide (g₂ ∈ slot ms i) <;> cases decide (g₃ ∈ slot ms i) <;> rfl
  match ms, M.four with
  | [d₀, d₁, d₂, d₃], _ =>
    have := one (i := 0) (by decide)
    have := one (i := 1) (by decide)
    have := one (i := 2) (by decide)
    have := one (i := 3) (by decide)
    refine (congrArg (ordered · ∈ profiles) ?_).mpr E
    show [d₀.length, d₁.length, d₂.length, d₃.length] = [_, _, _, _]
    congr 1
    congr 1
    congr 1
    congr 1

end

end Cleap.Trace.Obs.FieldsEnv.FourMasks
