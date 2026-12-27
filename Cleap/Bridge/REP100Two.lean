import Cleap.Bridge.REP81Pairs
import Cleap.Bridge.REP82Pairs
import Cleap.Bridge.REP84Faces

/-!
# Cleap.Bridge.REP100Two: two tails too many are two lists (step REP100)

doc/TASK-LEAN-AFTER-976.md; doc/NOTE-TWO-SURPLUS-WORDS.md; doc/DESIGN.md D24, D33, Q22. This joins three steps. REP81 has
what is left over without each field, REP82 makes two lists from that, and REP84 says what these two mean for fewer fields
and for tails that are left out. Here all of it is about any table that meets the condition of step REP46 with two tails
more than the least number.

* `clean_twoMore`: the tails may be any lists. Cleaned, they have no repetitions and only the fields.
* **`TwoMore.surplus`**: with seven fields or more, two lists `extras` account for the whole surplus, for each field and with
  their multiplicity. **`surplus_unique`**: with five fields or more no other two do, but for their order.
* `twice_extra`: a tail that is there twice is one of the two.
* **`settled_iff`**: no tail can be left out exactly if none is there twice and each of the two is absent, or is the empty tail.
  They can't both be the empty tail.
* **`TwoMore.cases`**: so there are three cases. One tail can go, or both lists are absent, or one is the empty tail and the
  other is absent.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

open Cleap.Trace.Obs.FieldsEnv.Extra (OneMore clean clean_without clean_self mem_clean spare spare_perm spare_length
  compatible mem_targets targets_nodup take_out stays mem_erase_twice)
open Cleap.Trace.Obs.FieldsEnv.TwoExtra (both Same₂ same₂_iff_perm Parts₂ glue₂ glue₂_fits glue₂_nodup pair_unique)

variable {α : Type} [DecidableEq α]

/-- **A table with two tails more than the least number.** -/
structure TwoMore (ws : List (List α)) (xs : List α) : Prop where
  passes : Passes ws (wanted xs) xs
  size : ws.length = low xs.length + 2
  nodup : ∀ w ∈ ws, w.Nodup
  over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs

variable {ws : List (List α)} {xs : List α}

/-- A table with two lists as its surplus is one, if it has the empty tail. -/
theorem Surplus.twoMore {p q : List α} (S : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (ho : [] ∈ ws) :
    TwoMore ws xs := ⟨(S.passes_iff hn h₂).mpr ho, S.size hn h₂, S.nodup, S.over⟩

/-- **Any tails will do**: cleaned, they meet the condition too, and there are as many. -/
theorem clean_twoMore (h : Passes ws (wanted xs) xs) (hl : ws.length = low xs.length + 2) :
    TwoMore (ws.map (clean xs)) xs where
  passes := by
    refine ⟨List.mem_map.mpr ⟨[], h.1, rfl⟩, fun m hm t ht => ?_⟩
    have ht' := (List.mem_filter.mp ht).1
    obtain ⟨⟨w, hw, e⟩, hh⟩ := h.2 m hm t ht
    refine ⟨⟨clean xs w, List.mem_map_of_mem hw, ?_⟩, fun hmt => ?_⟩
    · rw [clean_without, e, ← clean_without, clean_self (nodup_of_mem_seqs ht') (of_mem_seqs ht')]
    · obtain ⟨v, hv, hmv⟩ := hh hmt
      exact ⟨clean xs v, List.mem_map_of_mem hv, mem_clean.mpr ⟨hmv, hm⟩⟩
  size := (List.length_map _).trans hl
  nodup w hw := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact fresh_nodup _ _
  over w hw x hx := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact (mem_clean.mp hx).2

/-! ## The two lists -/

/-- The first two of a list, if there are two. -/
def pair {β : Type} (d : β) : List β → β × β
  | [p, q] => (p, q)
  | _ => (d, d)

/-- **The two extra lists**, computed from what is left over without each field. -/
def extras (ws : List (List α)) (xs : List α) : List α × List α := glue₂ (fun m => pair [] (spare ws xs m)) xs

/-- Two lists are left over for each field. -/
theorem TwoMore.spare_eq (h : TwoMore ws xs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) {m : α} (hm : m ∈ xs) :
    spare ws xs m = [(pair [] (spare ws xs m)).1, (pair [] (spare ws xs m)).2] := by
  obtain ⟨p, q, e⟩ := Extra.two hn h₂ h.passes h.size hm
  rw [e]; rfl

/-- They are tails without the field, so they have no repetitions and only the other fields. -/
theorem TwoMore.spare_word (h : TwoMore ws xs) (hn : xs.Nodup) {m : α} (hm : m ∈ xs) {u : List α}
    (hu : u ∈ spare ws xs m) : u.Nodup ∧ ∀ x ∈ u, x ∈ xs ∧ x ≠ m := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((spare_perm hn h.passes hm).mem_iff.mpr (List.mem_append_right _ hu))
  exact ⟨(h.nodup w hw).sublist List.filter_sublist,
    fun x hx => ⟨h.over w hw x (mem_without.mp hx).1, (mem_without.mp hx).2⟩⟩

/-- **They agree**, so step REP82 can make two lists from them. -/
theorem TwoMore.parts (h : TwoMore ws xs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) :
    Parts₂ (fun m => pair [] (spare ws xs m)) xs := by
  have mem {m : α} (hm : m ∈ xs) : (pair [] (spare ws xs m)).1 ∈ spare ws xs m ∧ (pair [] (spare ws xs m)).2 ∈ spare ws xs m := by
    have e := h.spare_eq hn h₂ hm
    exact ⟨e.symm ▸ List.mem_cons_self, e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩
  refine ⟨fun m hm => ⟨(h.spare_word hn hm (mem hm).1).1, (h.spare_word hn hm (mem hm).2).1⟩, fun m hm x hx => ?_,
    fun i hi j hj ne => same₂_iff_perm.mpr ?_⟩
  · exact hx.elim ((h.spare_word hn hm (mem hm).1).2 x) ((h.spare_word hn hm (mem hm).2).2 x)
  · have := compatible hn h.passes hi hj ne.symm
    rw [h.spare_eq hn h₂ hi, h.spare_eq hn h₂ hj] at this
    exact this

/-- **Two lists account for the whole surplus**, with seven fields or more. Nobody says that they are in the table. -/
theorem TwoMore.surplus (h : TwoMore ws xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) :
    Surplus ws xs [(extras ws xs).1, (extras ws xs).2] ∧
      ((extras ws xs).1.Nodup ∧ ∀ x ∈ (extras ws xs).1, x ∈ xs) ∧ (extras ws xs).2.Nodup ∧ ∀ x ∈ (extras ws xs).2, x ∈ xs := by
  have h₂ := Nat.le_trans (by decide : 2 ≤ 7) h₇
  have hp := h.parts hn h₂
  refine ⟨⟨h.nodup, h.over, fun m hm => ?_⟩, glue₂_nodup hn h₇ hp⟩
  have fit : [without m (extras ws xs).1, without m (extras ws xs).2].Perm (spare ws xs m) :=
    (h.spare_eq hn h₂ hm).symm ▸ same₂_iff_perm.mp (glue₂_fits hn h₇ hp m hm)
  exact ((spare_perm hn h.passes hm).trans List.perm_append_comm).trans (fit.symm.append_right _)

/-- **No other two lists do**, with five fields or more. Their order is free. -/
theorem surplus_unique {p q p' q' : List α} (h : Surplus ws xs [p, q]) (h' : Surplus ws xs [p', q']) (hn : xs.Nodup)
    (h₅ : 5 ≤ xs.length) : [p, q].Perm [p', q'] :=
  same₂_iff_perm.mp (pair_unique hn h₅ fun m hm => same₂_iff_perm.mpr
    ((List.perm_append_right_iff _).mp ((h.all m hm).symm.trans (h'.all m hm))))

/-! ## What can be left out -/

variable {p q : List α}

/-- A tail that is there twice can be left out. -/
theorem erase_twice (h : Passes ws (wanted xs) xs) {v : List α} (hv : 2 ≤ ws.count v) :
    v ∈ ws ∧ Passes (ws.erase v) (wanted xs) xs := by
  obtain ⟨h₁, h₂⟩ := mem_erase_twice hv
  refine ⟨h₁, h.mono fun u hu => ?_⟩
  by_cases e : u = v
  · exact e ▸ h₂
  · exact stays h₁ hu e

/-- **A tail that is there twice is one of the two lists.** -/
theorem twice_extra (h : TwoMore ws xs) (S : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) {v : List α}
    (hv : 2 ≤ ws.count v) : v = p ∨ v = q :=
  have ⟨h₁, h₂⟩ := erase_twice h.passes hv
  ((erase_passes S hn h₅ h₁).mp h₂).1

/-- If both lists are the empty tail, some tail is there twice: only `[]` and `[m]` are empty without `m`, and three are. -/
theorem both_empty (S : Surplus ws xs [[], []]) {m : α} (hm : m ∈ xs) (hd : ws.Nodup) : False := by
  have three : 3 ≤ (ws.map (without m)).count [] := by
    rw [(S.all m hm).count_eq]
    show 3 ≤ ([] :: [] :: Extra.targets xs m).count []
    rw [List.count_cons_self, List.count_cons_self]
    exact Nat.succ_le_succ (Nat.succ_le_succ (List.count_pos_iff.mpr (mem_targets.mpr ⟨.nil, nofun⟩)))
  rw [List.count, List.countP_map, List.countP_eq_length_filter] at three
  have : _ ≤ ([[], [m]] : List (List α)).length := length_le_of_nodup (hd.sublist List.filter_sublist) fun w hw => by
    obtain ⟨hw, e⟩ := List.mem_filter.mp hw
    rcases put_in (S.nodup w hw) (eq_of_beq e : without m w = []) with rfl | ⟨a, b, e', rfl⟩
    · exact List.mem_cons_self
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
      exact List.mem_cons_of_mem _ List.mem_cons_self
  exact Nat.not_succ_le_self 2 (Nat.le_trans three this)

/-- **When no tail can be left out**, with five fields or more: none is there twice, and each of the two lists is absent, but
one of them may be the empty tail. -/
theorem settled_iff (h : TwoMore ws xs) (S : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) :
    (∀ v ∈ ws, ¬ Passes (ws.erase v) (wanted xs) xs) ↔
      ws.Nodup ∧ ((p ∉ ws ∧ q ∉ ws) ∨ (p = [] ∧ q ∉ ws) ∨ (p ∉ ws ∧ q = [])) := by
  constructor
  · intro no
    have hd : ws.Nodup := List.nodup_iff_count.mpr fun v => Nat.le_of_not_lt fun hv =>
      have ⟨h₁, h₂⟩ := erase_twice h.passes hv
      no v h₁ h₂
    have one : ∀ v, v = p ∨ v = q → v ∈ ws → v = [] := fun v e hv => Decidable.byContradiction fun ne =>
      no v hv ((erase_passes S hn h₅ hv).mpr ⟨e, stays hv h.passes.1 (Ne.symm ne)⟩)
    refine ⟨hd, ?_⟩
    by_cases hp : p ∈ ws <;> by_cases hq : q ∈ ws
    · have ep := one p (.inl rfl) hp
      have eq := one q (.inr rfl) hq
      subst ep eq
      obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 5) h₅)
      exact (both_empty S hm hd).elim
    · exact .inr (.inl ⟨one p (.inl rfl) hp, hq⟩)
    · exact .inr (.inr ⟨hp, one q (.inr rfl) hq⟩)
    · exact .inl ⟨hp, hq⟩
  · rintro ⟨hd, h'⟩ v hv a
    obtain ⟨e, ho⟩ := (erase_passes S hn h₅ hv).mp a
    have ne : v ≠ [] := by
      rintro rfl
      exact (List.nodup_cons.mp ((take_out hv).nodup_iff.mp hd)).1 ho
    rcases h' with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases e with e | e
    · exact hp (e ▸ hv)
    · exact hq (e ▸ hv)
    · exact ne (e.trans hp)
    · exact hq (e ▸ hv)
    · exact hp (e ▸ hv)
    · exact ne (e.trans hq)

/-- With one of its tails left out, the table has one tail too many, as in step REP71. -/
theorem TwoMore.erase (h : TwoMore ws xs) {v : List α} (hv : v ∈ ws) (a : Passes (ws.erase v) (wanted xs) xs) :
    OneMore (ws.erase v) xs where
  passes := a
  size := Nat.succ.inj ((take_out hv).length_eq.symm.trans h.size)
  nodup w hw := h.nodup w (List.mem_of_mem_erase hw)
  over w hw := h.over w (List.mem_of_mem_erase hw)

/-- **The three cases that are left.** A tail can go, and one tail too many is left. Or no tail can, none is there twice, and
either both lists are absent and not empty, or one is the empty tail and the other is absent. -/
theorem TwoMore.cases (h : TwoMore ws xs) (S : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) :
    (∃ v ∈ ws, (v = p ∨ v = q) ∧ OneMore (ws.erase v) xs) ∨
      (∀ v ∈ ws, ¬ Passes (ws.erase v) (wanted xs) xs) ∧ ws.Nodup ∧
        ((p ∉ ws ∧ q ∉ ws ∧ p ≠ [] ∧ q ≠ []) ∨ (p = [] ∧ q ∉ ws ∧ q ≠ []) ∨ (q = [] ∧ p ∉ ws ∧ p ≠ [])) := by
  have ne : ∀ {v}, v ∉ ws → v ≠ [] := fun hv e => hv (e ▸ h.passes.1)
  have go : ∀ {v}, v = p ∨ v = q → v ∈ ws → [] ∈ ws.erase v → ∃ v ∈ ws, (v = p ∨ v = q) ∧ OneMore (ws.erase v) xs :=
    fun e hv ho => ⟨_, hv, e, h.erase hv ((erase_passes S hn h₅ hv).mpr ⟨e, ho⟩)⟩
  by_cases hp : p ∈ ws ∧ [] ∈ ws.erase p
  · exact .inl (go (.inl rfl) hp.1 hp.2)
  by_cases hq : q ∈ ws ∧ [] ∈ ws.erase q
  · exact .inl (go (.inr rfl) hq.1 hq.2)
  have no : ∀ v ∈ ws, ¬ Passes (ws.erase v) (wanted xs) xs := fun v hv a => by
    obtain ⟨e | e, ho⟩ := (erase_passes S hn h₅ hv).mp a <;> subst e
    · exact hp ⟨hv, ho⟩
    · exact hq ⟨hv, ho⟩
  obtain ⟨hd, h'⟩ := (settled_iff h S hn h₅).mp no
  refine .inr ⟨no, hd, h'.imp (fun ⟨a, b⟩ => ⟨a, b, ne a, ne b⟩) fun h' =>
    h'.imp (fun ⟨a, b⟩ => ⟨a, b, ne b⟩) fun ⟨a, b⟩ => ⟨b, a, ne a⟩⟩

end Cleap.Trace.Obs.FieldsEnv.Rest
