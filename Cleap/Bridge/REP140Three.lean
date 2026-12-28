import Cleap.Bridge.REP117Final

/-!
# Cleap.Bridge.REP140Three: tables with some tails too many, and which extra lists can be tails (step REP140)

doc/TASK-LEAN-AFTER-1258.md; doc/REVIEW-LEAN-AFTER-1258.md. A table with two tails too many has two extra lists (step REP100).
For three that isn't a theorem of the library yet. So it is a premise here, `Glues`. The rest is for any number.

* `More k`: the condition of step REP46, with `k` tails more than the least number, and clean tails. **`clean_more`**: any
  tails that meet the condition can be cleaned. `Firm`: no tail can be left out. `Firm.distinct`: so none is there twice.
* `spare_fit`: the spare lists fit together, and there are `k` for each field. Nothing is assumed about them.
* **`Glues`**: the premise: some lists over the fields give all spare lists. `Glues.surplus`: they account for the surplus.
* **`Firm.present`**: an extra list that is a tail is the empty one. `Firm.one_empty`: it is there once.
* **`Kind`**, **`kinds`**: with three extra lists either all are absent, with three fields or more each, or one is empty and
  the two others are absent, with two fields or more each. Two of them may be the same.
* `Kind.map`: other names for the fields.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

open Extra (clean clean_without clean_self mem_clean spare_length take_out)

variable {α β : Type} [DecidableEq α] [DecidableEq β] {ws : List (List α)} {xs : List α} {rs : List (List α)}

/-! ## Some tails too many -/

/-- **A table with `k` tails more than the least number.** Its tails have fields of `xs` only, and none twice. -/
structure More (k : Nat) (ws : List (List α)) (xs : List α) : Prop where
  passes : Passes ws (wanted xs) xs
  size : ws.length = low xs.length + k
  nodup : ∀ w ∈ ws, w.Nodup
  over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs

/-- **Any tails will do**: cleaned, they meet the condition too, and there are as many. -/
theorem clean_more {k : Nat} (h : Passes ws (wanted xs) xs) (hl : ws.length = low xs.length + k) :
    More k (ws.map (clean xs)) xs where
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

/-- **The spare lists fit together**: `k` for each field, and any two fields agree on what they share, each list as often. -/
theorem spare_fit {k : Nat} (h : More k ws xs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) :
    (∀ m ∈ xs, (Extra.spare ws xs m).length = k) ∧ ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j →
      ((Extra.spare ws xs i).map (without j)).Perm ((Extra.spare ws xs j).map (without i)) :=
  ⟨fun _ hm => (Nat.add_left_cancel (h.size.symm.trans (spare_length hn h₂ h.passes hm))).symm,
    fun _ hi _ hj ne => Extra.compatible hn h.passes hi hj ne.symm⟩

/-- **No tail can be left out.** -/
def Firm (ws : List (List α)) (xs : List α) : Prop := ∀ v ∈ ws, ¬ Passes (ws.erase v) (wanted xs) xs

/-- So no tail is there twice. -/
theorem Firm.distinct (F : Firm ws xs) (h : Passes ws (wanted xs) xs) : ws.Nodup :=
  List.nodup_iff_count.mpr fun v => Nat.le_of_not_lt fun c =>
    have ⟨h₁, h₂⟩ := erase_twice h c
    F v h₁ h₂

/-- If fewer tails are never enough, no tail can be left out. -/
theorem More.firm {k : Nat} (h : More (k + 1) ws xs) (least : ∀ us, Passes us (wanted xs) xs → low xs.length + k < us.length) :
    Firm ws xs := fun v hv p => by
  have a := least _ p
  have b := (take_out hv).length_eq
  rw [h.size, List.length_cons] at b
  omega

/-! ## The premise -/

/-- **The premise**: the lists `rs`, clean and over the fields, give the lists `P m` for each field `m`, each as often. -/
structure Glues (P : α → List (List α)) (xs : List α) (rs : List (List α)) : Prop where
  clean : ∀ r ∈ rs, r.Nodup ∧ ∀ x ∈ r, x ∈ xs
  gives : ∀ m ∈ xs, (P m).Perm (rs.map (without m))

/-- **These account for the surplus.** -/
theorem Glues.surplus {k : Nat} (G : Glues (Extra.spare ws xs) xs rs) (h : More k ws xs) (hn : xs.Nodup) : Surplus ws xs rs :=
  ⟨h.nodup, h.over, fun m hm => ((Extra.spare_perm hn h.passes hm).trans List.perm_append_comm).trans
    ((G.gives m hm).append_right _)⟩

/-! ## Which of them are tails -/

/-- **An extra list that is a tail is the empty one**, since any other could be left out. -/
theorem Firm.present (F : Firm ws xs) (S : Surplus ws xs rs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (ho : [] ∈ ws) {r : List α}
    (hr : r ∈ rs) (hw : r ∈ ws) : r = [] := Decidable.byContradiction fun ne =>
  F r hw (((S.erase hw hr).passes_iff hn h₂).mpr (Extra.stays hw ho (Ne.symm ne)))

/-- **The empty list is one of them once at most**, and then no list with a single field is. -/
theorem Firm.one_empty (F : Firm ws xs) (S : Surplus ws xs rs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (ho : [] ∈ ws)
    (he : [] ∈ rs) : [] ∉ rs.erase [] ∧ ∀ x ∈ xs, [x] ∉ rs := by
  have hd := F.distinct ((S.passes_iff hn h₂).mpr ho)
  have h₁ : xs ≠ [] := fun e => by rw [e] at h₂; cases h₂
  obtain ⟨one, _, single⟩ := Support.Glued.empty_once S.all hn hd S.nodup h₁ he
  refine ⟨fun a => ?_, single⟩
  have := Support.tails_perm [] ((take_out he).trans ((take_out a).cons _))
  rw [one, Support.tails_cons, Support.tails_cons, ite_eq_left (Support.exact_self _)] at this
  omega

/-! ## Three extra lists -/

/-- The fields that all three lists have. -/
def shared (a b c : List α) : List α := a.filter fun x => decide (x ∈ b ∧ x ∈ c)

/-- **What can be tails.** Two lists are always absent.
* `all`: the third is absent too, and each has three fields or more.
* `one`: the third is empty, and is a tail once. The others have two fields or more. -/
inductive Present (ws : List (List α)) (a b c : List α) : Prop
  | all (absent : c ∉ ws) (ha : 3 ≤ a.length) (hb : 3 ≤ b.length) (hc : 3 ≤ c.length)
  | one (empty : c = []) (ha : 2 ≤ a.length) (hb : 2 ≤ b.length)

/-- **A table with three extra lists, with all that is known of them.** Two of them may be the same. -/
structure Kind (ws : List (List α)) (xs a b c : List α) : Prop where
  surplus : Surplus ws xs [a, b, c]
  empty : [] ∈ ws
  distinct : ws.Nodup
  ha : a.Nodup ∧ ∀ x ∈ a, x ∈ xs
  hb : b.Nodup ∧ ∀ x ∈ b, x ∈ xs
  hc : c.Nodup ∧ ∀ x ∈ c, x ∈ xs
  absent : a ∉ ws ∧ b ∉ ws
  /-- At most four fields are in all three. -/
  few : (shared a b c).length ≤ 4
  present : Present ws a b c

/-- An absent extra list has two fields or more, if the empty one is among them. -/
theorem Firm.two (F : Firm ws xs) (S : Surplus ws xs rs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (ho : [] ∈ ws)
    (he : [] ∈ rs) {r : List α} (hr : r ∈ rs) (hs : ∀ x ∈ r, x ∈ xs) (no : r ∉ ws) : 2 ≤ r.length :=
  match r, hr, hs, no with
  | [], _, _, no => absurd ho no
  | [x], hr, hs, _ => absurd hr ((F.one_empty S hn h₂ ho he).2 x (hs x List.mem_cons_self))
  | _ :: _ :: _, _, _, _ => Nat.le_add_left ..

/-- **The classification.** `tight` is the premise that at most four faces are tight (step REP94). -/
theorem kinds {a b c : List α} (h : More 3 ws xs) (F : Firm ws xs) (G : Glues (Extra.spare ws xs) xs [a, b, c]) (hn : xs.Nodup)
    (h₃ : 3 ≤ xs.length)
    (tight : ∀ ms : List α, ms.Nodup → (∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) → ms.length ≤ 4) :
    ∃ a' b' c', [a, b, c].Perm [a', b', c'] ∧ Kind ws xs a' b' c' := by
  have h₂ : 2 ≤ xs.length := Nat.le_of_succ_le h₃
  have ho := h.passes.1
  have hd := F.distinct h.passes
  -- If two lists aren't empty, only the third is to be looked at.
  have key {a b c : List α} (G : Glues (Extra.spare ws xs) xs [a, b, c]) (na : a ≠ []) (nb : b ≠ []) : Kind ws xs a b c := by
    have S := G.surplus h hn
    have ma : a ∈ [a, b, c] := List.mem_cons_self
    have mb : b ∈ [a, b, c] := List.mem_cons_of_mem _ List.mem_cons_self
    have mc : c ∈ [a, b, c] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have aa : a ∉ ws := fun i => na (F.present S hn h₂ ho ma i)
    have ab : b ∉ ws := fun i => nb (F.present S hn h₂ ho mb i)
    refine ⟨S, ho, hd, G.clean a ma, G.clean b mb, G.clean c mc, ⟨aa, ab⟩, ?_, ?_⟩
    · refine tight _ ((G.clean a ma).1.sublist List.filter_sublist) fun m hm => ?_
      obtain ⟨m₁, m'⟩ := List.mem_filter.mp hm
      obtain ⟨m₂, m₃⟩ := of_decide_eq_true m'
      refine (face_tight S hn ho (fun r hr => (G.clean r hr).2) (by
        have := without_length hn ((G.clean a ma).2 m m₁); omega)).mpr ?_
      exact List.forall_mem_cons.mpr ⟨m₁, List.forall_mem_cons.mpr ⟨m₂, List.forall_mem_cons.mpr ⟨m₃, nofun⟩⟩⟩
    · by_cases nc : c = []
      · have he : [] ∈ [a, b, c] := nc ▸ mc
        exact .one nc (F.two S hn h₂ ho he ma (G.clean a ma).2 aa) (F.two S hn h₂ ho he mb (G.clean b mb).2 ab)
      · have ac : c ∉ ws := fun i => nc (F.present S hn h₂ ho mc i)
        have he : [] ∉ [a, b, c] := fun i => by
          rcases List.mem_cons.mp i with e | i
          · exact na e.symm
          · rcases List.mem_cons.mp i with e | i
            · exact nb e.symm
            · exact nc (List.mem_singleton.mp i).symm
        have long {r : List α} (hr : r ∈ [a, b, c]) (no : r ∉ ws) : 3 ≤ r.length :=
          Support.Glued.long S.all hn hd S.nodup ho he hr (G.clean r hr).1 (G.clean r hr).2 no
        exact .all ac (long ma aa) (long mb ab) (long mc ac)
  have turn {a b c a' b' c' : List α} (p : [a, b, c].Perm [a', b', c']) (G : Glues (Extra.spare ws xs) xs [a, b, c]) :
      Glues (Extra.spare ws xs) xs [a', b', c'] :=
    ⟨fun r hr => G.clean r (p.mem_iff.mpr hr), fun m hm => (G.gives m hm).trans (p.map _)⟩
  -- Two empty lists are too many.
  have two {a b c : List α} (G : Glues (Extra.spare ws xs) xs [a, b, c]) (e : a = []) : b ≠ [] ∧ c ≠ [] := by
    cases e
    have no := (F.one_empty (G.surplus h hn) hn h₂ ho List.mem_cons_self).1
    rw [List.erase_cons_head] at no
    exact ⟨fun e => no (e ▸ List.mem_cons_self), fun e => no (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
  by_cases na : a = []
  · have p : [a, b, c].Perm [b, c, a] := List.perm_append_comm (l₁ := [a]) (l₂ := [b, c])
    exact ⟨b, c, a, p, key (turn p G) (two G na).1 (two G na).2⟩
  · by_cases nb : b = []
    · have p : [a, b, c].Perm [a, c, b] := (List.Perm.swap ..).cons a
      have q : [a, b, c].Perm [b, a, c] := .swap ..
      exact ⟨a, c, b, p, key (turn p G) na (two (turn q G) nb).2⟩
    · exact ⟨a, b, c, .refl _, key G na nb⟩

/-- **With other names for the fields.** -/
theorem Kind.map {a b c : List α} (h : Kind ws xs a b c) (hn : xs.Nodup) {f : α → β}
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    Kind (ws.map (List.map f)) (xs.map f) (a.map f) (b.map f) (c.map f) := by
  have word {w : List α} (hw : ∀ x ∈ w, x ∈ xs) {v : List α} (hv : v ∈ ws) (e : v.map f = w.map f) : v = w :=
    Bij.word_inj inj (h.surplus.over v hv) hw e
  have list {w : List α} (hw : w.Nodup ∧ ∀ x ∈ w, x ∈ xs) : (w.map f).Nodup ∧ ∀ x ∈ w.map f, x ∈ xs.map f :=
    ⟨nodup_map hw.1 fun x hx y hy => inj x (hw.2 x hx) y (hw.2 y hy), fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (hw.2 y hy)⟩
  have away {w : List α} (hw : ∀ x ∈ w, x ∈ xs) (no : w ∉ ws) : w.map f ∉ ws.map (List.map f) := fun i => by
    obtain ⟨v, hv, e⟩ := List.mem_map.mp i
    exact no (word hw hv e ▸ hv)
  have there {w : List α} (hw : ∀ x ∈ w, x ∈ xs) {x : α} (hx : x ∈ xs) : f x ∈ w.map f ↔ x ∈ w :=
    ⟨fun i => by obtain ⟨y, hy, e⟩ := List.mem_map.mp i; exact inj y (hw y hy) x hx e ▸ hy, List.mem_map_of_mem⟩
  refine ⟨h.surplus.map hn (List.forall_mem_cons.mpr ⟨h.ha.2, List.forall_mem_cons.mpr ⟨h.hb.2, List.forall_mem_cons.mpr
      ⟨h.hc.2, nofun⟩⟩⟩) inj, List.mem_map.mpr ⟨[], h.empty, rfl⟩, nodup_map h.distinct fun v hv w hw e =>
    word (h.surplus.over w hw) hv e, list h.ha, list h.hb, list h.hc, ⟨away h.ha.2 h.absent.1, away h.hb.2 h.absent.2⟩, ?_, ?_⟩
  · have e : shared (a.map f) (b.map f) (c.map f) = (shared a b c).map f := by
      unfold shared
      rw [List.filter_map]
      exact congrArg _ (List.filter_congr fun x hx => decide_eq_decide.mpr
        (and_congr (there h.hb.2 (h.ha.2 x hx)) (there h.hc.2 (h.ha.2 x hx))))
    rw [e, List.length_map]
    exact h.few
  · rcases h.present with ⟨ac, l, l', l''⟩ | ⟨rfl, l, l'⟩
    · exact .all (away h.hc.2 ac) (by rwa [List.length_map]) (by rwa [List.length_map]) (by rwa [List.length_map])
    · exact .one rfl (by rwa [List.length_map]) (by rwa [List.length_map])

end Cleap.Trace.Obs.FieldsEnv.Rest
