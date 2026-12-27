import Cleap.Bridge.REP94Faces
import Cleap.Bridge.REP94Marks
import Cleap.Tests.REP62Six
import Cleap.Tests.REP74Absent

/-!
# Cleap.Tests.REP94Four: at most four six-field faces of seven fields are tight together (step REP94)

doc/TASK-LEAN-AFTER-976.md; results in doc/reports/REPORT-REP94.md.

* **`complete`**: the six tables of step REP74 are all normal tight tables for six fields, by step REP62. So nothing below
  has a premise about tables.
* **`four`**: of a set of tails for seven fields at most four of the seven six-field faces are tight.
* **`reached`**: 973 tails for which four are.
* **`two_kinds`**: with four tight faces the fields have an order in which the tails without one of the missing fields are
  those of `early` or of `late`. The missing fields are the second to the fifth, or the third to the sixth. **`mirror`**:
  each kind is the other one backwards.
* Controls. `all_six`: with six fields all faces can be tight. `spoiled`: a further tail costs faces. `swapped`,
  `one_kind`: with two tables exchanged, or one kind left out, the checks fail.
-/

namespace Cleap.Tests.REP94

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Absent
open Cleap.Tests.REP62Six (S₆ good₆ found_six)
open Cleap.Tests.REP74 (six tails six_tight plan plan_ok)

/-! ## The six tables are all -/

/-- Different things that each have a partner of their own in `r`: the partners, listed. -/
theorem partners {β γ : Type} {R : β → γ → Prop} {r : List γ} : ∀ {l : List β}, (∀ b ∈ l, ∃ c ∈ r, R b c) →
    (l.Pairwise fun b b' => ∀ c, R b c → ¬ R b' c) →
    ∃ m : List γ, m.length = l.length ∧ m.Nodup ∧ ∀ c ∈ m, c ∈ r ∧ ∃ b ∈ l, R b c
  | [], _, _ => ⟨[], rfl, .nil, nofun⟩
  | b :: l, h, d => by
    obtain ⟨d₁, d₂⟩ := List.pairwise_cons.mp d
    obtain ⟨c, hc, hb⟩ := h b List.mem_cons_self
    obtain ⟨m, hl, hn, hm⟩ := partners (fun b hb => h b (List.mem_cons_of_mem _ hb)) d₂
    refine ⟨c :: m, congrArg (· + 1) hl, List.nodup_cons.mpr ⟨fun hc' => ?_, hn⟩, fun x hx => ?_⟩
    · obtain ⟨_, b', hb', e⟩ := hm c hc'
      exact d₁ b' hb' c hb e
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hc, b, List.mem_cons_self, hb⟩
      · obtain ⟨h₁, b', hb', e⟩ := hm x hx
        exact ⟨h₁, b', List.mem_cons_of_mem _ hb', e⟩

/-- Each two tables are different, and each word of a tree is one of its 326. -/
def allApart : List (Tree Word) → Bool
  | [] => true
  | t :: ts => (ts.all fun t' => beyond 6 (tails t) (tails t')) && within 6 t.words (tails t) && allApart ts

theorem allApart_iff : ∀ {ts : List (Tree Word)}, allApart ts = true →
    (ts.Pairwise fun t t' => ¬ ∀ w ∈ tails t, w ∈ tails t') ∧ ∀ t ∈ ts, ∀ i, t.at i ∈ tails t
  | [], _ => ⟨.nil, nofun⟩
  | t :: ts, h => by
    obtain ⟨h, h₃⟩ := and_iff.mp h
    obtain ⟨h₁, h₂⟩ := and_iff.mp h
    obtain ⟨p, q⟩ := allApart_iff h₃
    refine ⟨List.pairwise_cons.mpr ⟨fun t' ht => beyond_iff (by decide) (List.all_eq_true.mp h₁ t' ht), p⟩,
      fun t' ht i => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact within_iff (by decide) h₂ _ (t'.at_mem i)
    · exact q t' ht i

theorem six_apart : allApart six = true := by decide +kernel

theorem nth_mem {β : Type} (d : β) : ∀ {l : List β} {x : β}, x ∈ l → ∃ b < l.length, nth d l b = x
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨b, hb, e⟩ := nth_mem d h
      exact ⟨b + 1, Nat.succ_lt_succ hb, e⟩

/-- A tight table of step REP61 is one of step REP62. -/
theorem as_set {ws : List Word} {xs : List Nat} (h : Tight ws xs) : Search.Tight xs (· ∈ ws) :=
  ⟨fun w hw => ⟨h.nodup w hw, h.over w hw⟩, h.each, fun m hm w v hw hv => h.once m hm w hw v hv⟩

/-- **The premise of step REP74 holds**: each normal tight table for six fields is one of the six. -/
theorem complete : Complete six 6 := fun ws T N => by
  obtain ⟨sols, h, hl, _, _⟩ := REP62Small.finds_iff found_six
  have hs : ∀ F : List Nat → Prop, Search.Tight (List.range 6) F → Search.Normal (List.range 6) F →
      ∃ s ∈ sols, ∀ w, F w ↔ w ∈ S₆.words ∧ Search.Holds S₆ s w := fun F T N =>
    (Search.search_exact good₆ (Search.nodup_range 6) h F).mp ⟨T, N⟩
  obtain ⟨m, ml, mn, hm⟩ := partners (l := six) (r := sols)
    (R := fun t s => ∀ w, w ∈ tails t ↔ w ∈ S₆.words ∧ Search.Holds S₆ s w)
    (fun t ht => hs _ (as_set (six_tight t ht).1) (six_tight t ht).2)
    ((allApart_iff six_apart).1.imp fun no s h h' => no fun w hw => (h' w).mpr ((h w).mp hw))
  obtain ⟨s, hs, e⟩ := hs _ (as_set T) N
  -- Six different partners are all there are.
  have hsm : s ∈ m := Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, mn⟩) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      · exact (hm x hx).1
    rw [List.length_cons, ml, hl] at this
    exact absurd this (by decide)
  obtain ⟨_, t, ht, e'⟩ := hm s hsm
  obtain ⟨b, hb, rfl⟩ := nth_mem (.leaf []) ht
  exact ⟨b, hb, fun i => (e _).mpr ((e' _).mp ((allApart_iff six_apart).2 _ ht i))⟩

/-! ## The bound -/

section
variable {α : Type} [DecidableEq α] {xs ms : List α} {ws : List (List α)}

/-- **At most four tight faces**: for any set of tails for seven fields. -/
theorem four (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (hd : ms.Nodup)
    (h : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) : ms.length ≤ 4 :=
  at_most_four complete plan_ok hx h₇ all hd h

/-! ## The two kinds -/

/-- The missing fields are the second to the fifth. The second number is that of a table. -/
def early : Kind := [(1, 2), (2, 3), (3, 0), (4, 0)]

/-- The missing fields are the third to the sixth. -/
def late : Kind := [(2, 0), (3, 0), (4, 5), (5, 1)]

/-- The words of a kind: those of each face that have the fields that are missing in the faces before it. -/
def words : List Nat → Kind → List Word
  | _, [] => []
  | seen, (m, b) :: k => ((List.range 326).map (Kind.word six 6 m b)).filter (fun v => seen.all (has · v)) ++
      words (m :: seen) k

theorem kinds_ok : plan.kindsOk six 6 [early, late] = true := by decide +kernel

/-- **Four tight faces are of one of two kinds**, for some order `g` of the seven fields. -/
theorem two_kinds (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (hd : ms.Nodup) (h₄ : ms.length = 4)
    (h : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) :
    ∃ g : Nat → α, (∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) ∧ ∃ k ∈ [early, late], (∀ x, x ∈ ms ↔ x ∈ k.map fun b => g b.1) ∧
      ∀ b ∈ k, ∀ i, (Kind.word six 6 b.1 b.2 i).map g ∈ ws :=
  kind_of_four complete plan_ok kinds_ok hx h₇ all hd h₄ h

end

/-! ## Four are reached -/

/-- The letters below `6` as names for all up to `6` but `m`. -/
def skip (m x : Nat) : Nat := if x < m then x else x + 1

theorem skip_inj {m : Nat} : ∀ x y, skip m x = skip m y → x = y := fun x y e => by
  unfold skip at e
  by_cases h : x < m <;> by_cases h' : y < m
  · rw [ite_eq_left h, ite_eq_left h'] at e; exact e
  · rw [ite_eq_left h, ite_eq_right h'] at e; omega
  · rw [ite_eq_right h, ite_eq_left h'] at e; omega
  · rw [ite_eq_right h, ite_eq_right h'] at e; exact Nat.succ.inj e

/-- The words of `ws` without `m` are those of the table `b`, each once. -/
def faceOk (ws : List Word) (m b : Nat) : Bool :=
  let v := keep (without m (Upto 6)) ws
  let t := (tails (nth (.leaf []) six b)).map (List.map (skip m))
  fresh 7 0 v && within 7 v t && within 7 t v

theorem faceOk_iff {ws : List Word} {m b : Nat} (hm : m ≤ 6) (hb : b < 6) (h : faceOk ws m b = true) :
    Tight (keep (without m (Upto 6)) ws) (without m (Upto 6)) := by
  obtain ⟨h, h₃⟩ := and_iff.mp h
  obtain ⟨h₁, h₂⟩ := and_iff.mp h
  have T := (six_tight _ (mem_nth (.leaf []) (l := six) hb)).1.map (skip_inj (m := m))
  rw [(by decide : ∀ m ≤ 6, (List.range 6).map (skip m) = without m (Upto 6)) m hm] at T
  exact tight_same T (fresh_iff h₁).1 fun w => ⟨within_iff (by decide) h₂ w, within_iff (by decide) h₃ w⟩

theorem faces_ok : ([early, late].all fun k => k.all fun b => faceOk (words [] k) b.1 b.2) = true := by decide +kernel

/-- **Both kinds exist**: these tails have exactly these four tight faces. A fifth one is impossible by the bound. -/
theorem reached : ∀ k ∈ [early, late], ∀ m ≤ 6,
    Tight (keep (without m (Upto 6)) (words [] k)) (without m (Upto 6)) ↔ m ∈ k.map (·.1) := fun k hk m hm => by
  have small : ∀ k ∈ [early, late], (k.map (·.1)).Nodup ∧ k.length = 4 ∧ ∀ b ∈ k, b.1 ≤ 6 ∧ b.2 < 6 := by decide
  obtain ⟨hd, h₄, hs⟩ := small k hk
  have ok : ∀ m ∈ k.map (·.1), Tight (keep (without m (Upto 6)) (words [] k)) (without m (Upto 6)) := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact faceOk_iff (hs b hb).1 (hs b hb).2 (List.all_eq_true.mp (List.all_eq_true.mp faces_ok k hk) b hb)
  refine ⟨fun T => Decidable.byContradiction fun no => ?_, ok m⟩
  have F : Faces (keep (Upto 6) (words [] k)) (Upto 6) (m :: k.map (·.1)) := by
    refine ⟨fun v hv => (mem_keep.mp hv).2, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact upto.mpr hm
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact upto.mpr (hs b hb).1
    · rw [keep_keep fun y hy => (mem_without.mp hy).1]
      exact (List.mem_cons.mp hx).elim (· ▸ T) (ok x)
  have := F.length_le plan_ok complete (List.nodup_cons.mpr ⟨no, hd⟩)
  rw [List.length_cons, List.length_map, h₄] at this
  exact absurd this (by decide)

theorem sizes : (words [] early).length = 973 ∧ (words [] late).length = 973 := by decide +kernel

/-- The fields in the opposite order, and the tail backwards. -/
def flip (w : Word) : Word := (w.map (6 - ·)).reverse

/-- **Each kind is the other one backwards.** -/
theorem mirror : (∀ w ∈ words [] early, flip w ∈ words [] late) ∧ ∀ w ∈ words [] late, flip w ∈ words [] early := by
  have h : within 7 ((words [] early).map flip) (words [] late) = true ∧
    within 7 ((words [] late).map flip) (words [] early) = true := by decide +kernel
  exact ⟨fun w hw => within_iff (by decide) h.1 _ (List.mem_map_of_mem hw),
    fun w hw => within_iff (by decide) h.2 _ (List.mem_map_of_mem hw)⟩

/-! ## Controls -/

/-- **With one field less all faces can be tight**: each of the six tables has six tight faces with five fields. -/
theorem all_six : ∀ t ∈ six, ∀ m ∈ List.range 6,
    Tight (keep (without m (List.range 6)) (tails t)) (without m (List.range 6)) := fun t ht _ _ =>
  (six_tight t ht).1.keep fun _ hy => (mem_without.mp hy).1

/-- **A further tail**: with `[2, 1]` next to `[1, 2]` only faces without one of these two fields can be tight. -/
theorem spoiled : ∀ k ∈ [early, late], ∀ m, m ≠ 1 → m ≠ 2 →
    ¬ Tight (keep (without m (Upto 6)) ([2, 1] :: words [] k)) (without m (Upto 6)) := fun k hk m h₁ h₂ T => by
  have h : ∀ k ∈ [early, late], (words [] k).any (same [1, 2]) = true := by decide +kernel
  obtain ⟨w, hw, e⟩ := List.any_eq_true.mp (h k hk)
  cases same_iff.mp e
  have i₁ : 1 ∈ without m (Upto 6) := mem_without.mpr ⟨by decide, h₁.symm⟩
  have i₂ : 2 ∈ without m (Upto 6) := mem_without.mpr ⟨by decide, h₂.symm⟩
  have both {x y : Nat} (hx : x ∈ without m (Upto 6)) (hy : y ∈ without m (Upto 6)) : ∀ z ∈ [x, y], z ∈ without m (Upto 6) :=
    fun z hz => (List.mem_cons.mp hz).elim (· ▸ hx) fun hz => List.mem_singleton.mp hz ▸ hy
  exact (T.one_way i₁ i₂ (by decide)).2 ⟨mem_keep.mpr ⟨List.mem_cons_of_mem _ hw, both i₁ i₂⟩,
    mem_keep.mpr ⟨List.mem_cons_self, both i₂ i₁⟩⟩

/-- **A wrong table**: with the tables `2` and `3` exchanged the first face of `early` isn't what it should be. -/
theorem swapped : faceOk (words [] early) 1 3 = false ∧ faceOk (words [] early) 2 2 = false ∧
    plan.kindsOk six 6 [[(1, 3), (2, 2), (3, 0), (4, 0)], late] = false := by decide +kernel

/-- Both kinds are needed. -/
theorem one_kind : plan.kindsOk six 6 [early] = false ∧ plan.kindsOk six 6 [late] = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.key_pos' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.key_pos
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.key_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.key_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.bit_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.bit_marks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.letters_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.letters_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.marked_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.marked_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.within_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.within_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.beyond_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.beyond_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.fresh_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.fresh_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Tree.at_mem' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.Tree.at_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.keep_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.keep_congr
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.keep_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.keep_keep
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.congr
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.tight_same' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.tight_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.empty
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.once
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.keep_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.keep_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.named
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.hint_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.hint_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.sifted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.sifted
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.there' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.there
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.grow
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.covers
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.sorted
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.four
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.length_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.numbers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Faces.numbers
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.at_most_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.at_most_four
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.nth_ren' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.nth_ren
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.goes_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.goes_back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.mem_nth' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.mem_nth
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.kind_of_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.kind_of_four
/-- info: 'Cleap.Tests.REP94.partners' depends on axioms: [propext] -/
#guard_msgs in #print axioms partners
/-- info: 'Cleap.Tests.REP94.allApart_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allApart_iff
/-- info: 'Cleap.Tests.REP94.six_apart' depends on axioms: [propext] -/
#guard_msgs in #print axioms six_apart
/-- info: 'Cleap.Tests.REP94.nth_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms nth_mem
/-- info: 'Cleap.Tests.REP94.as_set' does not depend on any axioms -/
#guard_msgs in #print axioms as_set
/-- info: 'Cleap.Tests.REP94.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms complete
/-- info: 'Cleap.Tests.REP94.four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four
/-- info: 'Cleap.Tests.REP94.kinds_ok' does not depend on any axioms -/
#guard_msgs in #print axioms kinds_ok
/-- info: 'Cleap.Tests.REP94.two_kinds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_kinds
/-- info: 'Cleap.Tests.REP94.skip_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms skip_inj
/-- info: 'Cleap.Tests.REP94.faceOk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms faceOk_iff
/-- info: 'Cleap.Tests.REP94.faces_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms faces_ok
/-- info: 'Cleap.Tests.REP94.reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reached
/-- info: 'Cleap.Tests.REP94.sizes' does not depend on any axioms -/
#guard_msgs in #print axioms sizes
/-- info: 'Cleap.Tests.REP94.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mirror
/-- info: 'Cleap.Tests.REP94.all_six' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_six
/-- info: 'Cleap.Tests.REP94.spoiled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spoiled
/-- info: 'Cleap.Tests.REP94.swapped' depends on axioms: [propext] -/
#guard_msgs in #print axioms swapped
/-- info: 'Cleap.Tests.REP94.one_kind' does not depend on any axioms -/
#guard_msgs in #print axioms one_kind

end Cleap.Tests.REP94
