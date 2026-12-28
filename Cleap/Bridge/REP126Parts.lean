import Cleap.Bridge.REP117Final
import Cleap.Bridge.REP121Order
import Cleap.Bridge.REP126Quiet

/-!
# Cleap.Bridge.REP126Parts: two parts of a table that don't go together (step REP126)

doc/TASK-LEAN-AFTER-1201.md; doc/DESIGN.md D24, D33, Q22. A table for `n + 1` fields has `n + 1` parts, one without each
field. Two such parts share the tails that have neither field. So a tail that must be in one of them and can't be in the
other refutes the table. The absent lists of a part are those that don't have its missing field.

* **`Named n ws gone`**: a table for the fields `0` to `n - 1` that lacks the lists `gone`. The pairs run forwards, and three
  fields run backwards. `named_of`: each table whose extra lists are absent and have four fields or more has this form.
* `Named.mirror`, **`Named.part`**: read backwards, and without one field. The names stay without a gap.
* **`Claim`**: some lists `gone`, words `known` and words `no`. It *holds* if no table lacks the lists, has the words `known`
  and hasn't the words `no`. A known word alone says that the word is in no table, and a word in `no` alone that it is in all.
  A *wide* claim is about all tables that lack some of the lists or none.
* `Claim.covers`, `follows`: a claim that follows from one before it, or from its mirror image.
* **`proved`**, **`proved_sound`**: claims by the search of `REP126Quiet`. A claim can use those before it.
* **`Reason`**: a part, and for it a claim whose words come from other parts. **`dead_sound`**: a reason whose claims all hold
  refutes a table.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Parts

open Absent (Word pos same same_iff)

/-! ## The form of a table -/

/-- What each table has: the empty tail, the pairs that run forwards, and three fields backwards. -/
def sure (n : Nat) : List Word :=
  [] :: (seqs (List.range n) 3).filter fun
    | [a, b] => Nat.blt a b && Nat.blt b n
    | [c, b, a] => Nat.blt a b && Nat.blt b c && Nat.blt c n
    | _ => false

theorem mem_sure {n : Nat} {v : Word} :
    v ∈ sure n ↔ v = [] ∨ (∃ a b, a < b ∧ b < n ∧ v = [a, b]) ∨ ∃ a b c, a < b ∧ b < c ∧ c < n ∧ v = [c, b, a] := by
  have nodup₂ {a b : Nat} (h : a < b) : [a, b].Nodup :=
    List.nodup_cons.mpr ⟨fun e => Nat.ne_of_lt h (List.mem_singleton.mp e), List.pairwise_singleton _ _⟩
  constructor
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact .inl h
    have h := (List.mem_filter.mp h).2
    match v, h with
    | [a, b], h =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      exact .inr (.inl ⟨a, b, Nat.blt_eq.mp h₁, Nat.blt_eq.mp h₂, rfl⟩)
    | [c, b, a], h =>
      obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      exact .inr (.inr ⟨a, b, c, Nat.blt_eq.mp h₁, Nat.blt_eq.mp h₂, Nat.blt_eq.mp h₃, rfl⟩)
  · rintro (rfl | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl⟩)
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem_seqs_of (nodup₂ h₁) (fun x hx => ?_) (Nat.le_succ 2), ?_⟩)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_range.mpr (Nat.lt_trans h₁ h₂)
        · exact List.mem_singleton.mp hx ▸ List.mem_range.mpr h₂
      · exact Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr h₁, Nat.blt_eq.mpr h₂⟩
    · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem_seqs_of ?_ (fun x hx => ?_) (Nat.le_refl 3), ?_⟩)
      · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr
          ⟨fun h => Nat.ne_of_gt h₁ (List.mem_singleton.mp h), List.pairwise_singleton _ _⟩⟩
        rcases List.mem_cons.mp h with e | h
        · exact Nat.ne_of_gt h₂ e
        · exact Nat.ne_of_gt (Nat.lt_trans h₁ h₂) (List.mem_singleton.mp h)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_range.mpr h₃
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_range.mpr (Nat.lt_trans h₂ h₃)
          · exact List.mem_singleton.mp hx ▸ List.mem_range.mpr (Nat.lt_trans h₁ (Nat.lt_trans h₂ h₃))
      · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr h₁, Nat.blt_eq.mpr h₂⟩, Nat.blt_eq.mpr h₃⟩

/-- **A table that lacks the lists `gone`, with its fields named by their places in the order of the pairs.** -/
structure Named (n : Nat) (ws gone : List Word) : Prop where
  table : Lacks ws gone (List.range n)
  words : ∀ v ∈ sure n, v ∈ ws

/-- The place counted from the other end. -/
def turn (n x : Nat) : Nat := if x < n then n - 1 - x else x

theorem turn_inj (n x y : Nat) (e : turn n x = turn n y) : x = y := by
  unfold turn at e
  by_cases hx : x < n <;> by_cases hy : y < n
  · rw [ite_eq_left hx, ite_eq_left hy] at e; omega
  · rw [ite_eq_left hx, ite_eq_right hy] at e; omega
  · rw [ite_eq_right hx, ite_eq_left hy] at e; omega
  · rw [ite_eq_right hx, ite_eq_right hy] at e; exact e

theorem turn_lt {n x : Nat} (h : x < n) : turn n x < n := by unfold turn; rw [ite_eq_left h]; omega

theorem turn_turn {n x : Nat} (h : x < n) : turn n (turn n x) = x := by
  have h' := turn_lt h
  unfold turn at h' ⊢
  rw [ite_eq_left h] at h' ⊢
  rw [ite_eq_left h']
  omega

theorem turn_rev {n a b : Nat} (h : a < b) (hb : b < n) : turn n b < turn n a := by
  unfold turn; rw [ite_eq_left hb, ite_eq_left (Nat.lt_trans h hb)]; omega

/-- A list read backwards, with the places from the other end. -/
def back (n : Nat) (v : Word) : Word := v.reverse.map (turn n)

theorem back_back {n : Nat} {v : Word} (h : ∀ x ∈ v, x < n) : back n (back n v) = v := by
  unfold back
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun x hx => turn_turn (h x hx)).trans (List.map_id _)

theorem back_inj {n : Nat} {v w : Word} (e : back n v = back n w) : v = w :=
  List.reverse_inj.mp ((List.map_inj_right fun _ _ => turn_inj n _ _).mp e)

theorem mem_range_turn {n x : Nat} : x ∈ (List.range n).map (turn n) ↔ x ∈ List.range n := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (turn_lt (List.mem_range.mp hy))
  · exact fun h => List.mem_map.mpr ⟨turn n x, List.mem_range.mpr (turn_lt (List.mem_range.mp h)), turn_turn (List.mem_range.mp h)⟩

theorem back_sure {n : Nat} {v : Word} (h : v ∈ sure n) : back n v ∈ sure n := by
  rcases mem_sure.mp h with rfl | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl⟩
  · exact h
  · exact mem_sure.mpr (.inr (.inl ⟨_, _, turn_rev h₁ h₂, turn_lt (Nat.lt_trans h₁ h₂), rfl⟩))
  · exact mem_sure.mpr (.inr (.inr ⟨_, _, _, turn_rev h₂ h₃, turn_rev h₁ (Nat.lt_trans h₂ h₃),
      turn_lt (Nat.lt_trans h₁ (Nat.lt_trans h₂ h₃)), rfl⟩))

section
variable {α : Type} [DecidableEq α] {ws gone : List (List α)} {xs ys : List α}

/-- **An absent list that isn't over the fields serves no demand.** -/
theorem _root_.Cleap.Trace.Obs.FieldsEnv.Lacks.fewer (h : Lacks ws gone ys) : Lacks ws (keep ys gone) ys :=
  { h with
    absent := fun g hg => h.absent g (mem_keep.mp hg).1
    quota := fun m hm u hu hs => by
      rw [h.quota m hm u hu hs]
      unfold serving keep
      rw [List.filter_filter]
      refine congrArg _ (congrArg _ (List.filter_congr fun v _ => ?_))
      by_cases e : without m v = u
      · rw [decide_eq_true e, Bool.true_and, eq_comm, List.all_eq_true]
        intro x hx
        by_cases c : x = m
        · exact decide_eq_true (c ▸ hm)
        · exact decide_eq_true (hs x (e ▸ mem_without.mpr ⟨hx, c⟩)).1
      · rw [decide_eq_false e, Bool.false_and] }

end

section
variable {n : Nat} {ws gone : List Word}

theorem Named.lt (h : Named n ws gone) {v : Word} (hv : v ∈ ws) : ∀ x ∈ v, x < n := fun x hx =>
  List.mem_range.mp (h.table.over v hv x hx)

/-- A word is in the table exactly if its mirror image is in the mirror image. -/
theorem mem_back {v : Word} : back n v ∈ ws.map (back n) ↔ v ∈ ws :=
  ⟨fun h => by obtain ⟨w, hw, e⟩ := List.mem_map.mp h; exact back_inj e ▸ hw, fun h => List.mem_map_of_mem h⟩

/-- **The table read backwards.** -/
theorem Named.mirror (h : Named n ws gone) : Named n (ws.map (back n)) (gone.map (back n)) where
  table := by
    have T := (h.table.mirror.map (turn_inj n)).congr (ys := List.range n) fun x => mem_range_turn
    rw [List.map_map, List.map_map] at T
    exact T
  words v hv := by
    have b := List.mem_map_of_mem (f := back n) (h.words _ (back_sure hv))
    rwa [back_back fun x hx => ?_] at b
    exact h.lt (h.words v hv) x hx

/-- The fields without `z`, named without a gap. The name of `z` becomes the last. -/
def close (n z x : Nat) : Nat := if x < z then x else if x = z then n else if x ≤ n then x - 1 else x

theorem close_inj {z : Nat} (hz : z ≤ n) (x y : Nat) (e : close n z x = close n z y) : x = y := by
  unfold close at e
  repeat' split at e
  all_goals omega

theorem close_lt {z x : Nat} (hx : x ≤ n) (ne : x ≠ z) (hz : z ≤ n) : close n z x < n := by
  unfold close
  repeat' split
  all_goals omega

theorem close_mono {z a b : Nat} (h : a < b) (ha : a ≠ z) (hb : b ≤ n) (hb' : b ≠ z) : close n z a < close n z b := by
  unfold close
  repeat' split
  all_goals omega

/-- The lists of a part, with the names of the part. -/
def rest (n z : Nat) (gone : List Word) : List Word :=
  (gone.filter fun g => !g.any (Nat.beq z)).map (List.map (close n z))

theorem avoids {z : Nat} {v : Word} : (!v.any (Nat.beq z)) = true ↔ z ∉ v := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
  exact ⟨fun h c => h ⟨z, c, Nat.beq_refl z⟩, fun h ⟨x, hx, e⟩ => h (Nat.eq_of_beq_eq_true e ▸ hx)⟩

theorem mem_rest {z : Nat} (hz : z ≤ n) {v : Word} (no : z ∉ v) : v.map (close n z) ∈ rest n z gone ↔ v ∈ gone := by
  refine ⟨fun h => ?_, fun h => List.mem_map_of_mem (List.mem_filter.mpr ⟨h, avoids.mpr no⟩)⟩
  obtain ⟨w, hw, e⟩ := List.mem_map.mp h
  exact (List.map_inj_right fun _ _ => close_inj hz _ _).mp e ▸ (List.mem_filter.mp hw).1

/-- **The part without the field `z`.** -/
theorem Named.part (h : Named (n + 1) ws gone) (over : ∀ g ∈ gone, ∀ x ∈ g, x ≤ n) {z : Nat} (hz : z ≤ n) :
    Named n (rest n z ws) (rest n z gone) where
  table := by
    have mem {x : Nat} : x ∈ without z (List.range (n + 1)) ↔ x ≤ n ∧ x ≠ z :=
      mem_without.trans (and_congr_left' (List.mem_range.trans Nat.lt_succ_iff))
    have cut {vs : List Word} (o : ∀ v ∈ vs, ∀ x ∈ v, x ≤ n) :
        keep (without z (List.range (n + 1))) vs = vs.filter fun g => !g.any (Nat.beq z) := by
      unfold keep
      refine List.filter_congr fun v hv => ?_
      rw [Bool.eq_iff_iff, avoids, List.all_eq_true]
      exact ⟨fun a c => (mem.mp (of_decide_eq_true (a z c))).2 rfl,
        fun c x hx => decide_eq_true (mem.mpr ⟨o v hv x hx, fun e => c (e ▸ hx)⟩)⟩
    have T := (((h.table.within (ys := without z (List.range (n + 1))) fun y hy => (mem_without.mp hy).1).fewer).map
      (close_inj hz)).congr (ys := List.range n) fun x => by
        rw [List.mem_range]
        constructor
        · intro hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact close_lt (mem.mp hy).1 (mem.mp hy).2 hz
        · intro hx
          by_cases c : x < z
          · exact List.mem_map.mpr ⟨x, mem.mpr ⟨by omega, by omega⟩, by unfold close; rw [ite_eq_left c]⟩
          · refine List.mem_map.mpr ⟨x + 1, mem.mpr ⟨by omega, by omega⟩, ?_⟩
            unfold close
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            rfl
    rw [cut fun v hv x hx => Nat.lt_succ_iff.mp (h.lt hv x hx), cut over] at T
    exact T
  words v hv := by
    -- each of the words comes from one of the larger table
    let up (x : Nat) : Nat := if x < z then x else x + 1
    have down {x : Nat} (hx : x < n) : close n z (up x) = x := by
      show close n z (if x < z then x else x + 1) = x
      unfold close
      repeat' split
      all_goals omega
    have mono {a b : Nat} (h : a < b) : up a < up b := by
      show (if a < z then a else a + 1) < if b < z then b else b + 1
      repeat' split
      all_goals omega
    have lt {a : Nat} (h : a < n) : up a < n + 1 := by
      show (if a < z then a else a + 1) < n + 1
      split <;> omega
    have ne (a : Nat) : z ≠ up a := by
      show z ≠ if a < z then a else a + 1
      split <;> omega
    have key {w : Word} (hw : w ∈ sure (n + 1)) (no : z ∉ w) : w.map (close n z) ∈ rest n z ws :=
      (mem_rest hz no).mpr (h.words w hw)
    rcases mem_sure.mp hv with rfl | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl⟩
    · exact key (w := []) (mem_sure.mpr (.inl rfl)) nofun
    · have := key (w := [up a, up b]) (mem_sure.mpr (.inr (.inl ⟨_, _, mono h₁, lt h₂, rfl⟩))) fun h => by
        rcases List.mem_cons.mp h with e | h
        · exact ne _ e
        · exact ne _ (List.mem_singleton.mp h)
      rwa [List.map_cons, List.map_cons, down (Nat.lt_trans h₁ h₂), down h₂] at this
    · have := key (w := [up c, up b, up a]) (mem_sure.mpr (.inr (.inr ⟨_, _, _, mono h₁, mono h₂, lt h₃, rfl⟩))) fun h => by
        rcases List.mem_cons.mp h with e | h
        · exact ne _ e
        rcases List.mem_cons.mp h with e | h
        · exact ne _ e
        · exact ne _ (List.mem_singleton.mp h)
      rwa [List.map_cons, List.map_cons, List.map_cons, down (Nat.lt_trans h₁ (Nat.lt_trans h₂ h₃)),
        down (Nat.lt_trans h₂ h₃), down h₃] at this

end

/-! ## Claims -/

/-- Lists that are absent, words of the table, and words that aren't. If the claim is *wide*, any of the lists `gone` can be
absent, also none, and no other. Otherwise all of them are. -/
structure Claim where
  gone : List Word
  known : List Word := []
  no : List Word := []
  wide : Bool := false

/-- Whether the claim is about tables that lack the lists `gone`. -/
def Claim.For (c : Claim) (gone : List Word) : Prop := (c.wide = true ∧ ∀ g ∈ gone, g ∈ c.gone) ∨ gone = c.gone

/-- **No table that the claim is about has the words `known` and hasn't the words `no`.** -/
def Claim.Holds (n : Nat) (c : Claim) : Prop :=
  ∀ ws gone, c.For gone → Named n ws gone → (∀ v ∈ c.known, v ∈ ws) → ¬ ∀ v ∈ c.no, v ∉ ws

/-- The mirror image. -/
def Claim.back (n : Nat) (c : Claim) : Claim :=
  ⟨c.gone.map (Parts.back n), c.known.map (Parts.back n), c.no.map (Parts.back n), c.wide⟩

/-- All letters are names of fields. -/
def Claim.over (n : Nat) (c : Claim) : Bool := (c.gone ++ (c.known ++ c.no)).all (·.all (Nat.blt · n))

theorem Claim.Holds.mirror {n : Nat} {c : Claim} (h : c.Holds n) (o : c.over n = true) : (c.back n).Holds n := fun ws gone F T K N => by
  have o {v : Word} (hv : v ∈ c.gone ++ (c.known ++ c.no)) : Parts.back n (Parts.back n v) = v := back_back fun x hx =>
    Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp o v hv) x hx)
  have F : c.For (gone.map (Parts.back n)) := by
    rcases F with ⟨w, F⟩ | rfl
    · refine .inl ⟨w, fun g hg => ?_⟩
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨g₀, h₀, rfl⟩ := List.mem_map.mp (F g' hg')
      rwa [o (List.mem_append_left _ h₀)]
    · exact .inr ((List.map_map ..).trans
        ((List.map_congr_left fun g hg => o (List.mem_append_left _ hg)).trans (List.map_id _)))
  refine h _ _ F T.mirror (fun v hv => ?_) fun v hv h' => ?_
  · exact o (List.mem_append_right _ (List.mem_append_left _ hv)) ▸ List.mem_map_of_mem (K _ (List.mem_map_of_mem hv))
  · rw [← o (List.mem_append_right _ (List.mem_append_right _ hv))] at h'
    exact N _ (List.mem_map_of_mem hv) (mem_back.mp h')

/-- Two lists of words are equal. -/
def sames : List Word → List Word → Bool
  | [], [] => true
  | v :: vs, w :: ws => same v w && sames vs ws
  | _, _ => false

theorem sames_eq : ∀ {vs ws : List Word}, sames vs ws = true → vs = ws
  | [], [], _ => rfl
  | v :: vs, w :: ws, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rw [same_iff.mp h₁, sames_eq h₂]

/-- Whether each word is one of the others. -/
def within (vs ws : List Word) : Bool := vs.all fun v => ws.any (same v)

theorem within_sub {vs ws : List Word} (h : within vs ws = true) : ∀ v ∈ vs, v ∈ ws := fun v hv => by
  obtain ⟨w, hw, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h v hv)
  exact same_iff.mp e ▸ hw

/-- Whether `d` says at least as much as `c`: it is about the same absent lists or more, and needs no other words. -/
def Claim.covers (c d : Claim) : Bool :=
  (bif d.wide then within c.gone d.gone else !c.wide && (sames c.gone d.gone || sames c.gone d.gone.reverse)) &&
    (within d.known c.known && within d.no c.no)

theorem Claim.covers_sound {n : Nat} {c d : Claim} (h : c.covers d = true) (hd : d.Holds n) : c.Holds n := fun ws gone F T K N => by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.mp h₂
  have K' : ∀ v ∈ d.known, v ∈ ws := fun v hv => K v (within_sub h₂ v hv)
  have N' : ∀ v ∈ d.no, v ∉ ws := fun v hv => N v (within_sub h₃ v hv)
  cases w : d.wide with
  | true =>
    rw [w] at h₁
    have h₁ := within_sub h₁
    refine hd ws gone (.inl ⟨w, fun g hg => ?_⟩) T K' N'
    rcases F with ⟨_, F⟩ | rfl
    · exact h₁ g (F g hg)
    · exact h₁ g hg
  | false =>
    rw [w] at h₁
    obtain ⟨a, h₁⟩ := Bool.and_eq_true_iff.mp h₁
    rcases F with ⟨b, _⟩ | rfl
    · rw [b] at a; cases a
    · refine hd ws d.gone (.inr rfl) ?_ K' N'
      rcases Bool.or_eq_true_iff.mp h₁ with h | h
      · exact sames_eq h ▸ T
      · exact ⟨T.table.perm (sames_eq h ▸ List.reverse_perm _), T.words⟩

/-- Whether a claim follows from one of the list `T`, or from its mirror image. -/
def follows (n : Nat) (T : List Claim) (c : Claim) : Bool := T.any fun d => c.covers d || (d.over n && c.covers (d.back n))

theorem follows_sound {n : Nat} {T : List Claim} (hT : ∀ d ∈ T, d.Holds n) {c : Claim} (h : follows n T c = true) : c.Holds n := by
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Claim.covers_sound h (hT d hd)
  · obtain ⟨o, h⟩ := Bool.and_eq_true_iff.mp h
    exact Claim.covers_sound h ((hT d hd).mirror o)

/-! ## Reasons -/

/-- Why no table lacks some lists: the part without `z` would have the words `known`, each because of the part without the
number beside it, and not the words `no`, each because of the part without the number beside it. -/
structure Reason where
  z : Nat
  known : List (Word × Nat)
  no : List (Word × Nat)

/-- A word with the names of a part. -/
def named (n z : Nat) (v : Word) : Word := v.map (close n z)

/-- Whether the claims of a reason follow from `T`. The table has `n + 1` fields, the claims are about `n`. -/
def dead (n : Nat) (T : List Claim) (gone : List Word) (r : Reason) : Bool :=
  gone.all (·.all (Nat.ble · n)) && Nat.ble r.z n &&
  follows n T { gone := rest n r.z gone, known := r.known.map (named n r.z ·.1), no := r.no.map (named n r.z ·.1) } &&
  r.known.all (fun k => Nat.ble k.2 n && !k.1.any (Nat.beq r.z) && !k.1.any (Nat.beq k.2) &&
    follows n T { gone := rest n k.2 gone, no := [named n k.2 k.1] }) &&
  r.no.all (fun k => Nat.ble k.2 n && !k.1.any (Nat.beq r.z) && !k.1.any (Nat.beq k.2) &&
    follows n T { gone := rest n k.2 gone, known := [named n k.2 k.1] })

/-- **A reason whose claims hold refutes each table.** -/
theorem dead_sound {n : Nat} {T : List Claim} (hT : ∀ d ∈ T, d.Holds n) {gone : List Word} {r : Reason}
    (h : dead n T gone r = true) (ws : List Word) : ¬ Named (n + 1) ws gone := fun N => by
  unfold dead at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have o : ∀ g ∈ gone, ∀ x ∈ g, x ≤ n := fun g hg x hx =>
    Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h₁ g hg) x hx)
  have hz := Nat.le_of_ble_eq_true h₂
  refine follows_sound hT h₃ _ _ (.inr rfl) (N.part o hz) (fun v hv => ?_) fun v hv h' => ?_
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    have a := List.all_eq_true.mp h₄ k hk
    simp only [Bool.and_eq_true] at a
    obtain ⟨⟨⟨a₁, a₂⟩, a₃⟩, a₄⟩ := a
    have ha := Nat.le_of_ble_eq_true a₁
    refine (mem_rest hz (avoids.mp a₂)).mpr (Decidable.byContradiction fun c => ?_)
    refine follows_sound hT a₄ _ _ (.inr rfl) (N.part o ha) nofun fun v hv h' => ?_
    cases List.mem_singleton.mp hv
    exact c ((mem_rest ha (avoids.mp a₃)).mp h')
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    have a := List.all_eq_true.mp h₅ k hk
    simp only [Bool.and_eq_true] at a
    obtain ⟨⟨⟨a₁, a₂⟩, a₃⟩, a₄⟩ := a
    have ha := Nat.le_of_ble_eq_true a₁
    refine follows_sound hT a₄ _ _ (.inr rfl) (N.part o ha) (fun v hv => ?_) nofun
    cases List.mem_singleton.mp hv
    exact (mem_rest ha (avoids.mp a₃)).mpr ((mem_rest hz (avoids.mp a₂)).mp h')

/-- The same for some tables with a reason each. -/
theorem deads_sound {n : Nat} {T : List Claim} (hT : ∀ d ∈ T, d.Holds n) {l : List (List Word × Reason)}
    (h : (l.all fun d => dead n T d.1 d.2) = true) : ∀ d ∈ l, ∀ ws, ¬ Named (n + 1) ws d.1 := fun d hd =>
  dead_sound hT (List.all_eq_true.mp h d hd)

/-! ## From the search to claims -/

/-- A claim with what the search needs for it. -/
structure Proof extends Claim where
  /-- Demands for which words are chosen, each an absent list and a field. A wide claim has none. -/
  pick : List (Word × Nat) := []
  /-- More words that such a table has, by earlier claims. -/
  more : List Word := []
  /-- More words that it hasn't. -/
  less : List Word := []
  /-- Lists of words that no such table has together, by earlier claims, in the order of their use. Only for a wide claim. -/
  cuts : List (List Word) := []
  /-- One certificate for each start. -/
  certs : Nat := 1

/-- Some of the fields, each once. -/
def fields (n : Nat) (v : Word) : Bool := v.all (Nat.blt · n) && decide v.Nodup

theorem fields_iff {n : Nat} {v : Word} (h : fields n v = true) : v.Nodup ∧ ∀ x ∈ v, x ∈ List.range n := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h₂, fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp h₁ x hx))⟩

/-- Whether the claims of `T` give the further words and the cuts. -/
def Proof.ready (n : Nat) (T : List Claim) (p : Proof) : Bool :=
  p.more.all (fun v => follows n T { p.toClaim with no := v :: p.no }) &&
    (p.less.all (fun v => follows n T { p.toClaim with known := v :: p.known }) &&
      p.cuts.all fun l => l.all (fun v => fields n v && !(p.less ++ p.no).any (same v)) &&
        follows n T { p.toClaim with known := l ++ p.known })

/-- Whether the search refutes the tables that a claim is about. -/
def Proof.search (Z : Reuse.Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) (base : List Word) (p : Proof)
    (cs : List (List Nat)) : Bool :=
  bif p.wide then
    match cs with
    | [c] => Quiet.shared Z t r base p.gone (p.more ++ p.known) (p.less ++ p.no) p.cuts c
    | _ => false
  else Quiet.refuted Z t r base p.gone (p.more ++ p.known) (p.less ++ p.no) p.pick cs

/-- **Claims, each by the search and by claims before it.** `T` are claims that hold already. The certificates come one after
the other. -/
def proved (Z : Reuse.Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) (n : Nat) :
    List Claim → List Proof → List (List Nat) → Bool
  | _, [], _ => true
  | T, p :: ps, cs => (p.gone.all (fields n) && (p.less ++ p.no).all (fields n)) && p.ready n T &&
      p.search Z t r (sure n) (cs.take p.certs) && proved Z t r n (p.toClaim :: T) ps (cs.drop p.certs)

theorem proved_sound {Z : Reuse.Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {n : Nat} (hx : Z.xs = List.range n) {k : Nat}
    (hs : (sure n).Nodup) : ∀ {T : List Claim} {ps : List Proof} {cs : List (List Nat)}, (∀ d ∈ T, d.Holds n) →
      proved Z (Z.masks k) (Z.rows k) n T ps cs = true → ∀ p ∈ ps, p.toClaim.Holds n
  | T, p :: ps, cs, hT, h, q, hq => by
    obtain ⟨h, h₄⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₁'⟩ := Bool.and_eq_true_iff.mp h₁
    obtain ⟨r₁, r₂⟩ := Bool.and_eq_true_iff.mp h₂
    obtain ⟨r₂, r₃⟩ := Bool.and_eq_true_iff.mp r₂
    have H : p.toClaim.Holds n := by
      intro ws gone F N K O
      have K' : ∀ v ∈ p.more ++ p.known, v ∈ ws := fun v hv => (List.mem_append.mp hv).elim (fun hv =>
        Decidable.byContradiction fun c => follows_sound hT (List.all_eq_true.mp r₁ v hv) ws gone F N K fun w hw =>
          (List.mem_cons.mp hw).elim (fun e => e ▸ c) (O w)) (K v)
      have O' : ∀ v ∈ p.less ++ p.no, v ∉ ws := fun v hv => (List.mem_append.mp hv).elim (fun hv c =>
        follows_sound hT (List.all_eq_true.mp r₂ v hv) ws gone F N (fun w hw =>
          (List.mem_cons.mp hw).elim (fun e => e ▸ c) (K w)) O) (O v)
      have word {v : Word} (hv : fields n v = true) : v ∈ Z.words := by
        obtain ⟨c, d⟩ := fields_iff hv
        exact G.all v c (hx ▸ d) (Nat.le_trans (length_le_of_nodup c (hx ▸ d)) hl)
      have words : ∀ v ∈ p.less ++ p.no, v ∈ Z.words := fun v hv => word (List.all_eq_true.mp h₁' v hv)
      have cuts : ∀ l ∈ p.cuts, (∀ v ∈ l, v ∈ Z.words ∧ v ∉ p.less ++ p.no) ∧ ¬ ∀ v ∈ l, v ∈ ws := fun l hl' => by
        obtain ⟨c, d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp r₃ l hl')
        refine ⟨fun v hv => ?_, fun a => follows_sound hT d ws gone F N (fun v hv => (List.mem_append.mp hv).elim (a v) (K v)) O⟩
        obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp c v hv)
        refine ⟨word c₁, fun h => ?_⟩
        rw [List.any_eq_true.mpr ⟨v, h, same_iff.mpr rfl⟩] at c₂
        cases c₂
      have lists : ∀ g ∈ p.gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs := fun g hg => hx ▸ fields_iff (List.all_eq_true.mp h₁ g hg)
      unfold Proof.search at h₃
      cases w : p.wide with
      | true =>
        rw [w] at h₃
        match cs.take p.certs, h₃ with
        | [c], h₃ =>
          refine Quiet.shared_sound G (hx ▸ N.table) hl lists ?_ O' words ⟨hs, N.words⟩ K' cuts h₃
          exact F.elim (·.2) fun e _ h => e ▸ h
      | false =>
        rw [w] at h₃
        rcases F with ⟨a, _⟩ | rfl
        · rw [w] at a; cases a
        · exact Quiet.refuted_sound G (hx ▸ N.table) hl lists O' words ⟨hs, N.words⟩ K' h₃
    rcases List.mem_cons.mp hq with rfl | hq
    · exact H
    · exact proved_sound G hl hx hs (List.forall_mem_cons.mpr ⟨H, hT⟩) h₄ q hq

/-- **More claims that hold**: those of `T` and the new ones. -/
theorem proved_next {Z : Reuse.Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {n : Nat} (hx : Z.xs = List.range n) {k : Nat}
    (hs : (sure n).Nodup) {T : List Claim} {ps : List Proof} {cs : List (List Nat)} (hT : ∀ d ∈ T, d.Holds n)
    (h : proved Z (Z.masks k) (Z.rows k) n T ps cs = true) : ∀ d ∈ ps.map (·.toClaim) ++ T, d.Holds n := fun d hd =>
  (List.mem_append.mp hd).elim (fun hd => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact proved_sound G hl hx hs hT h p hp) (hT d)

/-! ## Any fields -/

section
variable {α : Type} [DecidableEq α] {ws gone : List (List α)} {xs : List α}

/-- **Each table has this form**, if its extra lists are absent and have four fields or more. `ys` lists the fields along the
pairs, and the names are the places in it. -/
theorem named_of (S : Rest.Surplus ws xs gone) (hx : xs.Nodup) (ho : [] ∈ ws) (hd : ws.Nodup)
    (lists : ∀ g ∈ gone, g.Nodup ∧ (∀ x ∈ g, x ∈ xs) ∧ 4 ≤ g.length ∧ g ∉ ws) :
    ∃ ys : List α, ys.Perm xs ∧ Runs ws ys ∧ ∃ vs, Named xs.length vs (gone.map (List.map (pos · ys))) := by
  have long : ∀ r ∈ gone, r.Nodup ∧ 4 ≤ r.length := fun r hr => ⟨(lists r hr).1, (lists r hr).2.2.1⟩
  have L := S.line hx ho long
  have p := arrange_perm ws xs
  have R := L.runs hx fun _ h => h
  generalize arrange ws xs = ys at p R
  have hy := p.nodup_iff.mpr hx
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, pos x ys = pos y ys → x = y := fun x hx y hy =>
    Absent.pos_inj (p.mem_iff.mpr hx) (p.mem_iff.mpr hy)
  have e : ys.map (fun x => pos x ys) = List.range xs.length := by
    have h := Absent.pos_list (s := 0) hy
    rw [p.length_eq] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have T := S.map hx (fun r hr => (lists r hr).2.1) hf
  have T := Lacks.of_surplus T (nodup_map hx hf) (List.mem_map.mpr ⟨[], ho, rfl⟩)
    (List.pairwise_map.mpr (hd.imp_of_mem fun ha hb ne e => ne (Rest.names_inj hf (S.over _ ha) (S.over _ hb) e)))
    (fun g hg => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
      intro h
      obtain ⟨v, hv, e⟩ := List.mem_map.mp h
      exact (lists r hr).2.2.2 (Rest.names_inj hf (S.over _ hv) (lists r hr).2.1 e ▸ hv))
  refine ⟨ys, p, R, _, T.congr fun x => ?_, fun v hv => ?_⟩
  · rw [← e, (p.map _).mem_iff]
  · have len : ys.length = xs.length := p.length_eq
    have at_ {i : Nat} (hi : i < ys.length) : pos ys[i] ys = i := by
      have := congrArg (·[i]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        List.getElem?_range (len ▸ hi : i < xs.length)] at this
      exact Option.some.inj this
    have pair {i j : Nat} (h : i < j) (hj : j < xs.length) : [ys[i], ys[j]] ∈ ws :=
      List.pairwise_iff_getElem.mp R i j _ _ h
    rcases mem_sure.mp hv with rfl | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl⟩
    · exact List.mem_map.mpr ⟨[], ho, rfl⟩
    · exact List.mem_map.mpr ⟨_, pair h₁ h₂, by rw [List.map_cons, List.map_cons, at_, at_]; rfl⟩
    · exact List.mem_map.mpr ⟨_, S.line_three hx ho long (pair h₁ (Nat.lt_trans h₂ h₃)) (pair h₂ h₃), by
        rw [List.map_cons, List.map_cons, List.map_cons, at_, at_, at_]; rfl⟩

end

end Cleap.Trace.Obs.FieldsEnv.Parts
