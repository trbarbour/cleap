import Cleap.Bridge.REP151Short
import Cleap.Tests.REP151Six
import Cleap.Tests.REP152Seven

/-!
# Cleap.Tests.REP151Seven: no absent list has three fields (step REP151)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP151.md. If one of three absent lists for seven fields has three fields, the
two others have these three too, and each has two of the four others (step REP150). The short list is `0, 1, 2`.

* `whole`, `starts`: the faces without 0, 1 and 2 lack no list, so each is one of the six tables of step REP62, in some order of the
  fields. There are 860 ways in which three of them fit together.
* **`covered`**: for each of these ways, and for each way to share the fields 3 to 6 between the long lists, some other face has the words
  of a lesson. By `lesson_dead` that face isn't possible. The kernel checks this.
* **`no_short`**, **`no_three`**: so no absent list has three fields. `sizes`: 10 triples of lengths are left of 23.
* Controls. `possible`: a table for six fields can lack such lists. `combinations`: the 256 combinations of step REP141. `lost`: searches
  with a mistake are refused.
-/

namespace Cleap.Tests.REP151

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Seven
open Open (bit bit_iff code code_eq get get_eq word_of)
open Open.Learn (turn turn_inj code_at)
open Absent (Word pos)
open REP150 (S₆ good₆)
open REP152 (pick pick_bit none₆ tight_of cuts key Is fit)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

set_option Elab.async false
set_option maxRecDepth 100000

theorem beq_of {a b : Nat} (e : a = b) : Nat.beq a b = true := e ▸ Nat.beq_refl a

/-! ## The faces that lack no list -/

/-- The orders of six fields in which `2` to `5` keep theirs. -/
def orders : List Word := S₆.words.filter fun w =>
  Nat.beq w.length 6 && [(2, 3), (3, 4), (4, 5)].all fun a => Nat.blt (pos a.1 w) (pos a.2 w)

/-- The numbers of the words with the places in this order as names. -/
noncomputable def placed (ys : Word) : List Nat := S₆.words.map fun w => code S₆ (w.map fun x => pos x ys)

/-- **The faces without the field 0, 1 or 2**: a table of step REP62, and an order. Each with what is left of it without its first
field, and without its second one. -/
noncomputable def whole : List (Nat × Nat × Nat) :=
  (orders.flatMap fun ys => (fun cs => none₆.map fun n => pick n cs) (placed ys)).map fun n => (n, key n 0, key n 1)

/-- **All choices of the three faces that fit together.** -/
noncomputable def starts (R : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  R.flatMap fun a => (R.filter fun b => Nat.beq a.2.1 b.2.1).flatMap fun b =>
    (R.filter fun c => Nat.beq a.2.2 c.2.1 && Nat.beq b.2.2 c.2.2).map fun c => (a.1, b.1, c.1)

/-- **A table with six fields that lacks no list**, and in which `2` to `5` have their order, is one of these faces. -/
theorem whole_of {ws : List Word} (S : Rest.Surplus ws (List.range 6) []) (L : Lacks ws [] (List.range 6))
    (hp : ∀ x y, 2 ≤ x → x < y → y < 6 → [x, y] ∈ ws) :
    ∃ f ∈ whole, f.2 = (key f.1 0, key f.1 1) ∧ ∀ w ∈ S₆.words, w ∈ ws ↔ f.1.testBit (S₆.code w) = true := by
  have hn := Reuse.nodup_range 6
  have N := S.line hn L.empty nofun
  have R := N.runs hn fun _ h => h
  have P := arrange_perm ws (List.range 6)
  generalize arrange ws (List.range 6) = ys at R P
  have hy := P.nodup_iff.mpr hn
  have len : ys.length = 6 := P.length_eq
  have my {x : Nat} (hx : x < 6) : x ∈ ys := P.mem_iff.mpr (List.mem_range.mpr hx)
  have hf : ∀ x ∈ List.range 6, ∀ y ∈ List.range 6, pos x ys = pos y ys → x = y := fun x hx y hy =>
    Absent.pos_inj (P.mem_iff.mpr hx) (P.mem_iff.mpr hy)
  have low {x : Nat} (hx : x ∈ List.range 6) : pos x ys < 6 := len ▸ Single.pos_lt (P.mem_iff.mpr hx)
  have ho : ys ∈ orders := by
    refine List.mem_filter.mpr ⟨word_of good₆ (by decide) hy fun x hx => P.mem_iff.mp hx, Bool.and_eq_true_iff.mpr
      ⟨beq_of len, List.all_eq_true.mpr fun a ha => Nat.blt_eq.mpr ?_⟩⟩
    obtain ⟨h₁, h₂, h₃⟩ := (by decide : ∀ a ∈ [(2, 3), (3, 4), (4, 5)], 2 ≤ a.1 ∧ a.1 < a.2 ∧ a.2 < 6) a ha
    have m₁ := my (Nat.lt_trans h₂ h₃)
    have m₂ := my h₃
    have pr := hp _ _ h₁ h₂ h₃
    refine Decidable.byContradiction fun no => ?_
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt no) with l | e
    · exact (N.one _ (P.mem_iff.mp m₁) _ (P.mem_iff.mp m₂) (Nat.ne_of_lt h₂)).2 ⟨pr, Single.runs_pos R m₂ m₁ l⟩
    · exact Nat.ne_of_lt h₂ (Absent.pos_inj m₁ m₂ e.symm)
  -- The table with the places as names is one of step REP62's.
  let f : Nat → Nat := fun x => if x < 6 then pos x ys else x
  have f₁ {x : Nat} (hx : x < 6) : f x = pos x ys := ite_eq_left hx
  have f₂ {x : Nat} (hx : ¬ x < 6) : f x = x := ite_eq_right hx
  have low {x : Nat} (hx : x < 6) : pos x ys < 6 := len ▸ Single.pos_lt (my hx)
  have fi : ∀ x y, f x = f y → x = y := fun x y e => by
    by_cases hx : x < 6 <;> by_cases hy : y < 6
    · rw [f₁ hx, f₁ hy] at e; exact Absent.pos_inj (my hx) (my hy) e
    · rw [f₁ hx, f₂ hy] at e; exact (hy (e ▸ low hx)).elim
    · rw [f₂ hx, f₁ hy] at e; exact (hx (e ▸ low hy)).elim
    · rwa [f₂ hx, f₂ hy] at e
  have e : ys.map (fun x => pos x ys) = List.range 6 := by
    have h := Absent.pos_list (s := 0) hy
    rw [len] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have em : ∀ x, x ∈ (List.range 6).map f ↔ x ∈ List.range 6 := fun x => by
    have : (List.range 6).map f = (List.range 6).map fun x => pos x ys :=
      List.map_congr_left fun x hx => f₁ (List.mem_range.mp hx)
    rw [this, ← (P.map _).mem_iff, e]
  have at_ {i : Nat} (hi : i < 6) : f (ys[i]'(len ▸ hi)) = i := by
    rw [f₁ (List.mem_range.mp (P.mem_iff.mp (List.getElem_mem _)))]
    have := congrArg (·[i]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem (len ▸ hi : i < ys.length), Option.map_some, List.getElem?_range hi] at this
    exact Option.some.inj this
  have T := (((tight_iff_none hn (by decide)).mpr ⟨S, L.empty⟩).map fi).congr em
  have L' := (L.map fi).congr em
  have R' : Runs (ws.map (List.map f)) (List.range 6) := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    rw [List.length_range] at hi hj
    rw [List.getElem_range, List.getElem_range]
    exact List.mem_map.mpr ⟨_, List.pairwise_iff_getElem.mp R i j (by omega) (by omega) hij,
      by rw [List.map_cons, List.map_cons, at_ hi, at_ hj]; rfl⟩
  obtain ⟨n, hn', hw⟩ := tight_of T R' L'
  refine ⟨_, List.mem_map.mpr ⟨pick n (placed ys), List.mem_flatMap.mpr ⟨ys, ho, List.mem_map.mpr ⟨n, hn', rfl⟩⟩, rfl⟩, rfl,
    fun w hw' => ?_⟩
  obtain ⟨g₁, g₂, g₃⟩ := good₆.only w hw'
  have same : w.map f = w.map fun x => pos x ys := List.map_congr_left fun x hx => f₁ (List.mem_range.mp (g₂ x hx))
  have mw : w.map f ∈ S₆.words := by
    refine good₆.all _ (nodup_map g₁ fun x _ y _ => fi x y) (fun x hx => ?_) (by rw [List.length_map]; exact g₃)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (em _).mp (List.mem_map_of_mem (g₂ y hy))
  have b : (pick n (placed ys)).testBit (S₆.code w) = n.testBit (S₆.code (w.map f)) := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hw'
    have c := code_at good₆ (List.getElem?_eq_some_iff.mpr ⟨hi, e⟩)
    rw [pick_bit, c, show (placed ys)[i]? = some (S₆.code (w.map f)) by
      unfold placed; rw [List.getElem?_map, List.getElem?_eq_getElem hi, e, same, ← code_eq]; rfl]
  show _ ↔ (pick n (placed ys)).testBit _ = true
  rw [b, ← hw _ mw]
  refine ⟨List.mem_map_of_mem, fun m => ?_⟩
  obtain ⟨v, hv, e⟩ := List.mem_map.mp m
  exact (List.map_inj_right fun _ _ => fi _ _).mp e ▸ hv

/-! ## One more face -/

/-- The three ways to share the fields 3 to 6 between the two long lists. For each the four other faces: the two fields of one list, the
field of the other list that stays, and the one that goes. -/
def shares : List (List (Nat × Nat × Nat × Nat)) := [
  [(3, 4, 5, 6), (3, 4, 6, 5), (5, 6, 3, 4), (5, 6, 4, 3)],
  [(3, 5, 4, 6), (3, 5, 6, 4), (4, 6, 3, 5), (4, 6, 5, 3)],
  [(3, 6, 4, 5), (3, 6, 5, 4), (4, 5, 3, 6), (4, 5, 6, 3)]]

/-- The field of the seven that has this name in a lesson. -/
def field (E : Nat × Nat × Nat × Nat) (x : Nat) : Nat := [0, 1, 2, E.1, E.2.1, E.2.2.1].getD x 0

/-- The names of the lesson in the face without the field `a`. -/
def names (a : Nat) (E : Nat × Nat × Nat × Nat) : List Nat := (List.range 6).map fun x => lower a (field E x)

/-- The first field of `0, 1, 2` that a word lacks. -/
def lacking (w : Word) : Nat := bif w.contains 0 then bif w.contains 1 then 2 else 1 else 0

/-- What a lesson says about the face without `a`: the words that lack `a` first. -/
noncomputable def mask (a : Nat) (ns : List Nat) (l : List Word) : Nat :=
  List.rec 0 (fun w _ s => when% (Nat.beq (lacking w) a) (Nat.lor (bit (code S₆ (w.map fun x => ns.getD x 0))) s) s) l

/-- What the lessons say for one way to share the fields. -/
noncomputable def masks (es : List (Nat × Nat × Nat × Nat)) : Tree (Nat × Nat × Nat) :=
  Tree.build 10 (lessons.flatMap fun l => es.map fun E => (mask 0 (names 0 E) l, mask 1 (names 1 E) l, mask 2 (names 2 E) l))

/-- Whether a start has the words of this lesson in this face. -/
noncomputable def has (t : Tree (Nat × Nat × Nat)) (x : Nat × Nat × Nat) (h : Nat) : Bool :=
  Option.rec false (fun m => Nat.beq (Nat.land x.1 m.1) m.1 && (Nat.beq (Nat.land x.2.1 m.2.1) m.2.1 &&
    Nat.beq (Nat.land x.2.2 m.2.2) m.2.2)) (get t h)

/-- Whether each start has a lesson for each way to share the fields. -/
noncomputable def covers (t₀ t₁ t₂ : Tree (Nat × Nat × Nat)) : List (Nat × Nat × Nat) → List Nat → Bool
  | [], _ => true
  | x :: xs, a :: b :: c :: hs => has t₀ x a && (has t₁ x b && (has t₂ x c && covers t₀ t₁ t₂ xs hs))
  | _ :: _, _ => false

/-- The ways to share the fields, one by one. -/
def share (i : Nat) : List (Nat × Nat × Nat × Nat) := shares.getD i []

/-- **Every start has a lesson for each way to share the fields.** -/
theorem covered : covers (masks (share 0)) (masks (share 1)) (masks (share 2)) (starts whole) hints = true := by decide +kernel

/-- That a start has the words of a lesson in a face. -/
def Found (x : Nat × Nat × Nat) (i : Nat) : Prop := ∃ l ∈ lessons, ∃ E ∈ share i, Nat.land x.1 (mask 0 (names 0 E) l) = mask 0 (names 0 E) l ∧
  Nat.land x.2.1 (mask 1 (names 1 E) l) = mask 1 (names 1 E) l ∧ Nat.land x.2.2 (mask 2 (names 2 E) l) = mask 2 (names 2 E) l

theorem has_found {x : Nat × Nat × Nat} {i h : Nat} (e : has (masks (share i)) x h = true) : Found x i := by
  unfold has at e
  rw [get_eq] at e
  cases g : (masks (share i)).get h with
  | none => rw [g] at e; cases e
  | some m =>
    rw [g] at e
    obtain ⟨l, hl, hm⟩ := List.mem_flatMap.mp (Tree.of_get g)
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, e⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨b, c⟩ := Bool.and_eq_true_iff.mp e
    exact ⟨l, hl, E, hE, Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b, Nat.eq_of_beq_eq_true c⟩

theorem covers_found : ∀ {xs : List (Nat × Nat × Nat)} {hs : List Nat},
    covers (masks (share 0)) (masks (share 1)) (masks (share 2)) xs hs = true → ∀ x ∈ xs, ∀ i < 3, Found x i
  | [], _, _ => nofun
  | _ :: _, [], h => nomatch h
  | _ :: _, [_], h => nomatch h
  | _ :: _, [_, _], h => nomatch h
  | y :: ys, a :: b :: c :: hs, h => fun x hx => by
    obtain ⟨h₀, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₂, h⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · intro i hi
      match i, hi with
      | 0, _ => exact has_found h₀
      | 1, _ => exact has_found h₁
      | 2, _ => exact has_found h₂
    · exact covers_found h x hx

theorem mask_bit {a : Nat} {ns : List Nat} {w : Word} (hw : lacking w = a) : ∀ {l : List Word}, w ∈ l →
    (mask a ns l).testBit (S₆.code (w.map fun x => ns.getD x 0)) = true
  | v :: l, h => by
    show (when% (Nat.beq (lacking v) a) (Nat.lor (bit (code S₆ (v.map fun x => ns.getD x 0))) (mask a ns l)) (mask a ns l)
      : Nat).testBit _ = true
    rcases List.mem_cons.mp h with rfl | h
    · rw [beq_of hw]
      exact lor_bit.mpr (.inl (bit_iff.mpr code_eq.symm))
    · cases Nat.beq (lacking v) a with
      | true => exact lor_bit.mpr (.inr (mask_bit hw h))
      | false => exact mask_bit hw h

/-- What brings the names of a face to those of a lesson. -/
def exchange (E : Nat × Nat × Nat × Nat) : List (Nat × Nat) :=
  [(Open.Learn.swap (lower E.2.2.2 E.1) 3 (lower E.2.2.2 E.2.1), 4), (lower E.2.2.2 E.1, 3)]

set_option synthInstance.maxSize 512 in
/-- The names fit. -/
theorem fields_fit : ∀ i < 3, ∀ E ∈ share i, (E.2.2.2 < 7 ∧ 2 < E.2.2.2) ∧
    (∀ x < 6, turn (exchange E) (lower E.2.2.2 (field E x)) = x ∧ field E x < 7 ∧ field E x ≠ E.2.2.2) ∧
    (∀ a < 3, ∀ x < 6, x ≠ a → field E x ≠ a) ∧ ∀ x < 6, ∀ y < 6, field E x = field E y → x = y := by decide

set_option synthInstance.maxSize 512 in
/-- All names are there. -/
theorem fields_all : ∀ i < 3, ∀ E ∈ share i,
    (∀ x < 6, turn (exchange E) x < 6 ∧ x ∈ (List.range 6).map (turn (exchange E))) ∧
    ∀ x < 7, x ≠ E.2.2.2 → x ∈ (List.range 6).map (field E) := by decide

/-- **A lesson in a face excludes the two lists.** `s` has the two fields of the lesson, and `t` the one that goes. -/
theorem no_face {ws : List Word} {s t : Word} (T : Absent₃ ws (List.range 7) [0, 1, 2] s t) (hs : s.length = 5)
    {i : Nat} (hi : i < 3) {E : Nat × Nat × Nat × Nat} (hE : E ∈ share i) (h₁ : E.2.2.1 ∉ s) (h₂ : E.2.2.2 ∉ s) (h₃ : E.2.2.2 ∈ t)
    {l : List Word} (hl : l ∈ lessons) (hw : ∀ w ∈ l, w.map (field E) ∈ ws) : False := by
  obtain ⟨⟨g₇, g₂⟩, F, _⟩ := fields_fit i hi E hE
  obtain ⟨F', onto⟩ := fields_all i hi E hE
  have L := lacks_face T g₇
  have e : left E.2.2.2 [[0, 1, 2], s, t] = [[0, 1, 2], s] := by
    have : E.2.2.2 ∉ [0, 1, 2] := fun h => by
      rcases List.mem_cons.mp h with h | h
      · omega
      rcases List.mem_cons.mp h with h | h
      · omega
      · have := List.mem_singleton.mp h; omega
    rw [left_cons_of this, left_cons_of h₂, left_cons_not h₃]; rfl
  rw [e] at L
  have L := (L.map (f := turn (exchange E)) fun _ _ => turn_inj).congr (ys := List.range 6) fun x => ⟨fun h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (F' y (List.mem_range.mp hy)).1, fun h => (F' x (List.mem_range.mp h)).2⟩
  have e₀ : ([0, 1, 2].map (lower E.2.2.2)).map (turn (exchange E)) = [0, 1, 2] := by
    have h₀ : turn (exchange E) (lower E.2.2.2 0) = 0 := (F 0 (by decide)).1
    have h₁ : turn (exchange E) (lower E.2.2.2 1) = 1 := (F 1 (by decide)).1
    have h₂ : turn (exchange E) (lower E.2.2.2 2) = 2 := (F 2 (by decide)).1
    show [_, _, _] = _
    rw [h₀, h₁, h₂]
  change Lacks _ [([0, 1, 2].map (lower E.2.2.2)).map (turn (exchange E)), (s.map (lower E.2.2.2)).map (turn (exchange E))] _ at L
  rw [e₀] at L
  obtain ⟨ns, os⟩ := T.clean s (.tail _ (.head _))
  have in₅ : ∀ x ∈ s, turn (exchange E) (lower E.2.2.2 x) < 5 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (onto x (List.mem_range.mp (os x hx)) fun e => h₂ (e ▸ hx))
    have hy := List.mem_range.mp hy
    rw [(F y hy).1]
    have : y ≠ 5 := fun e => h₁ (by rw [e] at hx; exact hx)
    omega
  refine lesson_dead hl (q := (s.map (lower E.2.2.2)).map (turn (exchange E))) (List.mem_filter.mpr ⟨?_, ?_⟩) L fun w hw' => ?_
  · refine word_of good₆ (by decide) (nodup_map (nodup_map ns fun x _ y _ => lower_inj g₇ x y) fun x _ y _ => turn_inj) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (Nat.lt_succ_of_lt (in₅ z hz))
  · refine Bool.and_eq_true_iff.mpr ⟨beq_of (by rw [List.length_map, List.length_map]; exact hs), List.all_eq_true.mpr
      fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact Nat.blt_eq.mpr (in₅ z hz)
  · have t := List.all_eq_true.mp (List.all_eq_true.mp lessons_tidy l hl) w hw'
    obtain ⟨t, _⟩ := Bool.and_eq_true_iff.mp t
    have o {x : Nat} (hx : x ∈ w) : x < 6 := Nat.blt_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp t).2 x hx)
    refine List.mem_map.mpr ⟨(w.map (field E)).map (lower E.2.2.2), List.mem_map.mpr ⟨_, mem_keep.mpr ⟨hw w hw', fun x hx => ?_⟩, rfl⟩, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact mem_without.mpr ⟨List.mem_range.mpr (F y (o hy)).2.1, (F y (o hy)).2.2⟩
    · rw [List.map_map, List.map_map]
      exact (List.map_congr_left fun x hx => (F x (o hx)).1).trans (List.map_id' w)

/-! ## The lists of five fields -/

/-- Two lists of two fields each, without a common one, share the four fields in one of the three ways. For each of its faces, one of the
lists has the first two fields, and the other one has the last. -/
theorem shared : ∀ a b c d a' b' c' d' : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 2 → a'.toNat + b'.toNat + c'.toNat + d'.toNat = 2 →
    (a && a' || b && b' || c && c' || d && d') = false → ∃ i < 3, ∀ E ∈ share i,
      (let m := fun x => [false, false, false, a, b, c, d].getD x false; let m' := fun x => [false, false, false, a', b', c', d'].getD x false
      (!m E.2.2.1 && !m E.2.2.2 && m' E.2.2.2 || !m' E.2.2.1 && !m' E.2.2.2 && m E.2.2.2) = true) := by decide +kernel

attribute [local irreducible] REP152.key in
/-- **No table lacks a list of three fields and two lists of five.** -/
theorem no_short {ws : List Word} {q r : Word} (T : Short ws q r) (hq : q.length = 5) (hr : r.length = 5)
    (only : ∀ x ∈ q, x ∈ r → x < 3) : False := by
  -- The faces without 0, 1 and 2 are a start.
  have face_of {a : Nat} (ha : a < 3) : ∃ f ∈ whole, f.2 = (key f.1 0, key f.1 1) ∧ Is ws a f.1 := by
    obtain ⟨S, L, P⟩ := whole_face T ha
    exact whole_of S L P
  obtain ⟨f₀, m₀, k₀, i₀⟩ := face_of (a := 0) (by decide)
  obtain ⟨f₁, m₁, k₁, i₁⟩ := face_of (a := 1) (by decide)
  obtain ⟨f₂, m₂, k₂, i₂⟩ := face_of (a := 2) (by decide)
  have start : (f₀.1, f₁.1, f₂.1) ∈ starts whole := by
    have e₁ : key f₁.1 0 = key f₀.1 0 := fit (by decide) (by decide) i₁ i₀
    have e₂ : key f₂.1 0 = key f₀.1 1 := fit (by decide) (by decide) i₂ i₀
    have e₃ : key f₂.1 1 = key f₁.1 1 := fit (by decide) (by decide) i₂ i₁
    refine List.mem_flatMap.mpr ⟨f₀, m₀, List.mem_flatMap.mpr ⟨f₁, List.mem_filter.mpr ⟨m₁, ?_⟩,
      List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨m₂, ?_⟩, rfl⟩⟩⟩
    · rw [k₀, k₁]; exact beq_of e₁.symm
    · rw [k₀, k₁, k₂]; exact Bool.and_eq_true_iff.mpr ⟨beq_of e₂.symm, beq_of e₃.symm⟩
  -- The way to share the four other fields.
  have count {s : Word} (hs : s ∈ [[0, 1, 2], q, r]) (h₅ : s.length = 5) (c : ∀ x < 3, x ∈ s) :
      (decide (3 ∈ s)).toNat + (decide (4 ∈ s)).toNat + (decide (5 ∈ s)).toNat + (decide (6 ∈ s)).toNat = 2 := by
    obtain ⟨n, o⟩ := T.table.clean s hs
    have l : ((List.range 7).filter fun x => decide (x ∈ s)).length = 5 := h₅ ▸
      Extra.same_length ((Reuse.nodup_range _).sublist List.filter_sublist) n fun x => by
        rw [List.mem_filter, decide_eq_true_iff]
        exact ⟨And.right, fun a => ⟨o x a, a⟩⟩
    rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, List.filter_cons, List.filter_cons, List.filter_cons,
      decide_eq_true (c 0 (by decide)), decide_eq_true (c 1 (by decide)), decide_eq_true (c 2 (by decide))] at l
    revert l
    rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons]
    rw [List.filter_nil]
    generalize decide (3 ∈ s) = a, decide (4 ∈ s) = b, decide (5 ∈ s) = c, decide (6 ∈ s) = d
    revert a b c d
    decide
  have apart {x : Nat} (hx : 3 ≤ x) : (decide (x ∈ q) && decide (x ∈ r)) = false := by
    cases a : decide (x ∈ q) && decide (x ∈ r) with
    | false => rfl
    | true =>
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp a
      exact (Nat.not_lt_of_le hx (only x (of_decide_eq_true a) (of_decide_eq_true b))).elim
  have mq : q ∈ [[0, 1, 2], q, r] := .tail _ (.head _)
  have mr : r ∈ [[0, 1, 2], q, r] := .tail _ (.tail _ (.head _))
  obtain ⟨i, hi, way⟩ := shared _ _ _ _ _ _ _ _ (count mq hq fun x h => (T.common x h).1) (count mr hr fun x h => (T.common x h).2)
    (by rw [apart (by decide), apart (by decide), apart (by decide), apart (by decide)]; rfl)
  obtain ⟨l, hl, E, hE, l₀, l₁, l₂⟩ := covers_found covered _ start i hi
  obtain ⟨_, F, away, inj⟩ := fields_fit i hi E hE
  -- The table has the words of the lesson.
  have words : ∀ w ∈ l, w.map (field E) ∈ ws := fun w hw => by
    have t := List.all_eq_true.mp (List.all_eq_true.mp lessons_tidy l hl) w hw
    obtain ⟨t, n₃⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨nw, t⟩ := Bool.and_eq_true_iff.mp t
    have nw := of_decide_eq_true nw
    have o {x : Nat} (hx : x ∈ w) : x < 6 := Nat.blt_eq.mp (List.all_eq_true.mp t x hx)
    have a₃ : lacking w < 3 ∧ lacking w ∉ w := by
      unfold lacking
      cases c₀ : w.contains 0 with
      | false =>
        show 0 < 3 ∧ 0 ∉ w
        exact ⟨by decide, fun h => by rw [List.contains_iff_mem.mpr h] at c₀; cases c₀⟩
      | true =>
        cases c₁ : w.contains 1 with
        | false =>
          show 1 < 3 ∧ 1 ∉ w
          exact ⟨by decide, fun h => by rw [List.contains_iff_mem.mpr h] at c₁; cases c₁⟩
        | true =>
          show 2 < 3 ∧ 2 ∉ w
          refine ⟨by decide, fun h => ?_⟩
          rw [c₀, c₁, List.contains_iff_mem.mpr h] at n₃; cases n₃
    generalize ha : lacking w = a at a₃
    obtain ⟨a₃, na⟩ := a₃
    have a₇ : a < 7 := Nat.lt_trans a₃ (by decide)
    have same : (w.map fun x => (names a E).getD x 0) = (w.map (field E)).map (lower a) := by
      rw [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      unfold names
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (o hx)]; rfl
    have ne {x : Nat} (hx : x ∈ w) : field E x ≠ a := away a a₃ x (o hx) fun e => na (e ▸ hx)
    have back : ((w.map (field E)).map (lower a)).map (raise a) = w.map (field E) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x hx => raise_lower a a₇ _ (F x (o hx)).2.1 (ne hx)
    have o₆ : ∀ x ∈ (w.map (field E)).map (lower a), x < 6 := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have := lowered a a₇ ▸ List.mem_map_of_mem (f := lower a)
        (mem_without.mpr ⟨List.mem_range.mpr (F z (o hz)).2.1, ne hz⟩)
      exact List.mem_range.mp this
    have mw : (w.map (field E)).map (lower a) ∈ S₆.words := word_of good₆ (by decide)
      (nodup_map (nodup_map nw fun x hx y hy => inj x (o hx) y (o hy)) fun x _ y _ => lower_inj a₇ x y) fun x hx =>
        List.mem_range.mpr (o₆ x hx)
    have b := mask_bit (ns := names a E) ha hw
    rw [same] at b
    have inn : ∀ n : Nat, Is ws a n → Nat.land n (mask a (names a E) l) = mask a (names a E) l → w.map (field E) ∈ ws := fun n I e => by
      rw [← e] at b
      have := (mem_face a₇ o₆).mp ((I _ mw).mpr (land_bit.mp b).1)
      rwa [back] at this
    match a, a₃, inn with
    | 0, _, inn => exact inn _ i₀ l₀
    | 1, _, inn => exact inn _ i₁ l₁
    | 2, _, inn => exact inn _ i₂ l₂
  have w := way E hE
  have read {s : Word} {x : Nat} (hx : 3 ≤ x) (h₇ : x < 7) :
      [false, false, false, decide (3 ∈ s), decide (4 ∈ s), decide (5 ∈ s), decide (6 ∈ s)].getD x false = decide (x ∈ s) := by
    match x, hx, h₇ with
    | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ => rfl
  obtain ⟨g₇, g₃, k₇, k₃⟩ := (by decide : ∀ i < 3, ∀ E ∈ share i, E.2.2.2 < 7 ∧ 3 ≤ E.2.2.2 ∧ E.2.2.1 < 7 ∧ 3 ≤ E.2.2.1) i hi E hE
  simp only [read g₃ g₇, read k₃ k₇] at w
  have no {s : Word} {x : Nat} (h : (!decide (x ∈ s)) = true) : x ∉ s := by
    rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases Bool.or_eq_true_iff.mp w with w | w
  · obtain ⟨w, c⟩ := Bool.and_eq_true_iff.mp w
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp w
    exact no_face T.table hq hi hE (no a) (no b) (of_decide_eq_true c) hl words
  · obtain ⟨w, c⟩ := Bool.and_eq_true_iff.mp w
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp w
    exact no_face (T.table.perm (.cons _ (.swap ..))) hr hi hE (no a) (no b) (of_decide_eq_true c) hl words

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α}

/-- **No absent list has three fields.** -/
theorem no_three (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) : ∀ s ∈ [p, q, r], 4 ≤ s.length := by
  have first {p q r : List α} (h : Absent₃ ws xs p q r) : 4 ≤ p.length := by
    have := h.three hx (.head _)
    refine Decidable.byContradiction fun no => ?_
    have h₃ : p.length = 3 := by omega
    obtain ⟨hq, hr, common, only⟩ := REP150.with_three h hx h₇ all h₃
    obtain ⟨f, hf, e, T⟩ := short_of h hx h₇ h₃ common
    refine no_short T (by rw [List.length_map]; exact hq) (by rw [List.length_map]; exact hr) fun x hx' hy' => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨z, hz, e'⟩ := List.mem_map.mp hy'
    have m := only y hy (hf z (all z) y (all y) e' ▸ hz)
    have := e ▸ List.mem_map_of_mem (f := f) m
    exact (by decide : ∀ x ∈ [0, 1, 2], x < 3) _ this
  exact List.forall_mem_cons.mpr ⟨first h, List.forall_mem_cons.mpr ⟨first h.turn, List.forall_mem_cons.mpr ⟨first h.turn.turn,
    List.forall_mem_nil _⟩⟩⟩

/-- The triples of lengths that are left. -/
def sizeList : List (Nat × Nat × Nat) := REP152.sizeList.filter fun s => Nat.ble 4 s.2.2

theorem sizeList_eq : sizeList = [(4, 4, 4), (5, 4, 4), (6, 4, 4), (7, 4, 4), (5, 5, 4), (6, 5, 4), (7, 5, 4), (6, 6, 4), (5, 5, 5),
    (6, 5, 5)] := by decide

/-- **The lengths of three absent lists**, if the longest comes first: 10 triples of 23. -/
theorem sizes (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (pq : q.length ≤ p.length)
    (qr : r.length ≤ q.length) : (p.length, q.length, r.length) ∈ sizeList :=
  List.mem_filter.mpr ⟨REP152.sizes h hx h₇ all pq qr,
    Nat.ble_eq_true_of_le (no_three h hx h₇ all r (.tail _ (.tail _ (.head _))))⟩

end

/-! ## Controls -/

/-- For four lists a table for six fields that lacks `0, 1, 2` and the list. -/
def models : List (Word × Nat) := [
  ([0, 1, 2, 3, 4],
    0x10c40408020840018214001404140000c0250425021102006012821290040100208c41284800880152004000802080040208540050105000011094009408440801884a004a02100400863100a10102011142100040001000840294202000080042094a100a1020102104a5080508080010831094009404280405020801100002000804a84088400100040882a0828002800005089008902210200095081508004800a8082004400008002012a1022100040010220a820a000a000003188108801280082254205420012002a0108021000080002144141084004000104522052000000028884a000a04620400c4250005023101405),
  ([1, 2, 0, 3, 4],
    0x10000500052805285508008200c600942a84000400210810a94200020008000854a100010008000844000401108210810884a84088410840844a10001000842042a50800080020002152840004002000211000004402420244228000280029402942a84000400210810a94200020008000854a1000100080008440000100014a014a0620100010a500a5031008a0005280528182020202000202142840020000400210800004000528052818804000429402940c402280014a014a05420010000200a32aa1000800010008420000100014a014a0620100010a500a5031008a000528052818202020200025088c10101010001010a5),
  ([2, 0, 1, 3, 4],
    0x40011000528052850000821180098015000028004004c00a800014001420142040000a000a101001001489148c004c00a800020846002600540000a0010013002a000050005080508100002800284040040a1005100528052850000288029402942800028004004c00a800014001420142040000a000a10100102840144014a014a140000a200a500a50a0001000052805285000050005080884200002800284010440a10051005280528500002880294029428000400014a014a14000200020801441600010001040045202840144014a014a140000a200a500a50a0001000052805285000080008200510580002800284044215),
  ([2, 1, 0, 3, 4],
    0x840184010c0109550800c200860084aa84000400100810a94200020010800854a100010008400804000010809100910894204840488048844a10001000402042a508000800420021528400040021002010000042024402442204200c200860084aa84000400100810a94200020010800854a1000100084008040000100014a014a0620100010a500a5031008a0005280528150800400008028ca2840020000400210800004000528052818804000429402940c402280014a014a060808080800080852a1000800010008420000100014a014a0620100010a500a5031008a000528052818202020200020214c1010101000128445)]

/-- **Six fields are too few**: a table can lack a list of three fields and one of five. So a lesson can't be empty, and each of the
faces with two lists is possible by itself. -/
theorem possible : (models.all fun m => REP150.lacksAll m.2 6 [[0, 1, 2], m.1]) = true := by decide +kernel

/-- A list with `3` and `4` exchanged, or read backwards with `0` and `2` exchanged, or both. -/
def forms (w : Word) : List Word :=
  let swap := List.map (Open.Learn.swap 3 4)
  let back := fun w : Word => (w.map (Open.Learn.swap 0 2)).reverse
  [w, swap w, back w, swap (back w)]

/-- **The 256 combinations of step REP141**: these four lists have 16 forms, and there are two long lists. The proof doesn't use
that the others are impossible. It takes each long list in all 120 orders. -/
theorem combinations : (models.flatMap fun m => forms m.1).Nodup ∧ (models.flatMap fun m => forms m.1).length ^ 2 = 256 ∧
    (∀ m ∈ models, ∀ w ∈ forms m.1, w ∈ longs) ∧ longs.length = 120 := by decide +kernel

/-- **Mistakes are refused**: a search without its last step, and a lesson without its first word. -/
theorem lost : ((lessons.zip (Open.Learn.cut steps [])).take 5).all (fun x => right x.1 x.2 && !right x.1 x.2.dropLast &&
    !right x.1.tail x.2) = true := by decide +kernel

/-- How many starts there are, and how many tables without a missing list they come from. -/
theorem counts : (whole.length, (starts whole).length, lessons.length) = (180, 860, 93) := by decide +kernel

end Cleap.Tests.REP151

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.off_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.off_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.clean_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.clean_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.apart_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.apart_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.clash_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.clash_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.left_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.left_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.Holds.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.Holds.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.start
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.has_push' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.has_push
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.has_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.has_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.branch_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.branch_old
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.branch_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.branch_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.another' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.another
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.step_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.load_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.load_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Pair.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Pair.refuted_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.listed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.short_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.short_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.lacks_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.lacks_face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.whole_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.whole_face
/-- info: 'Cleap.Tests.REP151.longs_apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.longs_apart
/-- info: 'Cleap.Tests.REP151.lessons_tidy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.lessons_tidy
/-- info: 'Cleap.Tests.REP151.lessons_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.lessons_right
/-- info: 'Cleap.Tests.REP151.right_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.right_of
/-- info: 'Cleap.Tests.REP151.open_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.open_bit
/-- info: 'Cleap.Tests.REP151.lesson_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.lesson_dead
/-- info: 'Cleap.Tests.REP151.beq_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.beq_of
/-- info: 'Cleap.Tests.REP151.whole_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.whole_of
/-- info: 'Cleap.Tests.REP151.covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.covered
/-- info: 'Cleap.Tests.REP151.has_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.has_found
/-- info: 'Cleap.Tests.REP151.covers_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.covers_found
/-- info: 'Cleap.Tests.REP151.mask_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.mask_bit
/-- info: 'Cleap.Tests.REP151.fields_fit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.fields_fit
/-- info: 'Cleap.Tests.REP151.fields_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.fields_all
/-- info: 'Cleap.Tests.REP151.no_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.no_face
/-- info: 'Cleap.Tests.REP151.shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.shared
/-- info: 'Cleap.Tests.REP151.no_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.no_short
/-- info: 'Cleap.Tests.REP151.no_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.no_three
/-- info: 'Cleap.Tests.REP151.sizeList_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.sizeList_eq
/-- info: 'Cleap.Tests.REP151.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.sizes
/-- info: 'Cleap.Tests.REP151.possible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.possible
/-- info: 'Cleap.Tests.REP151.combinations' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.combinations
/-- info: 'Cleap.Tests.REP151.lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.lost
/-- info: 'Cleap.Tests.REP151.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151.counts
