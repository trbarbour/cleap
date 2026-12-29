import Cleap.Tests.REP151BSix

/-!
# Cleap.Tests.REP151BWays: all ways to put the known faces of a table together (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. A table for seven fields lacks three lists of four fields or more. The face
without a field is known word by word if one of the lists lacks it at most (step REP152): it is one of 87 tables.

* `one`, `others`: the tables that lack one list, with this list. **`labelled_one`**: they are all.
* `Way`: which fields the three lists have, the lists that are known, and the known faces. `Level.next` goes on with one more field in all
  possible ways, and `after` with several.
* `Real`: that a way is that of a table. **`after_real`**: every table has one of these ways.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Seven
open Absent (Word)
open REP150 (S₆ good₆)
open REP152 (none₆ flip pick pick_bit backward cuts key fit)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The tables with their lists -/

/-- The tables of step REP152 that lack one list, with this list. -/
def one : List (Word × Nat) := REP152.known.flatMap fun k => k.2.map (k.1, ·)

/-- Whether two are the same. -/
def same (a b : Word × Nat) : Bool := Nat.beq a.2 b.2 && Absent.same a.1 b.1

/-- The others: these backwards, unless they are there. With `one` they are **all tables for six fields that lack one list**. -/
noncomputable def others : List (Word × Nat) :=
  (one.map fun a => (Single.back a.1, flip a.2)).filter fun a => !one.any (same a)

theorem same_iff {a b : Word × Nat} : same a b = true ↔ a = b := by
  unfold same
  rw [Bool.and_eq_true_iff, Absent.same_iff]
  exact ⟨fun h => Prod.ext h.2 (Nat.eq_of_beq_eq_true h.1), fun h => ⟨h ▸ Nat.beq_refl _, h ▸ rfl⟩⟩

/-- That a table has these bits. -/
def Bits (ws : List Word) (n : Nat) : Prop := ∀ w ∈ S₆.words, w ∈ ws ↔ n.testBit (S₆.code w) = true

theorem flip_bits {ws : List Word} (_ : ∀ v ∈ ws, ∀ x ∈ v, x ∈ List.range 6) {n : Nat} (h : Bits (ws.map Single.back) n) :
    Bits ws (flip n) := fun w hw' => by
  rw [flip_bit hw', ← h _ (back_word hw')]
  refine ⟨fun m => List.mem_map.mpr ⟨w, m, rfl⟩, fun m => ?_⟩
  obtain ⟨v, hv, e⟩ := List.mem_map.mp m
  have := congrArg Single.back e
  rw [back_back, back_back] at this
  exact this ▸ hv

/-- **A table that lacks one list of four fields or more is one of these.** -/
theorem labelled_one {ws : List Word} {q : Word} (R : Single.Ranked ws q) (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ List.range 6)
    (h₄ : 4 ≤ q.length) : ∃ n, (q, n) ∈ one ++ others ∧ Bits ws n := by
  have here {ws : List Word} {k : Word × List Nat} (hk : k ∈ REP152.known) (R : Single.Ranked ws k.1) : ∃ n, (k.1, n) ∈ one ∧ Bits ws n := by
    obtain ⟨n, hn, hs⟩ := REP152.known_only k hk ws R
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp REP152.known_whole k hk)
    exact ⟨n, List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨n, hn, rfl⟩⟩, fun w hw =>
      Open.Learn.whole_sound good₆ R.table (by decide) a (List.all_eq_true.mp b n hn) hs hw⟩
  have le := Cleap.Trace.Obs.length_le_of_nodup hq oq
  have mq : q ∈ REP121.possible ++ (REP127.five ++ REP128.six) := by
    rw [List.length_range] at le
    have : q.length = 4 ∨ q.length = 5 ∨ q.length = 6 := by omega
    rcases this with l | l | l
    · exact List.mem_append_left _ (REP121.ranked_four R hq oq l)
    · exact List.mem_append_right _ (List.mem_append_left _ (REP127.ranked_five R hq oq l))
    · exact List.mem_append_right _ (List.mem_append_right _ (REP128.ranked_six R hq oq l))
  obtain ⟨k, hk, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp REP152.known_all q mq)
  rcases Bool.or_eq_true_iff.mp e with e | e
  · have e := Absent.same_iff.mp e
    obtain ⟨n, hn, h⟩ := here hk (e ▸ R)
    exact ⟨n, List.mem_append_left _ (e ▸ hn), h⟩
  · have e := Absent.same_iff.mp e
    obtain ⟨n, hn, h⟩ := here hk (e ▸ R.mirror)
    refine ⟨flip n, ?_, flip_bits R.table.over h⟩
    have m : (q, flip n) ∈ one.map fun a => (Single.back a.1, flip a.2) :=
      List.mem_map.mpr ⟨_, hn, by rw [← e]; exact congrArg (·, flip n) (back_back q)⟩
    cases c : one.any (same (q, flip n)) with
    | true =>
      obtain ⟨b, hb, e⟩ := List.any_eq_true.mp c
      exact List.mem_append_left _ (same_iff.mp e ▸ hb)
    | false => exact List.mem_append_right _ (List.mem_filter.mpr ⟨m, by rw [c]; rfl⟩)

/-! ## The ways -/

/-- What a way says about one of the lists. -/
structure One where
  /-- Its fields so far. -/
  fields : List Nat
  /-- The same as a number, the first field first: this gives the lists an order. -/
  value : Nat
  /-- How many more fields it can lack. -/
  room : Nat
  /-- The list, if a known face lacks it. -/
  known : Option Word

/-- A known face: its bits, and what is left of it without each of the fields to come. Then what it says about each face. -/
abbrev Face := Nat × List Nat

/-- A way: the three lists, and for each field its face if it is known. -/
structure Way where
  /-- The first list. -/
  p : One
  /-- The second list. -/
  q : One
  /-- The third list. -/
  r : One
  /-- The faces, the last one first. -/
  faces : List (Option Face)

/-- A number for each choice of fields, the first of `done` last. -/
def value (w : Word) : List Nat → Nat
  | [] => 0
  | a :: done => 2 * value w done + (bif w.contains a then 1 else 0)

/-- A table as the face without some field. -/
structure Row where
  /-- The list that it lacks. -/
  list : Word
  /-- The value of this list. -/
  value : Nat
  /-- What is left without each of the fields before. -/
  before : List Nat
  /-- The face. -/
  face : Face

/-- The tables as the face without a field. -/
structure Level where
  /-- The field. -/
  field : Nat
  /-- The tables that lack no list. -/
  whole : List Row
  /-- The tables that lack one. -/
  one : List Row
  /-- The same, by the value of the list. -/
  tree : Tree (List Row)

/-- Whether a list has a field. -/
def has (w : Word) (a : Nat) : Bool := w.any (Nat.beq a)

/-- One more field for a list, which has it or not: what is possible. -/
def One.adds (a : Nat) (o : One) : List (Bool × One) :=
  (fun k => (bif k true then [(true, ⟨a :: o.fields, 2 * o.value + 1, o.room, o.known⟩)] else []) ++
    (bif k false && !Nat.beq o.room 0 then [(false, ⟨o.fields, 2 * o.value, o.room - 1, o.known⟩)] else []))
    fun b => match o.known with
      | none => true
      | some w => bif b then has w a else !has w a

/-- Whether a face is the same as each of these without both fields. -/
def meets : List (Option Face) → List Nat → Bool
  | none :: fs, _ :: ks => meets fs ks
  | some f :: fs, k :: ks => (match f.2 with | [] => true | c :: _ => Nat.beq c k) && meets fs ks
  | _, _ => true

/-- As `meets`, in a form that is quick for the kernel. -/
noncomputable def meet (fs : List (Option Face)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun f _ r ks => List.rec (motive := fun _ => Bool) true (fun k ks _ =>
    Option.rec (motive := fun _ => Bool) (r ks) (fun f => List.rec (motive := fun _ => Bool) (r ks)
      (fun c _ _ => Bool.rec (motive := fun _ => Bool) false (r ks) (Nat.beq c k)) f.2) f) ks) fs

theorem meet_eq : ∀ {fs : List (Option Face)} {ks : List Nat}, meet fs ks = meets fs ks
  | [], _ => rfl
  | none :: _, [] => rfl
  | some _ :: _, [] => rfl
  | none :: fs, _ :: ks => meet_eq (fs := fs) (ks := ks)
  | some (_, []) :: fs, _ :: ks => meet_eq (fs := fs) (ks := ks)
  | some (n, c :: l) :: fs, k :: ks => by
    show (Bool.rec false (meet fs ks) (Nat.beq c k) : Bool) = (Nat.beq c k && meets fs ks)
    rw [meet_eq (fs := fs) (ks := ks)]
    cases Nat.beq c k <;> rfl

/-- The values for the entries with a property, also in a form that is quick for the kernel. -/
noncomputable def sift {α β : Type} (ok : α → Bool) (f : α → β) (l : List α) : List β :=
  List.rec [] (fun x _ r => Bool.rec r (f x :: r) (ok x)) l

theorem mem_sift {α β : Type} {ok : α → Bool} {f : α → β} {x : α} : ∀ {l : List α}, x ∈ l → ok x = true → f x ∈ sift ok f l
  | y :: l, h, o => by
    show f x ∈ (Bool.rec (sift ok f l) (f y :: sift ok f l) (ok y) : List β)
    rcases List.mem_cons.mp h with rfl | h
    · rw [o]; exact List.mem_cons_self
    · cases ok y with
      | false => exact mem_sift h o
      | true => exact List.mem_cons_of_mem _ (mem_sift h o)

/-- The faces after one more field. -/
def pass (fs : List (Option Face)) : List (Option Face) := fs.map (Option.map fun f => (f.1, f.2.tail))

/-- The tables that lack the list `o`, and what is known then. -/
noncomputable def Level.with (L : Level) (fs : List (Option Face)) (o : One) : List (One × List (Option Face)) :=
  sift (fun r => Nat.beq r.value o.value && ((match o.known with | none => true | some w => Absent.same w r.list) && meet fs r.before))
    (fun r => (⟨o.fields, o.value, o.room, some r.list⟩, some r.face :: pass fs)) ((Open.get L.tree o.value).getD L.one)

/-- The ways to go on, if it is known which of the lists have the field. -/
noncomputable def Level.join (L : Level) (fs : List (Option Face)) : Bool × One → Bool × One → Bool × One → List Way
  | (true, p), (true, q), (true, r) => sift (fun x => meet fs x.before) (fun x => ⟨p, q, r, some x.face :: pass fs⟩) L.whole
  | (false, p), (true, q), (true, r) => (L.with fs p).map fun x => ⟨x.1, q, r, x.2⟩
  | (true, p), (false, q), (true, r) => (L.with fs q).map fun x => ⟨p, x.1, r, x.2⟩
  | (true, p), (true, q), (false, r) => (L.with fs r).map fun x => ⟨p, q, x.1, x.2⟩
  | (_, p), (_, q), (_, r) => [⟨p, q, r, none :: pass fs⟩]

/-- **One more field**, in all possible ways. The lists stay in order. -/
noncomputable def Level.next (L : Level) (W : Way) : List Way :=
  (W.p.adds L.field).flatMap fun p => (W.q.adds L.field).flatMap fun q => bif Nat.ble q.2.value p.2.value then
    (W.r.adds L.field).flatMap fun r => bif Nat.ble r.2.value q.2.value then L.join W.faces p q r else [] else []

/-- `f i`, looked up in the list `l` of the first values. So the kernel works out each value once, whatever the form of `i`. -/
noncomputable def look {β : Type} (f : Nat → β) (l : List β) (i : Nat) : β :=
  List.rec (motive := fun _ => Nat → β) (fun _ => f i) (fun x _ r j => Nat.rec (motive := fun _ => β) x (fun j _ => r j) j) l i

theorem look_eq {β : Type} {f : Nat → β} : look f [f 0, f 1, f 2, f 3, f 4, f 5] = f := funext fun i => match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => rfl

/-- The numbers of the words without a second field, looked up. -/
noncomputable def cut : Nat → List Nat :=
  look REP152.cuts [REP152.cuts 0, REP152.cuts 1, REP152.cuts 2, REP152.cuts 3, REP152.cuts 4, REP152.cuts 5]

/-- The words without two fields, as words of the face without `a` and of that without `g`: their numbers. -/
noncomputable def moved (a g : Nat) : List (Nat × Nat) := (cut (REP152.named a g)).zip (cut (REP152.named g a))

/-- What a table says about another one, if these are the numbers of the common words in both. -/
noncomputable def spread (n : Nat) (l : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun x _ s => Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight n x.1) 1) x.2) s) l

/-- **What the face without `a` says about each face.** -/
noncomputable def tells (n a : Nat) : List Nat := [0, 1, 2, 3, 4, 5, 6].map fun g => spread n (moved a g)

/-- A table as the face without `a`, once these fields are done and those are to come. -/
noncomputable def rowOf (done coming : List Nat) (a : Nat) (w : Word) (n : Nat) : Row :=
  (fun k => ⟨w.map (raise a), value (w.map (raise a)) (a :: done), done.map k, (n, coming.map k ++ tells n a)⟩) fun c => key n (REP152.named a c)

/-- What is left of a table without each of the six fields. -/
noncomputable def keys (n : Nat) : List Nat := [key n 0, key n 1, key n 2, key n 3, key n 4, key n 5]

/-- `rowOf`, with the keys looked up. -/
noncomputable def rowBy (done coming : List Nat) (a : Nat) (x : (Word × Nat) × List Nat) : Row :=
  (fun k => ⟨x.1.1.map (raise a), value (x.1.1.map (raise a)) (a :: done), done.map k, (x.1.2, coming.map k ++ tells x.1.2 a)⟩)
    fun c => look (key x.1.2) x.2 (REP152.named a c)

/-- Tables with their keys. All levels share them. -/
noncomputable def kept (l : List (Word × Nat)) : List ((Word × Nat) × List Nat) := l.map fun x => (x, keys x.2)

theorem rows_eq {done coming : List Nat} {a : Nat} {l : List (Word × Nat)} :
    (kept l).map (rowBy done coming a) = l.map fun x => rowOf done coming a x.1 x.2 := by
  unfold kept
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  show rowBy done coming a (x, keys x.2) = _
  unfold rowBy rowOf
  rw [show look (key (x, keys x.2).1.2) (x, keys x.2).2 = key x.2 from look_eq]

/-- The tables that lack no list. -/
def zero : List (Word × Nat) := none₆.map (([] : Word), ·)

/-- All tables as the face without `a`. -/
noncomputable def levelOf (done coming : List Nat) (a : Nat) : Level :=
  (fun one => ⟨a, (kept zero).map (rowBy done coming a), one,
    Tree.build 7 ((List.range 128).map fun v => one.filter fun r => Nat.beq r.value v)⟩)
    ((kept (one ++ others)).map (rowBy done coming a))

/-- These levels one after the other, if some fields are done and some come later. -/
noncomputable def levels (later : List Nat) : List Nat → List Nat → List Level
  | _, [] => []
  | done, a :: now => levelOf done (now ++ later) a :: levels later (a :: done) now

/-- All ways to go on. -/
noncomputable def after : List Level → Way → List Way
  | [], W => [W]
  | L :: Ls, W => (L.next W).flatMap (after Ls)

/-- The way without a field. -/
def nothing : Way := ⟨⟨[], 0, 3, none⟩, ⟨[], 0, 3, none⟩, ⟨[], 0, 3, none⟩, []⟩

/-! ## Every table has one of them -/

theorem has_iff {w : Word} {a : Nat} : has w a = true ↔ a ∈ w := by
  unfold has
  rw [List.any_eq_true]
  exact ⟨fun ⟨x, hx, e⟩ => Nat.eq_of_beq_eq_true e ▸ hx, fun h => ⟨a, h, Nat.beq_refl a⟩⟩

theorem has_eq {w : Word} {a : Nat} : has w a = decide (a ∈ w) := by
  rw [Bool.eq_iff_iff, has_iff, decide_eq_true_iff]

/-- The value with one more field. -/
theorem value_cons {w : Word} {a : Nat} {done : List Nat} : value w (a :: done) = 2 * value w done + (decide (a ∈ w)).toNat := by
  show 2 * value w done + (bif w.contains a then 1 else 0) = _
  rw [show w.contains a = decide (a ∈ w) by rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_iff]]
  cases decide (a ∈ w) <;> rfl

/-- What a way says about a list is right. -/
structure RealOne (done : List Nat) (l : Word) (o : One) : Prop where
  fields : ∀ x, x ∈ o.fields ↔ x ∈ done ∧ x ∈ l
  value : o.value = value l done
  room : o.room + (done.filter fun x => !decide (x ∈ l)).length = 3
  known : ∀ w, o.known = some w → w = l

/-- And about the faces. -/
def RealFaces (ws : List Word) (coming : List Nat) : List Nat → List (Option Face) → Prop
  | [], [] => True
  | _ :: done, none :: fs => RealFaces ws coming done fs
  | a :: done, some f :: fs => (REP152.Is ws a f.1 ∧ f.2 = (coming.map fun c => key f.1 (REP152.named a c)) ++ tells f.1 a) ∧ RealFaces ws coming done fs
  | _, _ => False

/-- **A way is that of a table.** -/
structure Real (ws : List Word) (p q r : Word) (done coming : List Nat) (W : Way) : Prop where
  p : RealOne done p W.p
  q : RealOne done q W.q
  r : RealOne done r W.r
  faces : RealFaces ws coming done W.faces

/-- The lists are in order. -/
def Ordered (p q r : Word) (done : List Nat) : Prop := value q done ≤ value p done ∧ value r done ≤ value q done

theorem Ordered.tail {p q r : Word} {a : Nat} {done : List Nat} (h : Ordered p q r (a :: done)) : Ordered p q r done := by
  obtain ⟨h₁, h₂⟩ := h
  rw [value_cons, value_cons] at h₁ h₂
  have b (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := b (decide (a ∈ p))
  have := b (decide (a ∈ q))
  have := b (decide (a ∈ r))
  constructor <;> omega

theorem adds_real {done : List Nat} {l : Word} {o : One} (h : RealOne done l o) {a : Nat}
    (few : ((a :: done).filter fun x => !decide (x ∈ l)).length ≤ 3) :
    ∃ o', (decide (a ∈ l), o') ∈ o.adds a ∧ RealOne (a :: done) l o' := by
  have k (b : Bool) (e : decide (a ∈ l) = b) : (match o.known with | none => true | some w => bif b then has w a else !has w a) = true := by
    cases c : o.known with
    | none => rfl
    | some w =>
      show (bif b then has w a else !has w a) = true
      rw [h.known w c, has_eq, e]; cases b <;> rfl
  have v := h.value
  have room := h.room
  by_cases m : a ∈ l
  · refine ⟨⟨a :: o.fields, 2 * o.value + 1, o.room, o.known⟩, ?_, ⟨fun x => ?_, ?_, ?_, h.known⟩⟩
    · refine List.mem_append_left _ ?_
      dsimp only
      rw [k true (decide_eq_true m), decide_eq_true m]
      exact List.mem_singleton_self _
    · rw [List.mem_cons, h.fields, List.mem_cons]
      refine ⟨fun h => h.elim (fun e => ⟨.inl e, e ▸ m⟩) fun h => ⟨.inr h.1, h.2⟩, fun h => h.1.imp_right fun d => ⟨d, h.2⟩⟩
    · rw [value_cons, decide_eq_true m, ← v]; rfl
    · rw [List.filter_cons_of_neg (by rw [decide_eq_true m]; exact Bool.false_ne_true)]; exact room
  · rw [List.filter_cons_of_pos (by rw [decide_eq_false m]; rfl), List.length_cons] at few
    refine ⟨⟨o.fields, 2 * o.value, o.room - 1, o.known⟩, ?_, ⟨fun x => ?_, ?_, ?_, h.known⟩⟩
    · refine List.mem_append_right _ ?_
      dsimp only
      have : Nat.beq o.room 0 = false := by
        cases e : Nat.beq o.room 0 with
        | false => rfl
        | true => have := Nat.eq_of_beq_eq_true e; exact False.elim (by omega)
      rw [k false (decide_eq_false m), this, decide_eq_false m]
      exact List.mem_singleton_self _
    · rw [h.fields, List.mem_cons]
      exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left fun e => m (e ▸ h.2), h.2⟩⟩
    · rw [value_cons, decide_eq_false m, ← v]; rfl
    · rw [List.filter_cons_of_pos (by rw [decide_eq_false m]; rfl), List.length_cons]
      show o.room - 1 + _ = 3
      omega

/-- Two faces of one table are the same without both fields. -/
theorem same_rest {ws : List Word} {a c n n' : Nat} (ha : a < 7) (hc : c < 7) (ne : c ≠ a) (h : REP152.Is ws a n) (h' : REP152.Is ws c n') :
    key n' (REP152.named c a) = key n (REP152.named a c) := by
  unfold REP152.named
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · rw [ite_eq_left l, ite_eq_right (by omega)]; exact (fit ha l h h').symm
  · rw [ite_eq_left l, ite_eq_right (by omega)]; exact fit hc l h' h

theorem meets_real {ws : List Word} {coming : List Nat} {a n : Nat} (ha : a < 7) (h : REP152.Is ws a n) :
    ∀ {done : List Nat} {fs : List (Option Face)}, (∀ c ∈ done, c < 7 ∧ c ≠ a) → RealFaces ws (a :: coming) done fs →
      meets fs (done.map fun c => key n (REP152.named a c)) = true
  | [], [], _, _ => rfl
  | _ :: done, none :: _, hd, hf => meets_real (done := done) ha h (fun c hc => hd c (List.mem_cons_of_mem _ hc)) hf
  | c :: done, some f :: fs, hd, ⟨⟨i, e⟩, hf⟩ => by
    obtain ⟨hc, ne⟩ := hd c List.mem_cons_self
    refine Bool.and_eq_true_iff.mpr ⟨?_, meets_real ha h (fun c hc => hd c (List.mem_cons_of_mem _ hc)) hf⟩
    rw [e]
    show Nat.beq (key f.1 (REP152.named c a)) (key n (REP152.named a c)) = true
    rw [same_rest ha hc ne h i]; exact Nat.beq_refl _
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem pass_real {ws : List Word} {coming : List Nat} {a : Nat} : ∀ {done : List Nat} {fs : List (Option Face)},
    RealFaces ws (a :: coming) done fs → RealFaces ws coming done (pass fs)
  | [], [], _ => trivial
  | _ :: done, none :: fs, h => pass_real (done := done) (fs := fs) h
  | _ :: _, some _ :: _, ⟨⟨i, e⟩, h⟩ => ⟨⟨i, congrArg List.tail e⟩, pass_real h⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

section
variable {ws : List Word} {p q r : Word} (N : Named ws p q r) {a : Nat} (ha : a < 7) {done coming : List Nat}
  (hd : ∀ c ∈ done, c < 7 ∧ c ≠ a)
include N ha hd

/-- The face, if one of the lists lacks its field. -/
theorem with_real {s : Word} (e : left a [p, q, r] = [s]) {o : One} (h : RealOne (a :: done) s o) {fs : List (Option Face)}
    (hf : RealFaces ws (a :: coming) done fs) : ∃ x ∈ (levelOf done coming a).with fs o, RealOne (a :: done) s x.1 ∧
      RealFaces ws coming (a :: done) x.2 := by
  have ms := mem_left.mp (e ▸ List.mem_cons_self : s ∈ left a [p, q, r])
  obtain ⟨hs, os⟩ := N.table.clean s ms.1
  obtain ⟨n, hn, i⟩ := labelled_one (face_ranked N ha e) (nodup_map hs fun x _ y _ => lower_inj ha x y) (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [← lowered a ha]
    exact List.mem_map.mpr ⟨x, mem_without.mpr ⟨os x hx, fun e => ms.2 (e ▸ hx)⟩, rfl⟩)
    (by rw [List.length_map]; exact N.long s ms.1)
  have back : (s.map (lower a)).map (raise a) = s := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => raise_lower a ha x (List.mem_range.mp (os x hx)) fun e => ms.2 (e ▸ hx)).trans (List.map_id' s)
  have hr : rowOf done coming a (s.map (lower a)) n ∈ (levelOf done coming a).one := by
    show _ ∈ (kept (one ++ others)).map (rowBy done coming a)
    rw [rows_eq]
    exact (List.mem_map.mpr ⟨_, hn, rfl⟩ : _ ∈ (one ++ others).map fun x => rowOf done coming a x.1 x.2)
  have hv : (rowOf done coming a (s.map (lower a)) n).value = o.value := by
    rw [h.value]; exact congrArg (value · (a :: done)) back
  have hl : (rowOf done coming a (s.map (lower a)) n).list = s := back
  refine ⟨_, mem_sift (x := rowOf done coming a (s.map (lower a)) n) ?_ ?_,
    ⟨h.fields, h.value, h.room, fun w e => (Option.some.inj e).symm.trans hl⟩, ⟨⟨i, rfl⟩, pass_real hf⟩⟩
  · rw [Open.get_eq]
    cases c : (levelOf done coming a).tree.get o.value with
    | none => exact hr
    | some l =>
      obtain ⟨k, hk, rfl⟩ := List.getElem?_eq_some_iff.mp (Tree.get_at c)
      show _ ∈ ((List.range 128).map _)[o.value]
      rw [List.getElem_map, List.getElem_range]
      exact List.mem_filter.mpr ⟨hr, by rw [hv]; exact Nat.beq_refl _⟩
  · refine Bool.and_eq_true_iff.mpr ⟨by rw [hv]; exact Nat.beq_refl _, Bool.and_eq_true_iff.mpr ⟨?_, meet_eq.trans (meets_real ha i hd hf)⟩⟩
    cases c : o.known with
    | none => rfl
    | some w => exact Absent.same_iff.mpr ((h.known w c).trans hl.symm)

/-- **One more field.** -/
theorem next_real {W : Way} (R : Real ws p q r done (a :: coming) W) (order : Ordered p q r (a :: done))
    (few : ∀ s ∈ [p, q, r], ((a :: done).filter fun x => !decide (x ∈ s)).length ≤ 3) :
    ∃ W' ∈ (levelOf done coming a).next W, Real ws p q r (a :: done) coming W' := by
  obtain ⟨p', mp, hp⟩ := adds_real R.p (few p (.head _))
  obtain ⟨q', mq, hq⟩ := adds_real R.q (few q (.tail _ (.head _)))
  obtain ⟨r', mr, hr⟩ := adds_real R.r (few r (.tail _ (.tail _ (.head _))))
  have go {W' : Way} (h : W' ∈ (levelOf done coming a).join W.faces (decide (a ∈ p), p') (decide (a ∈ q), q') (decide (a ∈ r), r')) :
      W' ∈ (levelOf done coming a).next W := by
    refine List.mem_flatMap.mpr ⟨_, mp, List.mem_flatMap.mpr ⟨_, mq, ?_⟩⟩
    rw [show Nat.ble q'.value p'.value = true from Nat.ble_eq_true_of_le (by rw [hq.value, hp.value]; exact order.1)]
    refine List.mem_flatMap.mpr ⟨_, mr, ?_⟩
    rw [show Nat.ble r'.value q'.value = true from Nat.ble_eq_true_of_le (by rw [hr.value, hq.value]; exact order.2)]
    exact h
  have none_ : Real ws p q r (a :: done) coming ⟨p', q', r', none :: pass W.faces⟩ := ⟨hp, hq, hr, pass_real R.faces⟩
  by_cases a₁ : a ∈ p <;> by_cases a₂ : a ∈ q <;> by_cases a₃ : a ∈ r
  · obtain ⟨T, U⟩ := face_tight N ha (by rw [left_cons_not a₁, left_cons_not a₂, left_cons_not a₃]; rfl)
    have L := face_lacks N ha
    rw [left_cons_not a₁, left_cons_not a₂, left_cons_not a₃] at L
    obtain ⟨n, hn, i⟩ := REP152.tight_of T U L
    refine ⟨⟨p', q', r', some (n, (coming.map fun c => key n (REP152.named a c)) ++ tells n a) :: pass W.faces⟩, go ?_,
      ⟨hp, hq, hr, ⟨⟨i, rfl⟩, pass_real R.faces⟩⟩⟩
    rw [decide_eq_true a₁, decide_eq_true a₂, decide_eq_true a₃]
    exact mem_sift (ok := fun x => meet W.faces x.before) (f := fun x => (⟨p', q', r', some x.face :: pass W.faces⟩ : Way)) (x := rowOf done coming a [] n)
      ((rows_eq (l := zero)).symm ▸ List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨n, hn, rfl⟩, rfl⟩) (meet_eq.trans (meets_real ha i hd R.faces))
  · obtain ⟨x, hx, h, hf⟩ := with_real N ha hd (by rw [left_cons_not a₁, left_cons_not a₂, left_cons_of a₃]; rfl) hr R.faces
    refine ⟨⟨p', q', x.1, x.2⟩, go ?_, ⟨hp, hq, h, hf⟩⟩
    rw [decide_eq_true a₁, decide_eq_true a₂, decide_eq_false a₃]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · obtain ⟨x, hx, h, hf⟩ := with_real N ha hd (by rw [left_cons_not a₁, left_cons_of a₂, left_cons_not a₃]; rfl) hq R.faces
    refine ⟨⟨p', x.1, r', x.2⟩, go ?_, ⟨hp, h, hr, hf⟩⟩
    rw [decide_eq_true a₁, decide_eq_false a₂, decide_eq_true a₃]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · exact ⟨_, go (by rw [decide_eq_true a₁, decide_eq_false a₂, decide_eq_false a₃]; exact List.mem_singleton_self _), none_⟩
  · obtain ⟨x, hx, h, hf⟩ := with_real N ha hd (by rw [left_cons_of a₁, left_cons_not a₂, left_cons_not a₃]; rfl) hp R.faces
    refine ⟨⟨x.1, q', r', x.2⟩, go ?_, ⟨h, hq, hr, hf⟩⟩
    rw [decide_eq_false a₁, decide_eq_true a₂, decide_eq_true a₃]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · exact ⟨_, go (by rw [decide_eq_false a₁, decide_eq_true a₂, decide_eq_false a₃]; exact List.mem_singleton_self _), none_⟩
  · exact ⟨_, go (by rw [decide_eq_false a₁, decide_eq_false a₂, decide_eq_true a₃]; exact List.mem_singleton_self _), none_⟩
  · exact ⟨_, go (by rw [decide_eq_false a₁, decide_eq_false a₂, decide_eq_false a₃]; exact List.mem_singleton_self _), none_⟩

end

/-- A list of four fields or more lacks three at most. -/
theorem lacks_few {s : Word} (hs : s.Nodup) (os : ∀ x ∈ s, x ∈ List.range 7) (h₄ : 4 ≤ s.length) {done : List Nat} (hd : done.Nodup)
    (od : ∀ x ∈ done, x < 7) : (done.filter fun x => !decide (x ∈ s)).length ≤ 3 := by
  have n : (s ++ done.filter fun x => !decide (x ∈ s)).Nodup := List.nodup_append.mpr ⟨hs, hd.sublist List.filter_sublist,
    fun x hx y hy e => by
      have := (List.mem_filter.mp hy).2
      rw [← e, decide_eq_true hx] at this; cases this⟩
  have := Cleap.Trace.Obs.length_le_of_nodup n (xs := List.range 7) fun x hx => (List.mem_append.mp hx).elim (os x) fun h =>
    List.mem_range.mpr (od x (List.mem_filter.mp h).1)
  rw [List.length_append, List.length_range] at this
  omega

/-- **Every table has one of the ways to go on.** -/
theorem after_real {ws : List Word} {p q r : Word} (N : Named ws p q r) {later : List Nat} : ∀ {now done : List Nat} {W : Way},
    (now.reverse ++ done).Nodup → (∀ x ∈ now.reverse ++ done, x < 7) → Ordered p q r (now.reverse ++ done) →
      Real ws p q r done (now ++ later) W → ∃ W' ∈ after (levels later done now) W, Real ws p q r (now.reverse ++ done) later W'
  | [], _, W, _, _, _, R => ⟨W, List.mem_singleton_self _, R⟩
  | a :: now, done, W, hn, h₇, order, R => by
    have e : (a :: now).reverse ++ done = now.reverse ++ (a :: done) := by
      rw [List.reverse_cons, List.append_assoc]; rfl
    rw [e] at hn h₇ order ⊢
    have hn' := (List.nodup_append.mp hn).2.1
    have h₇' : ∀ x ∈ a :: done, x < 7 := fun x hx => h₇ x (List.mem_append_right _ hx)
    have order' : Ordered p q r (a :: done) := by
      generalize now.reverse = l at order
      induction l with
      | nil => exact order
      | cons _ _ ih => exact ih order.tail
    obtain ⟨W₁, h₁, R₁⟩ := next_real N (h₇' a List.mem_cons_self) (fun c hc => ⟨h₇' c (List.mem_cons_of_mem _ hc),
      fun e => (List.nodup_cons.mp hn').1 (e ▸ hc)⟩) R order' fun s hs =>
        lacks_few (N.table.clean s hs).1 (N.table.clean s hs).2 (N.long s hs) hn' h₇'
    obtain ⟨W₂, h₂, R₂⟩ := after_real N hn h₇ order R₁
    exact ⟨W₂, List.mem_flatMap.mpr ⟨W₁, h₁, h₂⟩, R₂⟩

theorem nothing_real {ws : List Word} {p q r : Word} {coming : List Nat} : Real ws p q r [] coming nothing := by
  have h (l : Word) : RealOne [] l ⟨[], 0, 3, none⟩ := ⟨fun x => ⟨nofun, fun h => nomatch h.1⟩, rfl, rfl, nofun⟩
  exact ⟨h p, h q, h r, trivial⟩

end Cleap.Tests.REP151B
