import Cleap.Bridge.REP111One
import Cleap.Bridge.REP128Open

/-!
# Cleap.Bridge.REP149Open: the search with an open list, for tables without the empty word (step REP149)

doc/TASK-LEAN-AFTER-1314.md; doc/DESIGN.md D24, D33, Q22. Let the extra lists of a table be the empty one and a list `q` that is
absent. Without the empty tail its words are as step REP111 says (`Lone`): `q` is their only surplus, and the empty word
isn't one of them. The program of step REP128 searches such tables too, as it uses nothing about the empty word. Its proof
is for `Lacks`, where the empty word is there. Here it is for `Lone`. The program itself is imported.

* `Holds`, `Fits`, `Dead`: what a state says about a table, and what a known set says.
* **`walk_sound`**, **`refuted_sound`**: no table is lost.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Alone

open Absent (Word)
open Reuse (Setup Tree inserts lor_bit land_zero code_inj code_lt mem_inserts)
open Bij (Lone)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

section
variable {Z : Setup} (G : Z.Good) {F : Word → Prop} {q : Word} (S : Lone q Z.xs F) (hl : Z.xs.length ≤ Z.long)
  (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ Z.xs)

/-- What a state says: the words `H` are in the table, the state has their bits, and `q` is one of the lists left. -/
structure Holds (Z : Setup) (F : Word → Prop) (q : Word) (H : Word → Prop) (s o : Nat) : Prop where
  /-- The words are in the table. -/
  sub : ∀ v, H v → F v
  /-- A demand has its bit exactly if one of them serves it. -/
  served : ∀ m u, m :: u ∈ Z.words → (s.testBit (Z.code (m :: u)) = true ↔ ∃ v, H v ∧ without m v = u)
  /-- A word has its bit exactly if it is one of them. -/
  known : ∀ v ∈ Z.words, (s.testBit (Z.size + Z.code v) = true ↔ H v)
  /-- The list is left. -/
  open_ : o.testBit (Z.code q) = true

/-- What a state says, for some words. -/
def Fits (Z : Setup) (F : Word → Prop) (q : Word) (s o : Nat) : Prop := ∃ H, Holds Z F q H s o

include G S hl in
theorem in_words {v : Word} (hv : F v) : v ∈ Z.words := word_of G hl (S.word v hv).1 (S.word v hv).2

include G S hl hq oq

omit oq in
theorem clash_sound {H : Word → Prop} {s o : Nat} (h : Holds Z F q H s o) {v : Word} (hv : F v) (new : ¬ H v) {k : Nat} :
    ∀ {l : List Nat}, (∀ m ∈ l, m ∈ Z.xs) → ∀ {o : Nat}, o.testBit (Z.code q) = true →
      (clash s (l.map fun m => (bit (code Z (m :: drop m v)), pick Z (set Z) (sets Z k) (m :: drop m v))) o).testBit
        (Z.code q) = true
  | [], _, _, ho => ho
  | m :: l, hm, o, ho => by
    have sub := fun m h => hm m (List.mem_cons_of_mem _ h)
    have hm := hm m List.mem_cons_self
    have mv := ask_of G hl ((S.word v hv).1) ((S.word v hv).2) hm
    show (when% (Nat.beq (Nat.land s (bit (code Z (m :: drop m v)))) 0) (clash s _ o)
      (when% (Nat.beq (Nat.land o (pick Z (set Z) (sets Z k) (m :: drop m v))) 0) 0 (clash s _ (Nat.land o _))) : Nat).testBit
        _ = true
    rw [drop_eq, code_eq, show sets Z k = Tree.build k (Z.words.map (set Z)) from rfl, pick_eq G mv]
    cases c : Nat.beq (Nat.land s (bit (Z.code (m :: without m v)))) 0 with
    | true => exact clash_sound h hv new sub ho
    | false =>
      have hs : s.testBit (Z.code (m :: without m v)) = true := by
        cases e : s.testBit (Z.code (m :: without m v)) with
        | true => rfl
        | false => rw [land_zero.mpr fun b h₁ h₂ => by rw [bit_iff.mp h₂, e] at h₁; cases h₁] at c; cases c
      obtain ⟨g, hg, e⟩ := (h.served m _ mv).mp hs
      have serves : without m q = without m v := Decidable.byContradiction fun ne =>
        new (S.one m hm g v (h.sub g hg) hv e (fun e' => ne (e'.symm.trans e)) ▸ hg)
      have ho' : (Nat.land o (set Z (m :: without m v))).testBit (Z.code q) = true :=
        Reuse.land_bit.mpr ⟨ho, set_bit.mpr ⟨q, serves ▸ mem_inserts hq, rfl⟩⟩
      show (when% (Nat.beq (Nat.land o (set Z (m :: without m v))) 0) 0 _ : Nat).testBit _ = true
      rw [ne_zero ho']
      refine clash_sound h hv new sub ?_
      show (Nat.land o (pick Z (set Z) (Tree.build k (Z.words.map (set Z))) (m :: drop m v))).testBit _ = true
      rw [drop_eq, pick_eq G mv]
      exact ho'

/-- **A new word of the table leaves the absent list.** -/
theorem left_sound {H : Word → Prop} {s o o' : Nat} (h : Holds Z F q H s o) (ho : o'.testBit (Z.code q) = true)
    {v : Word} (hv : F v) (new : ¬ H v) {k : Nat} : (left s o' (entry Z k v)).testBit (Z.code q) = true := by
  have ho : (Nat.xor o' (Nat.land o' (entry Z k v).own)).testBit (Z.code q) = true := by
    refine xor_land ho ?_
    cases e : (entry Z k v).own.testBit (Z.code q) with
    | false => rfl
    | true =>
      have e := (bit_iff.mp e).trans code_eq
      exact (S.absent
        (code_inj G (word_of G hl hq oq) (in_words G S hl hv) e ▸ hv)).elim
  show (when% (Nat.beq (Nat.land s (entry Z k v).mask) 0) _ (clash s (entry Z k v).asks _) : Nat).testBit _ = true
  cases Nat.beq (Nat.land s (entry Z k v).mask) 0 with
  | true => exact ho
  | false => exact clash_sound G S hl hq h hv new (fun _ h => h) ho

omit hq oq in
theorem Holds.add {H : Word → Prop} {s o o' : Nat} (h : Holds Z F q H s o) {v : Word} (hv : F v)
    (ho : o'.testBit (Z.code q) = true) {k : Nat} : Fits Z F q (Nat.lor s (entry Z k v).mask) o' := by
  have mv := in_words G S hl hv
  refine ⟨fun x => H x ∨ x = v, fun x hx => hx.elim (h.sub x) (· ▸ hv), fun m u hd => ?_, fun x hx => ?_, ho⟩
  · rw [lor_bit, h.served m u hd, mask_bit]
    constructor
    · rintro (⟨x, hx, e⟩ | e | ⟨m', hm', e⟩)
      · exact ⟨x, .inl hx, e⟩
      · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
      · obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (ask_of G hl ((S.word v hv).1) ((S.word v hv).2) hm') e)
        exact ⟨v, .inr rfl, rfl⟩
    · rintro ⟨x, hx | rfl, e⟩
      · exact .inl ⟨x, hx, e⟩
      · exact .inr (.inr ⟨m, (G.only _ hd).2.1 m List.mem_cons_self, by rw [e]⟩)
  · rw [lor_bit, h.known x hx, mask_bit]
    refine or_congr Iff.rfl ⟨fun e => ?_, fun e => .inl (by rw [e])⟩
    rcases e with e | ⟨m', hm', e⟩
    · exact code_inj G hx mv (Nat.add_left_cancel e)
    · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)
        (e ▸ code_lt G (ask_of G hl ((S.word v hv).1) ((S.word v hv).2) hm'))).elim

/-! ### The steps -/

theorem branch_new {H : Word → Prop} {s o : Nat} (h : Holds Z F q H s o) {v : Word} (hv : F v) (new : ¬ H v)
    {k : Nat} {st : Stack} : ∀ {es : List Entry}, entry Z k v ∈ es → Stack.Has (Fits Z F q) (branch s o es st)
  | e :: es, he => by
    rcases List.mem_cons.mp he with rfl | he
    · have L := left_sound G S hl hq oq h h.open_ hv new (k := k)
      exact has_new L (h.add G S hl hv L)
    · exact has_push (branch_new h hv new he)

theorem narrow_sound {H : Word → Prop} {s o : Nat} (h : Holds Z F q H s o) {v : Word} (hv : F v) (new : ¬ H v)
    {k : Nat} {es : List Entry} (he : entry Z k v ∈ es) : (narrow s o es).testBit (Z.code q) = true :=
  union_bit.mpr ⟨_, he, left_sound G S hl hq oq h h.open_ hv new⟩

theorem keeps_sound {H : Word → Prop} {s o o' : Nat} (h : Holds Z F q H s o) (ho : o'.testBit (Z.code q) = true)
    {v : Word} (hv : F v) {k : Nat} : (keeps Z.size s o' (entry Z k v)).testBit (Z.code q) = true := by
  show (when% (Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0) _ _ : Nat).testBit _ = true
  cases c : Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0 with
  | false => exact ho
  | true =>
    refine left_sound G S hl hq oq h ho hv fun hv' => ?_
    refine land_zero.mp c _ ((h.known v (in_words G S hl hv)).mpr hv') (shift_own.mpr ?_)
    rw [code_eq]

/-- **A list that two words of the table leave stays.** -/
theorem twice_sound {H : Word → Prop} {s o o' : Nat} (h : Holds Z F q H s o) (ho : o'.testBit (Z.code q) = true) {k : Nat} :
    ∀ {l : List Word}, ((∃ v ∈ l, F v) → (twice Z.size s o' (l.map (entry Z k))).1.testBit (Z.code q) = true) ∧
      ((∃ v ∈ l, ∃ w ∈ l, v ≠ w ∧ F v ∧ F w) →
        (twice Z.size s o' (l.map (entry Z k))).2.testBit (Z.code q) = true)
  | [] => ⟨fun ⟨_, h, _⟩ => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | x :: l => by
    have ih := twice_sound h ho (k := k) (l := l)
    have K {v : Word} (hv : F v) := keeps_sound G S hl hq oq h ho hv (k := k)
    refine ⟨fun ⟨v, hv, h'⟩ => lor_bit.mpr ?_, fun ⟨v, hv, w, hw, ne, h₁, h₂⟩ => lor_bit.mpr ?_⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact .inl (K h')
      · exact .inr (ih.1 ⟨v, hv, h'⟩)
    · rcases List.mem_cons.mp hv with rfl | hv
      · have hw := (List.mem_cons.mp hw).resolve_left fun e => ne e.symm
        exact .inl (Reuse.land_bit.mpr ⟨K h₁, ih.1 ⟨w, hw, h₂⟩⟩)
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact .inl (Reuse.land_bit.mpr ⟨K h₂, ih.1 ⟨v, ‹v ∈ l›, h₁⟩⟩)
        · exact .inr (ih.2 ⟨v, ‹v ∈ l›, w, hw', ne, h₁, h₂⟩)

omit G hl hq oq in
/-- A demand that `q` serves has two words. -/
theorem two_words {m : Nat} (hm : m ∈ Z.xs) {u : Word} (e : without m q = u) :
    ∃ v ∈ u :: inserts m u, ∃ w ∈ u :: inserts m u, v ≠ w ∧ F v ∧ F w := by
  obtain ⟨v, w, hv, hw, ne, e₁, e₂⟩ := S.two m hm
  exact ⟨v, (e₁.trans e) ▸ mem_inserts (S.word v hv).1, w, (e₂.trans e) ▸ mem_inserts (S.word w hw).1, ne, hv, hw⟩

/-- What a known number says: its words can't all be in the table. -/
def Dead (Z : Setup) (F : Word → Prop) (b : Nat) : Prop :=
  (∀ v ∈ Z.words, b.testBit (Z.size + Z.code v) = true → F v) → False

/-- A step at a demand. -/
theorem step_sound {H : Word → Prop} {s o : Nat} (h : Holds Z F q H s o) {k n : Nat} {r : Row}
    (hr : (rows Z k).get n = some r) :
    ((Nat.lor (Nat.xor o (Nat.land o r.set)) (twice Z.size s (Nat.land o r.set) r.words).2).testBit (Z.code q) = true) ∧
    (Nat.beq (Nat.land s r.one) 0 = true → (narrow s o r.words).testBit (Z.code q) = true ∧
      ∀ t, Stack.Has (Fits Z F q) (branch s o r.words t)) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Tree.of_get hr)
  match d, hd with
  | [], _ =>
    have e₁ : (row Z k []).set = 0 := rfl
    have e₂ : (row Z k []).words = [⟨0, 0, []⟩] := rfl
    have L : (left s o ⟨0, 0, []⟩).testBit (Z.code q) = true := by
      have ho : (Nat.xor o (Nat.land o 0)).testBit (Z.code q) = true := xor_land h.open_ (Nat.zero_testBit _)
      show (when% (Nat.beq (Nat.land s 0) 0) _ _ : Nat).testBit _ = true
      cases Nat.beq (Nat.land s 0) 0 <;> exact ho
    rw [e₁, e₂]
    refine ⟨lor_bit.mpr (.inl (xor_land h.open_ (Nat.zero_testBit _))), fun _ => ⟨lor_bit.mpr (.inl L), fun t => ?_⟩⟩
    refine has_new L ?_
    show Fits Z F q (Nat.lor s 0) _
    rw [show Nat.lor s 0 = s from Nat.or_zero s]
    exact ⟨H, h.sub, h.served, h.known, L⟩
  | m :: u, hd =>
    obtain ⟨hn, hin, _⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
    have hm : m ∈ Z.xs := hin m List.mem_cons_self
    have hs : ∀ x ∈ u, x ∈ Z.xs ∧ x ≠ m := fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
    rw [row_eq G hl hd]
    refine ⟨lor_bit.mpr ?_, fun free => ?_⟩
    · cases c : (set Z (m :: u)).testBit (Z.code q) with
      | false => exact .inl (xor_land h.open_ c)
      | true =>
        obtain ⟨w, hw, e⟩ := set_bit.mp c
        have mq := word_of G hl hq oq
        have e : without m q = u := by
          obtain rfl := code_inj G mq (word_of G hl (of_inserts hmu hu hw).1 fun x hx =>
            ((of_inserts hmu hu hw).2 x hx).elim (· ▸ hm) fun h => (hs x h).1) e
          exact without_inserts hmu hw
        exact .inr ((twice_sound G S hl hq oq h (Reuse.land_bit.mpr ⟨h.open_, c⟩)).2 (two_words S hm e))
    · obtain ⟨v, hv, rfl⟩ := S.some m hm u hu hs
      have new : ¬ H v := fun c => land_zero.mp free _ ((h.served m _ hd).mpr ⟨v, c, rfl⟩) (bit_iff.mpr rfl)
      have he : entry Z k v ∈ (without m v :: inserts m (without m v)).map (entry Z k) :=
        List.mem_map_of_mem (mem_inserts ((S.word v hv).1))
      exact ⟨narrow_sound G S hl hq oq h hv new he, fun t => branch_new G S hl hq oq h hv new he⟩

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {k : Nat} {known : Tree Nat} (hk : ∀ n b, known.get n = some b → Dead Z F b) :
    ∀ {cs : List Nat} {st : Stack}, walk Z.size (rows Z k) known cs st = true → ¬ Stack.Has (Fits Z F q) st
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons s o t, h => by
    have ih {st : Stack} := walk_sound (k := k) hk (cs := cs) (st := st)
    replace h : (when% (Nat.beq (Nat.land c 3) 3)
        (Option.rec (motive := fun _ => Bool) false (fun b => when% (Nat.beq (Nat.land s b) b)
          (walk Z.size (rows Z k) known cs t) false) (get known (Nat.shiftRight c 2)))
        (Option.rec (motive := fun _ => Bool) false (fun r =>
          when% (Nat.beq (Nat.land c 3) 2)
            (walk Z.size (rows Z k) known cs ((fun n => when% (Nat.beq n 0) t (.cons s n t))
              (Nat.lor (Nat.xor o (Nat.land o r.set)) (twice Z.size s (Nat.land o r.set) r.words).2)))
            (when% (Nat.beq (Nat.land s r.one) 0)
              (when% (Nat.beq (Nat.land c 3) 0) (walk Z.size (rows Z k) known cs (branch s o r.words t))
                (walk Z.size (rows Z k) known cs ((fun n => when% (Nat.beq n 0) t (.cons s n t)) (narrow s o r.words))))
              false))
          (get (rows Z k) (Nat.shiftRight c 2))) : Bool) = true := h
    rw [get_eq, get_eq] at h
    intro hs
    cases c₃ : Nat.beq (Nat.land c 3) 3 with
    | true =>
      rw [c₃] at h
      cases e : known.get (Nat.shiftRight c 2) with
      | none => rw [e] at h; cases h
      | some b =>
        rw [e] at h
        replace h : (when% (Nat.beq (Nat.land s b) b) (walk Z.size (rows Z k) known cs t) false : Bool) = true := h
        cases c₄ : Nat.beq (Nat.land s b) b with
        | false => rw [c₄] at h; cases h
        | true =>
          rw [c₄] at h
          rcases hs with ⟨H, hs⟩ | hs
          · refine hk _ b e fun v hv hb => hs.sub v ((hs.known v hv).mp ?_)
            rw [← Nat.eq_of_beq_eq_true c₄] at hb
            exact (Reuse.land_bit.mp hb).1
          · exact ih h hs
    | false =>
      rw [c₃] at h
      cases e : (rows Z k).get (Nat.shiftRight c 2) with
      | none => rw [e] at h; cases h
      | some r =>
        rw [e] at h
        cases c₂ : Nat.beq (Nat.land c 3) 2 with
        | true =>
          rw [c₂] at h
          refine ih h ?_
          rcases hs with ⟨H, hs⟩ | hs
          · have L := (step_sound G S hl hq oq hs e).1
            exact has_new L ⟨H, hs.sub, hs.served, hs.known, L⟩
          · exact has_push hs
        | false =>
          rw [c₂] at h
          replace h : (when% (Nat.beq (Nat.land s r.one) 0) _ false : Bool) = true := h
          cases c₁ : Nat.beq (Nat.land s r.one) 0 with
          | false => rw [c₁] at h; cases h
          | true =>
            rw [c₁] at h
            cases c₀ : Nat.beq (Nat.land c 3) 0 with
            | true =>
              rw [c₀] at h
              refine ih h ?_
              rcases hs with ⟨H, hs⟩ | hs
              · exact ((step_sound G S hl hq oq hs e).2 c₁).2 t
              · exact branch_old hs
            | false =>
              rw [c₀] at h
              refine ih h ?_
              rcases hs with ⟨H, hs⟩ | hs
              · have L := ((step_sound G S hl hq oq hs e).2 c₁).1
                exact has_new L ⟨H, hs.sub, hs.served, hs.known, L⟩
              · exact has_push hs

theorem load_sound {k : Nat} {go : Nat → Nat → Bool} (hg : ∀ s o, go s o = true → ¬ Fits Z F q s o) :
    ∀ {l : List Nat} {s o : Nat}, (∀ v ∈ Z.words, Z.code v ∈ l → F v) → load Z.size (entries Z k) go l s o = true →
      ¬ Fits Z F q s o
  | [], s, o, _, h => hg s o h
  | n :: l, s, o, hw, h => by
    have ih {s o : Nat} := load_sound (k := k) hg (l := l) (s := s) (o := o) fun v hv h => hw v hv (List.mem_cons_of_mem _ h)
    replace h : (Option.rec (motive := fun _ => Bool) (load Z.size (entries Z k) go l s o) (fun e =>
      when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own Z.size)) 0)
        (load Z.size (entries Z k) go l (Nat.lor s e.mask) (left s o e)) (load Z.size (entries Z k) go l s o))
      (get (entries Z k) n) : Bool) = true := h
    rw [get_eq] at h
    cases e : (entries Z k).get n with
    | none => rw [e] at h; exact ih h
    | some x =>
      rw [e] at h
      obtain ⟨v, hv, rfl, rfl⟩ : ∃ v ∈ Z.words, Z.code v = n ∧ entry Z k v = x := by
        have h := Tree.get_at e
        rw [List.getElem?_map] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        have mv := List.mem_of_getElem? hv
        have a : (Z.words.map Z.code)[n]? = some (Z.code v) := by rw [List.getElem?_map, hv]; rfl
        rw [G.apart] at a
        obtain ⟨hn, a⟩ := List.getElem?_eq_some_iff.mp a
        rw [List.getElem_range] at a
        exact ⟨v, mv, a.symm, rfl⟩
      replace h : (when% (Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0) _ _ : Bool) = true := h
      cases c : Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0 with
      | false => rw [c] at h; exact ih h
      | true =>
        rw [c] at h
        rintro ⟨H, T⟩
        have mw := hw v hv List.mem_cons_self
        have new : ¬ H v := fun hv' => land_zero.mp c _ ((T.known v hv).mpr hv') (shift_own.mpr (by rw [code_eq]))
        exact ih h (T.add G S hl mw (left_sound G S hl hq oq T T.open_ mw new))

theorem starts_sound {k : Nat} {known : Tree Nat} (hk : ∀ n b, known.get n = some b → Dead Z F b) {cs : List Nat}
    {s o : Nat} (T : Fits Z F q s o) : ∀ {starts : List (List Nat)} {st : Stack},
    (List.rec (motive := fun _ => Stack → Bool) (walk Z.size (rows Z k) known cs) (fun l _ next st =>
      load Z.size (entries Z k) (fun s o => next (.cons s o st)) l s o) starts st : Bool) = true →
    ¬ Stack.Has (Fits Z F q) st ∧ ∀ l ∈ starts, ¬ ∀ v ∈ Z.words, Z.code v ∈ l → F v
  | [], _, h => ⟨walk_sound G S hl hq oq hk h, nofun⟩
  | l :: starts, st, h => by
    have ih {s o : Nat} := starts_sound (k := k) (cs := cs) hk T (starts := starts) (st := .cons s o st)
    obtain ⟨s', o', h'⟩ := load_ends h
    refine ⟨fun hs => (ih h').1 (.inr hs), fun l' hl' hw => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact load_sound G S hl hq oq (fun _ _ h T => (ih h).1 (.inl T)) hw h T
    · exact (ih h').2 l' hl' hw

omit G S hl hq oq in
/-- **No table that lacks a list of the set `o` has the words `sure` and all of one of the starts.** -/
theorem refuted_sound (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {k o : Nat} {known : Tree Nat} {sure : List Nat}
    {starts : List (List Nat)} {cs : List Nat} (h : refuted Z k known o sure starts cs = true) {F : Word → Prop} {q : Word}
    (S : Lone q Z.xs F) (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ Z.xs) (ho : o.testBit (Z.code q) = true)
    (hk : ∀ n b, known.get n = some b → Dead Z F b) (hs : ∀ v ∈ Z.words, Z.code v ∈ sure → F v) :
    ∀ l ∈ starts, ¬ ∀ v ∈ Z.words, Z.code v ∈ l → F v := fun l hl' hw =>
  load_sound G S hl hq oq (fun _ _ h T => (starts_sound G S hl hq oq hk T h).2 l hl' hw) hs h
    ⟨fun _ => False, nofun, fun m u _ => ⟨fun h => (by rw [Nat.zero_testBit] at h; cases h), fun ⟨_, h, _⟩ => h.elim⟩,
      fun v _ => ⟨fun h => (by rw [Nat.zero_testBit] at h; cases h), False.elim⟩, ho⟩

omit G S hl hq oq in
/-- So the bits of these words are a known set. -/
theorem dead_of {l : List Nat} {F : Word → Prop} (h : ¬ ∀ v ∈ Z.words, Z.code v ∈ l → F v) : Dead Z F (owns Z.size l) :=
  fun hb => h fun v hv hl => hb v hv (union_bit (f := fun w => bit (Nat.add Z.size w)) |>.mpr ⟨_, hl, bit_iff.mpr rfl⟩)

end

end Cleap.Trace.Obs.FieldsEnv.Open.Alone
