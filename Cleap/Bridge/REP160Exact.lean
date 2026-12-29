import Cleap.Bridge.REP141Faces
import Cleap.Bridge.REP149Names

/-!
# Cleap.Bridge.REP160Exact: a search with exact counts, for tables whose absent words are known (step REP160)

doc/TASK-LEAN-AFTER-1379.md; doc/DESIGN.md D24, D33, Q22. A *demand* is a field `m` and a word `u` without it. A word *serves* it if it
is `u` once `m` is taken out. If a table lacks the words `gs`, a demand has one word, and one more for each word of `gs` that serves it.

* **`Counts gs xs F`**: this says it for any number of absent words. `counts_of`: a table whose extra words are the empty one
  and `gs` gives one, without its empty word. `counts_two`: the case of two absent words (`With₀`). `counts_exact`: so does `Exact` of step REP149, with one absent word.
* **`refuted`**: the search, for demands of at most two words (`Apart`). A state has two numbers. The first has a bit for each word that
  is known, and for each demand that is *full*. The second has a bit for each demand that is *full after one more word*. So a new
  word makes exactly those of its demands full whose bit is in the second number: no other step looks at the counts.
* A certificate is a list of demands. At each of them the search goes on with each word that can serve it. A word can't if one
  of its demands is full. Nothing relies on the certificate.
* **`refuted_sound`**: if the search ends, no such table has all words of the start.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Exactly

open Absent (Word)
open Reuse (Setup Tree inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)
open Bij (perm_front)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The search -/

/-- One state for each word that can still be added. -/
noncomputable def branch (s f : Nat) (es : List Entry) (st : Stack) : Stack :=
  List.rec st (fun e _ st => when% (Nat.beq (Nat.land s e.mask) 0)
    (.cons (Nat.lor s (Nat.land e.mask f)) (Nat.lor f e.mask) st) st) es

/-- **The search.** The certificate has the numbers of the demands. The search ends well if no state is left. -/
noncomputable def walk (rows : Tree Open.Row) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => Stack.rec true (fun _ _ _ _ => false) st)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun s f t _ =>
      Option.rec (motive := fun _ => Bool) false (fun r =>
        when% (Nat.beq (Nat.land s r.one) 0) (next (branch s f r.words t)) false) (get rows c)) st) cs

/-- Goes on with the state that has some more words. They must fit. -/
noncomputable def load (entry : Word → Entry) (go : Nat → Nat → Bool) (ws : List Word) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) go (fun w _ next s f =>
    (fun e : Entry => when% (Nat.beq (Nat.land s e.mask) 0)
      (next (Nat.lor s (Nat.land e.mask f)) (Nat.lor f e.mask)) false) (entry w)) ws

section
variable (Z : Setup) (k : Nat)

/-- The bits of the absent words. -/
noncomputable def shut (gs : List Word) : Nat := List.rec 0 (fun g _ n => Nat.lor (bit (Nat.add Z.size (code Z g))) n) gs

/-- The bits of the demands that they serve. -/
noncomputable def asked (gs : List Word) : Nat :=
  List.rec 0 (fun g _ n => Nat.lor (List.rec 0 (fun m _ s => Nat.lor (bit (code Z (m :: Open.drop m g))) s) Z.xs) n) gs

/-- The bits of all words, and of the other demands: one word is enough for these. -/
noncomputable def single (gs : List Word) : Nat :=
  (fun a => Nat.xor a (Nat.land a (asked Z gs))) (Nat.pred (bit (Nat.add Z.size Z.size)))

/-- **Whether the certificate shows that no table without the words `gs` has all words `ws`.** -/
noncomputable def refuted (gs ws : List Word) (cs : List Nat) : Bool :=
  load (pick Z (entry Z k) (entries Z k)) (fun s f => walk (rows Z k) cs (.cons s f .nil)) ws (shut Z gs) (single Z gs)

end

/-! ## Tables by their counts -/

section
variable {α : Type} [DecidableEq α]

/-- **Exact counts**: the table lacks the words `gs`, and each demand has one word, and one more for each word of `gs` that
serves it. -/
structure Counts (gs : List (List α)) (xs : List α) (F : List α → Prop) : Prop where
  /-- The words have no letter twice, and letters of `xs` only. -/
  word : ∀ w, F w → w.Nodup ∧ ∀ x ∈ w, x ∈ xs
  /-- The words `gs` aren't there. -/
  gone : ∀ g ∈ gs, ¬ F g
  /-- The words that serve a demand, and their number. -/
  each : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → ∃ l : List (List α), l.Nodup ∧
    (∀ w, w ∈ l ↔ F w ∧ without m w = u) ∧ l.length = (gs.filter fun g => decide (without m g = u)).length + 1

/-- If nothing passes, nothing is left. -/
theorem filter_none {β : Type} {p : β → Bool} : ∀ {l : List β}, (∀ x ∈ l, ¬ p x = true) → l.filter p = []
  | [], _ => rfl
  | x :: _, h => by
    rw [List.filter_cons, ite_eq_right (h x List.mem_cons_self)]
    exact filter_none fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- How often one value is in a list without repetitions. -/
theorem once_length {β : Type} [DecidableEq β] {u : β} : ∀ {l : List β}, l.Nodup → u ∈ l →
    (l.filter fun x => decide (x = u)).length = 1
  | x :: l, hn, hu => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    rw [List.filter_cons]
    by_cases e : x = u
    · subst e
      rw [ite_eq_left (decide_eq_true rfl), List.length_cons, filter_none fun y hy (h : decide (y = x) = true) => hx (of_decide_eq_true h ▸ hy)]
      rfl
    · rw [ite_eq_right fun h => e (of_decide_eq_true h)]
      exact once_length hn ((List.mem_cons.mp hu).resolve_left fun h => e h.symm)

/-- Only the first `x` is taken out. -/
theorem erase_front {β : Type} [BEq β] [LawfulBEq β] {x : β} {l : List β} : (x :: l).erase x = l := by
  rw [List.erase_cons, beq_self_eq_true]; rfl

/-- Another word is still there without `x`. -/
theorem still_there {β : Type} [BEq β] [LawfulBEq β] {x y : β} : ∀ {l : List β}, y ∈ l → y ≠ x → y ∈ l.erase x
  | z :: l, h, ne => by
    rw [List.erase_cons]
    cases e : z == x with
    | true => exact (List.mem_cons.mp h).resolve_left fun e' => ne (e'.trans (eq_of_beq e))
    | false => exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (still_there h ne)

/-- And `x` isn't. -/
theorem not_erased {β : Type} [BEq β] [LawfulBEq β] {x : β} {l : List β} (hn : l.Nodup) : x ∉ l.erase x := fun h =>
  (List.nodup_cons.mp ((perm_front (List.mem_of_mem_erase h)).nodup_iff.mp hn)).1 h

/-- **A table whose extra words are the empty one and the absent words `gs`.** Without the empty word its counts are exact. -/
theorem counts_of {ws gs : List (List α)} {xs : List α} (S : Rest.Surplus ws xs ([] :: gs)) (hx : xs.Nodup) (h₀ : xs ≠ [])
    (hd : ws.Nodup) (a : ∀ g ∈ gs, g ∉ ws) : Counts gs xs (· ∈ ws.erase []) := by
  obtain ⟨_, he, _⟩ := Support.Glued.empty_once (rs := [] :: gs) S.all hx hd S.nodup h₀ List.mem_cons_self
  have f := perm_front he
  have all {w : List α} (h : w ∈ ws.erase []) : w ∈ ws := f.mem_iff.mpr (List.mem_cons_of_mem _ h)
  have n := (List.nodup_cons.mp (f.nodup_iff.mp hd)).2
  refine ⟨fun w hw => ⟨S.nodup w (all hw), S.over w (all hw)⟩, fun g hg h => a g hg (all h), fun m hm u hu hs =>
    ⟨(ws.erase []).filter fun w => decide (without m w = u), n.sublist List.filter_sublist, fun w => ?_, ?_⟩⟩
  · rw [List.mem_filter, decide_eq_true_iff]
  · have p : ((ws.erase []).map (without m)).Perm (gs.map (without m) ++ Extra.targets xs m) :=
      ((f.map _).symm.trans (S.all m hm)).cons_inv
    have p := (p.filter fun x => decide (x = u)).length_eq
    rw [List.filter_append, List.length_append, once_length (Extra.targets_nodup hx m) (Extra.mem_targets.mpr ⟨hu, hs⟩),
      List.filter_map, List.filter_map, List.length_map, List.length_map] at p
    exact p

/-- **A table whose extra words are the empty one and two absent words.** -/
theorem counts_two {ws : List (List α)} {xs p q : List α} (h : Rest.With₀ ws xs p q) (hx : xs.Nodup) (h₀ : xs ≠ []) :
    Counts [p, q] xs (· ∈ ws.erase []) :=
  have e : [p, q, []].Perm [[], p, q] := ((List.Perm.swap ..).cons p).trans (List.Perm.swap ..)
  counts_of ⟨h.surplus.nodup, h.surplus.over, fun m hm => (h.surplus.all m hm).trans ((e.map _).append_right _)⟩ hx h₀ h.distinct
    fun _ hg => (List.mem_cons.mp hg).elim (· ▸ h.absent.1) fun hg => List.mem_singleton.mp hg ▸ h.absent.2

/-- **A table of step REP149**, with one absent word. -/
theorem counts_exact {p xs : List α} {F : List α → Prop} (h : Bij.Exact p xs F) : Counts [p] xs F := by
  refine ⟨h.lone.word, fun g hg => List.mem_singleton.mp hg ▸ h.lone.absent, fun m hm u hu hs => ?_⟩
  rw [List.filter_cons, List.filter_nil]
  by_cases e : without m p = u
  · subst e
    rw [ite_eq_left (decide_eq_true rfl)]
    obtain ⟨w, v, hw, hv, ne, e₁, e₂⟩ := h.lone.two m hm
    refine ⟨[w, v], List.nodup_cons.mpr ⟨fun h => ne (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨nofun, .nil⟩⟩,
      fun x => ⟨fun hx => ?_, fun ⟨hx, e⟩ => ?_⟩, rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hw, e₁⟩
      · exact List.mem_singleton.mp hx ▸ ⟨hv, e₂⟩
    · by_cases a : x = w
      · exact a ▸ List.mem_cons_self
      by_cases b : x = v
      · exact b ▸ List.mem_cons_of_mem _ List.mem_cons_self
      exact (h.few m hm w v x hw hv hx ne (Ne.symm a) (Ne.symm b) e₁ e₂ e).elim
  · rw [ite_eq_right fun h => e (of_decide_eq_true h)]
    obtain ⟨w, hw, e'⟩ := h.lone.some m hm u hu hs
    refine ⟨[w], List.nodup_cons.mpr ⟨nofun, .nil⟩, fun x => ⟨fun hx => List.mem_singleton.mp hx ▸ ⟨hw, e'⟩, fun ⟨hx, e₂⟩ => ?_⟩, rfl⟩
    exact List.mem_singleton.mpr (h.lone.one m hm x w hx hw (e₂.trans e'.symm) fun e₃ => e (e₃.symm.trans e₂))

/-- **No two absent words serve the same demand.** So each demand has one word or two. -/
def Apart (gs : List (List α)) (xs : List α) : Prop := ∀ m ∈ xs, (gs.map (without m)).Nodup

instance {gs : List (List α)} {xs : List α} : Decidable (Apart gs xs) := inferInstanceAs (Decidable (∀ m ∈ xs, _))

namespace Counts

variable {gs : List (List α)} {xs : List α} {F : List α → Prop} (S : Counts gs xs F) {m : α} (hm : m ∈ xs) {u : List α}
  (hu : u.Nodup) (hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m)
include S hm hu hs

omit hm hu hs in
/-- Each letter alone is a word, if the empty word isn't there. -/
theorem letter (h₀ : ¬ F []) {x : α} (hx : x ∈ xs) : F [x] := by
  obtain ⟨l, _, mem, len⟩ := S.each x hx [] .nil nofun
  match l, mem, len with
  | [], _, len => cases len
  | w :: _, mem, _ =>
    obtain ⟨hw, e⟩ := (mem w).mp List.mem_cons_self
    have only : ∀ y ∈ w, y = x := fun y hy => Decidable.byContradiction fun n => by
      have := mem_without.mpr ⟨hy, n⟩
      rw [e] at this; cases this
    match w, hw, only with
    | [], hw, _ => exact (h₀ hw).elim
    | [y], hw, only => exact only y List.mem_cons_self ▸ hw
    | y :: z :: _, hw, only =>
      exact ((List.nodup_cons.mp (S.word _ hw).1).1 ((only y List.mem_cons_self).trans
        (only z (List.mem_cons_of_mem _ List.mem_cons_self)).symm ▸ List.mem_cons_self)).elim

/-- A demand that no absent word serves has one word. -/
theorem one (no : ∀ g ∈ gs, without m g ≠ u) {v w : List α} (hv : F v ∧ without m v = u) (hw : F w ∧ without m w = u) : v = w := by
  obtain ⟨l, _, mem, len⟩ := S.each m hm u hu hs
  rw [filter_none fun g hg h => no g hg (of_decide_eq_true h)] at len
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  rw [List.mem_singleton.mp ((mem v).mpr hv), List.mem_singleton.mp ((mem w).mpr hw)]

/-- A demand that an absent word serves has two. -/
theorem two {g : List α} (hg : g ∈ gs) (e : without m g = u) :
    ∃ v w, (F v ∧ without m v = u) ∧ (F w ∧ without m w = u) ∧ v ≠ w := by
  obtain ⟨l, hn, mem, len⟩ := S.each m hm u hu hs
  have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, decide_eq_true e⟩ : g ∈ gs.filter fun g => decide (without m g = u))
  match l, hn, mem, len with
  | [], _, _, len => cases len
  | [_], _, _, len => rw [← Nat.succ.inj len] at pos; cases pos
  | v :: w :: l, hn, mem, _ =>
    exact ⟨v, w, (mem v).mp List.mem_cons_self, (mem w).mp (List.mem_cons_of_mem _ List.mem_cons_self),
      fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self)⟩

/-- No demand has three. -/
theorem few (hg : Apart gs xs) {a b c : List α} (ha : F a ∧ without m a = u) (hb : F b ∧ without m b = u)
    (hc : F c ∧ without m c = u) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  obtain ⟨l, _, mem, len⟩ := S.each m hm u hu hs
  have h := length_le_of_nodup (List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim ab fun h => ac (List.mem_singleton.mp h),
    List.nodup_cons.mpr ⟨fun h => bc (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨nofun, .nil⟩⟩⟩ : [a, b, c].Nodup) (xs := l) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (mem _).mpr ha
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (mem _).mpr hb
      · exact List.mem_singleton.mp hx ▸ (mem _).mpr hc
  have r : (gs.filter fun g => decide (without m g = u)).length ≤ 1 := by
    have n : (((gs.map (without m)).filter fun x => decide (x = u))).Nodup := (hg m hm).sublist List.filter_sublist
    have := length_le_of_nodup n (xs := [u]) fun x hx => List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
    rwa [List.filter_map, List.length_map] at this
  rw [len] at h
  exact absurd (Nat.le_trans (show 3 ≤ _ from h) (Nat.succ_le_succ r)) (by decide)

end Counts

end

/-! ## Nothing is lost -/

section
variable {Z : Setup} (G : Z.Good) {gs : List Word} {F : Word → Prop} (S : Counts gs Z.xs F) (hl : Z.xs.length ≤ Z.long)
  (hg : Apart gs Z.xs)

/-- What a state says, for the known words `H`. -/
structure Holds (Z : Setup) (F : Word → Prop) (H : Word → Prop) (s f : Nat) : Prop where
  /-- The second number has the bit of each word. -/
  own : ∀ v ∈ Z.words, f.testBit (Z.size + Z.code v) = true
  /-- The first number has those of the known words, and no other word of the table. -/
  known : ∀ v ∈ Z.words, F v → (s.testBit (Z.size + Z.code v) = true ↔ H v)
  /-- A demand with its bit is full. -/
  full : ∀ m u, m :: u ∈ Z.words → s.testBit (Z.code (m :: u)) = true → ∀ w, F w → without m w = u → H w
  /-- One without it has another word. -/
  more : ∀ m u, m :: u ∈ Z.words → s.testBit (Z.code (m :: u)) = false → ∃ w, F w ∧ without m w = u ∧ ¬ H w
  /-- A demand with its bit in the second number has one more word at most. -/
  last : ∀ m u, m :: u ∈ Z.words → f.testBit (Z.code (m :: u)) = true → ∀ v w, F v → F w → without m v = u → without m w = u →
    ¬ H v → ¬ H w → v = w
  /-- One without it has two more. -/
  two : ∀ m u, m :: u ∈ Z.words → f.testBit (Z.code (m :: u)) = false → ∃ v w, F v ∧ F w ∧ without m v = u ∧ without m w = u ∧
    ¬ H v ∧ ¬ H w ∧ v ≠ w

/-- What a state says, for some words. -/
def Fits (Z : Setup) (F : Word → Prop) (s f : Nat) : Prop := ∃ H, Holds Z F H s f

include G in
/-- The parts of a demand. -/
theorem parts {m : Nat} {u : Word} (h : m :: u ∈ Z.words) : m ∈ Z.xs ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ Z.xs ∧ x ≠ m := by
  obtain ⟨hn, hin, _⟩ := G.only _ h
  obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
  exact ⟨hin m List.mem_cons_self, hu, fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩⟩

include G hl in
theorem ask_bit {k m : Nat} {u w : Word} (hd : m :: u ∈ Z.words) (hw : w ∈ Z.words) :
    (entry Z k w).mask.testBit (Z.code (m :: u)) = true ↔ without m w = u := by
  obtain ⟨hn, ho, _⟩ := G.only _ hw
  rw [Open.mask_bit]
  constructor
  · rintro (e | ⟨m', hm', e⟩)
    · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (Open.ask_of G hl hn ho hm') e)
      rfl
  · rintro rfl
    exact .inr ⟨m, (parts G hd).1, rfl⟩

include G hl in
theorem word_bit {k : Nat} {v w : Word} (hv : v ∈ Z.words) (hw : w ∈ Z.words) :
    (entry Z k w).mask.testBit (Z.size + Z.code v) = true ↔ v = w := by
  obtain ⟨hn, ho, _⟩ := G.only _ hw
  rw [Open.mask_bit]
  constructor
  · rintro (e | ⟨m', hm', e⟩)
    · exact code_inj G hv hw (Nat.add_left_cancel e)
    · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G (Open.ask_of G hl hn ho hm'))).elim
  · rintro rfl
    exact .inl rfl

include G S hl in
theorem in_words {v : Word} (hv : F v) : v ∈ Z.words := Open.word_of G hl (S.word v hv).1 (S.word v hv).2

include G S hl in
/-- **A word of the table that isn't known fits.** -/
theorem Holds.free {H : Word → Prop} {s f : Nat} (h : Holds Z F H s f) {v : Word} (hv : F v) (new : ¬ H v) {k : Nat} :
    Nat.beq (Nat.land s (entry Z k v).mask) 0 = true := land_zero.mpr fun b hs hb => by
  have mv := in_words G S hl hv
  rcases Open.mask_bit.mp hb with rfl | ⟨m, hm, rfl⟩
  · exact new ((h.known v mv hv).mp hs)
  · exact new (h.full m _ (Open.ask_of G hl (S.word v hv).1 (S.word v hv).2 hm) hs v hv rfl)

include G S hl hg in
/-- **One more word.** -/
theorem Holds.add {H : Word → Prop} {s f : Nat} (h : Holds Z F H s f) {v : Word} (hv : F v) (new : ¬ H v) {k : Nat} :
    Holds Z F (fun x => H x ∨ x = v) (Nat.lor s (Nat.land (entry Z k v).mask f)) (Nat.lor f (entry Z k v).mask) := by
  have mv := in_words G S hl hv
  have not {a : Nat} {b : Nat} : (Nat.lor a b).testBit = fun i => a.testBit i || b.testBit i := by
    funext i; exact Nat.testBit_or ..
  have off {a b i : Nat} (c : (Nat.lor a b).testBit i = false) : a.testBit i = false ∧ b.testBit i = false :=
    Bool.or_eq_false_iff.mp ((Nat.testBit_or ..).symm.trans c)
  refine ⟨fun x hx => lor_bit.mpr (.inl (h.own x hx)), fun x hx fx => ?_, fun m u hd c w hw e => ?_, fun m u hd c => ?_,
    fun m u hd c x y hx hy ex ey nx ny => ?_, fun m u hd c => ?_⟩
  · rw [lor_bit, land_bit, h.known x hx fx, word_bit G hl hx mv]
    exact or_congr Iff.rfl ⟨And.left, fun e => ⟨e, h.own x hx⟩⟩
  · rcases lor_bit.mp c with c | c
    · exact .inl (h.full m u hd c w hw e)
    · obtain ⟨c, c'⟩ := land_bit.mp c
      by_cases o : w = v
      · exact .inr o
      have : Decidable (H w) := decidable_of_iff _ (h.known w (in_words G S hl hw) hw)
      exact .inl (Decidable.byContradiction fun n => o (h.last m u hd c' w v hw hv e ((ask_bit G hl hd mv).mp c) n new))
  · obtain ⟨c, c'⟩ := off c
    cases i : (entry Z k v).mask.testBit (Z.code (m :: u)) with
    | false =>
      obtain ⟨w, hw, e, n⟩ := h.more m u hd c
      refine ⟨w, hw, e, fun h' => h'.elim n fun e' => ?_⟩
      rw [(ask_bit G hl hd mv).mpr (e' ▸ e)] at i; cases i
    | true =>
      have c' : f.testBit (Z.code (m :: u)) = false := by
        cases j : f.testBit (Z.code (m :: u)) with
        | false => rfl
        | true => rw [land_bit.mpr ⟨i, j⟩] at c'; cases c'
      obtain ⟨x, y, hx, hy, ex, ey, nx, ny, ne⟩ := h.two m u hd c'
      by_cases o : x = v
      · exact ⟨y, hy, ey, fun h' => h'.elim ny fun e => ne (o.trans e.symm)⟩
      · exact ⟨x, hx, ex, fun h' => h'.elim nx o⟩
  · have nx' := fun h => nx (.inl h)
    have ny' := fun h => ny (.inl h)
    rcases lor_bit.mp c with c | c
    · exact h.last m u hd c x y hx hy ex ey nx' ny'
    · obtain ⟨hm, hu, hs⟩ := parts G hd
      exact Decidable.byContradiction fun ne => S.few hm hu hs hg ⟨hx, ex⟩ ⟨hy, ey⟩ ⟨hv, (ask_bit G hl hd mv).mp c⟩ ne
        (fun e => nx (.inr e)) fun e => ny (.inr e)
  · obtain ⟨c, c'⟩ := off c
    obtain ⟨x, y, hx, hy, ex, ey, nx, ny, ne⟩ := h.two m u hd c
    have no {z : Word} (ez : without m z = u) (e : z = v) : False := by
      rw [(ask_bit G hl hd mv).mpr (e ▸ ez)] at c'; cases c'
    exact ⟨x, y, hx, hy, ex, ey, fun h' => h'.elim nx (no ex), fun h' => h'.elim ny (no ey), ne⟩

/-! ### The steps -/

theorem branch_old {P : Nat → Nat → Prop} {s f : Nat} {st : Stack} (h : Stack.Has P st) : ∀ {es : List Entry},
    Stack.Has P (branch s f es st)
  | [] => h
  | e :: es => by
    show Stack.Has P (when% (Nat.beq (Nat.land s e.mask) 0) (.cons _ _ (branch s f es st)) (branch s f es st))
    cases Nat.beq (Nat.land s e.mask) 0 with
    | true => exact .inr (branch_old h)
    | false => exact branch_old h

theorem branch_new {P : Nat → Nat → Prop} {s f : Nat} {st : Stack} {e : Entry} (free : Nat.beq (Nat.land s e.mask) 0 = true)
    (h : P (Nat.lor s (Nat.land e.mask f)) (Nat.lor f e.mask)) : ∀ {es : List Entry}, e ∈ es → Stack.Has P (branch s f es st)
  | x :: es, he => by
    show Stack.Has P (when% (Nat.beq (Nat.land s x.mask) 0) (.cons _ _ (branch s f es st)) (branch s f es st))
    rcases List.mem_cons.mp he with rfl | he
    · rw [free]; exact .inl h
    · cases Nat.beq (Nat.land s x.mask) 0 with
      | true => exact .inr (branch_new free h he)
      | false => exact branch_new free h he

include G S hl hg

/-- A step at a demand. -/
theorem step_sound {s f k n : Nat} (T : Fits Z F s f) {r : Open.Row} (hr : (rows Z k).get n = some r)
    (free : Nat.beq (Nat.land s r.one) 0 = true) {t : Stack} : Stack.Has (Fits Z F) (branch s f r.words t) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Tree.of_get hr)
  match d, hd with
  | [], _ =>
    refine branch_new (e := ⟨0, 0, []⟩) ?_ ?_ (List.mem_singleton.mpr rfl)
    · exact land_zero.mpr fun b _ h => by rw [Nat.zero_testBit] at h; cases h
    · show Fits Z F (Nat.lor s (Nat.land 0 f)) (Nat.lor f 0)
      rw [show Nat.land 0 f = 0 from Nat.zero_and f, show Nat.lor s 0 = s from Nat.or_zero s, show Nat.lor f 0 = f from Nat.or_zero f]
      exact T
  | m :: u, hd =>
    obtain ⟨H, h⟩ := T
    rw [Open.row_eq G hl hd] at free ⊢
    have c : s.testBit (Z.code (m :: u)) = false := by
      cases c : s.testBit (Z.code (m :: u)) with
      | false => rfl
      | true => exact (land_zero.mp free _ c (Open.bit_iff.mpr rfl)).elim
    obtain ⟨v, hv, rfl, new⟩ := h.more m u hd c
    exact branch_new (h.free G S hl hv new) ⟨_, h.add G S hl hg hv new⟩
      (List.mem_map_of_mem (mem_inserts (S.word v hv).1))

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {k : Nat} : ∀ {cs : List Nat} {st : Stack}, walk (rows Z k) cs st = true → ¬ Stack.Has (Fits Z F) st
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons s f t, h => by
    replace h : (Option.rec (motive := fun _ => Bool) false (fun r =>
        when% (Nat.beq (Nat.land s r.one) 0) (walk (rows Z k) cs (branch s f r.words t)) false) (get (rows Z k) c) : Bool) = true := h
    rw [Open.get_eq] at h
    cases e : (rows Z k).get c with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      replace h : (when% (Nat.beq (Nat.land s r.one) 0) (walk (rows Z k) cs (branch s f r.words t)) false : Bool) = true := h
      cases free : Nat.beq (Nat.land s r.one) 0 with
      | false => rw [free] at h; cases h
      | true =>
        rw [free] at h
        exact fun hs => walk_sound h (hs.elim (fun T => step_sound G S hl hg T e free) fun T => branch_old T)

theorem load_sound {k : Nat} {go : Nat → Nat → Bool} (hgo : ∀ s f, go s f = true → ¬ Fits Z F s f) :
    ∀ {ws : List Word} {s f : Nat}, (∀ w ∈ ws, F w) → load (pick Z (entry Z k) (entries Z k)) go ws s f = true → ¬ Fits Z F s f
  | [], s, f, _, h => hgo s f h
  | w :: ws, s, f, hw, h => by
    have fw := hw w List.mem_cons_self
    have mw := in_words G S hl fw
    replace h : (when% (Nat.beq (Nat.land s (pick Z (entry Z k) (entries Z k) w).mask) 0) (load (pick Z (entry Z k) (entries Z k)) go ws
      (Nat.lor s (Nat.land (pick Z (entry Z k) (entries Z k) w).mask f)) (Nat.lor f (pick Z (entry Z k) (entries Z k) w).mask))
      false : Bool) = true := h
    rw [show entries Z k = Tree.build k (Z.words.map (entry Z k)) from rfl, Open.pick_eq G mw] at h
    cases free : Nat.beq (Nat.land s (entry Z k w).mask) 0 with
    | false => rw [free] at h; cases h
    | true =>
      rw [free] at h
      refine fun ⟨H, T⟩ => load_sound hgo (fun w h => hw w (List.mem_cons_of_mem _ h)) h ⟨_, T.add G S hl hg fw fun c => ?_⟩
      exact land_zero.mp free _ ((T.known w mw fw).mpr c) ((word_bit G hl mw mw).mpr rfl)

omit G S hl hg in
theorem below_bit : ∀ {n i : Nat}, i < n → (Nat.pred (bit n)).testBit i = true
  | n + 1, i, h => by
    have e : Nat.pred (bit (n + 1)) = 2 * Nat.pred (bit n) + 1 := by
      show Nat.pred (1 <<< (n + 1)) = 2 * Nat.pred (1 <<< n) + 1
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_succ]
      have := Nat.two_pow_pos n
      show 2 ^ n * 2 - 1 = 2 * (2 ^ n - 1) + 1
      omega
    rw [e]
    match i, h with
    | 0, _ => rw [Nat.testBit_zero, Nat.mul_add_mod]; rfl
    | i + 1, h =>
      rw [Nat.testBit_succ, show (2 * Nat.pred (bit n) + 1) / 2 = Nat.pred (bit n) by omega]
      exact below_bit (Nat.lt_of_succ_lt_succ h)

omit G S hl hg in
theorem asked_bit {b : Nat} : (asked Z gs).testBit b = true ↔ ∃ g ∈ gs, ∃ m ∈ Z.xs, b = Z.code (m :: without m g) :=
  (Open.union_bit (f := fun g => _)).trans (exists_congr fun g => and_congr Iff.rfl (Open.union_bit.trans
    (exists_congr fun m => and_congr Iff.rfl (by rw [Open.bit_iff, Open.code_eq, Open.drop_eq]))))

omit hg in
/-- **The first state is true of each table.** -/
theorem first (go : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) : Holds Z F (fun _ => False) (shut Z gs) (single Z gs) := by
  have shut_bit {b : Nat} (h : (shut Z gs).testBit b = true) : ∃ g ∈ gs, b = Z.size + Z.code g := by
    obtain ⟨g, hg, h⟩ := Open.union_bit.mp h
    exact ⟨g, hg, by rw [Open.bit_iff.mp h, Open.code_eq]; rfl⟩
  have mg {g : Word} (h : g ∈ gs) : g ∈ Z.words := Open.word_of G hl (go g h).1 (go g h).2
  have ask {g : Word} (h : g ∈ gs) {m : Nat} (hm : m ∈ Z.xs) : m :: without m g ∈ Z.words :=
    Open.ask_of G hl (go g h).1 (go g h).2 hm
  have low {b : Nat} (h : (single Z gs).testBit b = true) : (asked Z gs).testBit b = false := by
    cases a : (asked Z gs).testBit b with
    | false => rfl
    | true =>
      replace h : (Nat.pred (bit (Nat.add Z.size Z.size)) ^^^ (Nat.pred (bit (Nat.add Z.size Z.size)) &&& asked Z gs)).testBit b
        = true := h
      rw [Nat.testBit_xor, Nat.testBit_and, a, Bool.and_true, Bool.xor_self] at h; cases h
  have high {b : Nat} (hb : b < Z.size + Z.size) (h : (asked Z gs).testBit b = false) : (single Z gs).testBit b = true :=
    Open.xor_land (below_bit hb) h
  refine ⟨fun v hv => high (Nat.add_lt_add_left (code_lt G hv) _) ?_, fun v hv fv => ⟨fun h => ?_, False.elim⟩, fun m u hd c => ?_,
    fun m u hd _ => ?_, fun m u hd c v w hv hw ev ew _ _ => ?_, fun m u hd c => ?_⟩
  · cases a : (asked Z gs).testBit (Z.size + Z.code v) with
    | false => rfl
    | true =>
      obtain ⟨g, h, m, hm, e⟩ := asked_bit.mp a
      exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G (ask h hm))).elim
  · obtain ⟨g, h, e⟩ := shut_bit h
    exact S.gone g h (code_inj G hv (mg h) (Nat.add_left_cancel e) ▸ fv)
  · obtain ⟨g, _, e⟩ := shut_bit c
    exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
  · obtain ⟨hm, hu, hs⟩ := parts G hd
    obtain ⟨l, _, mem, len⟩ := S.each m hm u hu hs
    match l, mem, len with
    | [], _, len => cases len
    | w :: _, mem, _ => exact ⟨w, ((mem w).mp List.mem_cons_self).1, ((mem w).mp List.mem_cons_self).2, id⟩
  · obtain ⟨hm, hu, hs⟩ := parts G hd
    refine S.one hm hu hs (fun g h e => ?_) ⟨hv, ev⟩ ⟨hw, ew⟩
    have := low c
    rw [asked_bit.mpr ⟨g, h, m, hm, by rw [e]⟩] at this; cases this
  · obtain ⟨hm, hu, hs⟩ := parts G hd
    have a : (asked Z gs).testBit (Z.code (m :: u)) = true := by
      cases a : (asked Z gs).testBit (Z.code (m :: u)) with
      | true => rfl
      | false => rw [high (Nat.lt_of_lt_of_le (code_lt G hd) (Nat.le_add_right _ _)) a] at c; cases c
    obtain ⟨g, h, m', hm', e⟩ := asked_bit.mp a
    obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (ask h hm') e)
    obtain ⟨v, w, ⟨hv, ev⟩, ⟨hw, ew⟩, ne⟩ := S.two hm hu hs h rfl
    exact ⟨v, w, hv, hw, ev, ew, id, id, ne⟩

/-- **No table without the words `gs` has all words `ws`**, if the search ends. -/
theorem refuted_sound {k : Nat} {ws : List Word} {cs : List Nat} (h : refuted Z k gs ws cs = true)
    (go : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) : ¬ ∀ w ∈ ws, F w := fun hw =>
  load_sound G S hl hg (fun _ _ h T => walk_sound G S hl hg h (st := .cons _ _ .nil) (Or.inl T)) hw h ⟨_, first G S hl go⟩

end

end Cleap.Trace.Obs.FieldsEnv.Open.Exactly
