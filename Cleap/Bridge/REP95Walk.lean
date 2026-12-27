import Cleap.Bridge.REP71One
import Cleap.Bridge.REP72Search
import Cleap.Bridge.REP74Reduce

/-!
# Cleap.Bridge.REP95Walk: a search for tables without one given tail (step REP95)

doc/TASK-LEAN-AFTER-976.md; doc/DESIGN.md D24, D33, Q22. The words are tails, their letters the fields. Step REP74 defines
`Surplus ws w xs`: each demand has one word of the table `ws`, but those of the absent word `w` have two.

The search of step REP72 needs one word for each demand. It fits here too once the words for the demands of `w` are known,
since then only demands with one word are left.

* **`contexts`**: all choices of two words for each demand of `w` that fit together, with some words to start from.
  **`contexts_sound`**: each table has all words of one of them.
* `Setup.start`, **`Fits`**: the state for such a choice, and what a state says about a table. `fits_start`.
* `walk`: the search. It takes the demands from a certificate, which nothing trusts. It returns the states that are left.
* **`walk_sound`**: a table that is possible in one of the states before is possible in one of those after.
* `refuted`: with the choices `contexts` and a certificate for each, no table lacks `w`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Missing

open Absent (Word era same era_eq same_iff)
open Reuse (Setup inserts push mask_bit lor_bit land_zero one_bit Holds)

/-! ## The choices for the demands of the absent word -/

/-- Does `p` serve the demand that `w` serves with the letter `m`? -/
def meets (w p : Word) (m : Nat) : Bool := same (era m p) (era m w)

/-- Whether `p` can be there together with the words `G`: no second word for a demand, and no third for one of `w`. -/
def goes (xs : List Nat) (w p : Word) (G : List Word) : Bool :=
  xs.all fun m => bif meets w p m then Nat.ble (G.filter fun q => meets w q m).length 1
    else G.all fun q => !same (era m q) (era m p)

/-- The words `G` and `p`, if they can be there together. -/
def put (xs : List Nat) (w p : Word) (G : List Word) : Option (List Word) :=
  bif G.any (same p) then some G else bif goes xs w p G then some (p :: G) else none

/-- All choices of two. -/
def twos {β : Type} : List β → List (β × β)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ twos xs

/-- The words for the demand that `w` serves with `m`, without the words `no`. -/
def servers (no : List Word) (w : Word) (m : Nat) : List Word :=
  (era m w :: inserts m (era m w)).filter fun p => !no.any (same p)

/-- The words `G` with two words for the demand of `m`, in all ways that fit. -/
def grow (xs : List Nat) (no : List Word) (w : Word) (G : List Word) (m : Nat) : List (List Word) :=
  (twos (servers no w m)).filterMap fun p => (put xs w p.1 G).bind (put xs w p.2)

/-- All ways for the letters `ms`, from one of the lists `Gs`. -/
def contexts (xs : List Nat) (no : List Word) (w : Word) : List Nat → List (List Word) → List (List Word)
  | [], Gs => Gs
  | m :: ms, Gs => contexts xs no w ms (Gs.flatMap fun G => grow xs no w G m)

/-- Each demand of `w` has two words. -/
def enough (xs : List Nat) (w : Word) (G : List Word) : Bool :=
  xs.all fun m => Nat.ble 2 (G.filter fun q => meets w q m).length

section
variable {ws : List Word} {w : Word} {xs : List Nat}

theorem meets_iff {p : Word} {m : Nat} : meets w p m = true ↔ without m p = without m w := by
  unfold meets; rw [same_iff, era_eq, era_eq]

/-- Some words of the table, each once. -/
structure Part (ws G : List Word) : Prop where
  nodup : G.Nodup
  sub : ∀ v ∈ G, v ∈ ws

/-- The words of a part that serve a demand of `w` are two at most, and if they are two, they are all. -/
theorem Part.meet {G : List Word} (P : Part ws G) (S : Surplus ws w xs) (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs) {m : Nat}
    (hm : m ∈ xs) : ∃ R, (ws.filter fun q => meets w q m).Perm ((G.filter fun q => meets w q m) ++ R) ∧
      (G.filter fun q => meets w q m).length + R.length = 2 := by
  obtain ⟨R, hR⟩ := Extra.cover_perm (L := ws.filter fun q => meets w q m) (P.nodup.sublist (List.filter_sublist (p := fun q => meets w q m)))
    fun x hx => List.mem_filter.mpr ⟨P.sub x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩
  refine ⟨R, hR, ?_⟩
  have q := S.quota m hm (without m w) (without_nodup hw) (without_over ho)
  rw [ite_eq_left rfl, List.filter_congr (q := fun q => meets w q m) fun v _ => ?_] at q
  · rw [← List.length_append, ← hR.length_eq, q]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, meets_iff]

variable (S : Surplus ws w xs) (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs)
include S hw ho

theorem goes_sound {G : List Word} (P : Part ws G) {p : Word} (hp : p ∈ ws) (new : p ∉ G) : goes xs w p G = true := by
  refine List.all_eq_true.mpr fun m hm => ?_
  cases c : meets w p m with
  | true =>
    have P' : Part ws (p :: G) := ⟨List.nodup_cons.mpr ⟨new, P.nodup⟩, fun v hv =>
      (List.mem_cons.mp hv).elim (· ▸ hp) (P.sub v)⟩
    obtain ⟨R, _, h⟩ := P'.meet S hw ho hm
    rw [List.filter_cons, c] at h
    have h : (G.filter fun q => meets w q m).length + 1 + R.length = 2 := h
    exact Nat.ble_eq_true_of_le (by omega)
  | false =>
    refine List.all_eq_true.mpr fun q hq => ?_
    cases e : same (era m q) (era m p) with
    | false => rfl
    | true =>
      have e := same_iff.mp e
      rw [era_eq, era_eq] at e
      have ne : without m q ≠ without m w := fun e' => by rw [meets_iff.mpr (e.symm.trans e')] at c; cases c
      exact (new (S.once hm (P.sub q hq) hp e ne ▸ hq)).elim

theorem put_sound {G : List Word} (P : Part ws G) {p : Word} (hp : p ∈ ws) :
    ∃ G', put xs w p G = some G' ∧ Part ws G' ∧ ∀ v ∈ G, v ∈ G' := by
  unfold put
  cases c : G.any (same p) with
  | true => exact ⟨G, rfl, P, fun _ h => h⟩
  | false =>
    have new : p ∉ G := fun h => by rw [List.any_eq_true.mpr ⟨p, h, same_iff.mpr rfl⟩] at c; cases c
    rw [goes_sound S hw ho P hp new]
    exact ⟨p :: G, rfl, ⟨List.nodup_cons.mpr ⟨new, P.nodup⟩, fun v hv => (List.mem_cons.mp hv).elim (· ▸ hp) (P.sub v)⟩,
      fun _ => List.mem_cons_of_mem _⟩

omit S hw ho in
theorem mem_twos {β : Type} {a b : β} : ∀ {l : List β}, a ∈ l → b ∈ l → a ≠ b → (a, b) ∈ twos l ∨ (b, a) ∈ twos l
  | x :: l, ha, hb, ne => by
    unfold twos
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (ne rfl).elim
    · exact .inl (List.mem_append.mpr (.inl (List.mem_map_of_mem hb')))
    · exact .inr (List.mem_append.mpr (.inl (List.mem_map_of_mem ha')))
    · exact (mem_twos ha' hb' ne).imp (fun h => List.mem_append.mpr (.inr h)) fun h => List.mem_append.mpr (.inr h)

variable {no : List Word} (hno : ∀ v ∈ no, v ∉ ws)
include hno

theorem grow_sound {G : List Word} (P : Part ws G) {m : Nat} (hm : m ∈ xs) :
    ∃ G' ∈ grow xs no w G m, Part ws G' ∧ ∀ v ∈ G, v ∈ G' := by
  obtain ⟨a, ha, _, ea⟩ := S.other hw ho hm []
  obtain ⟨b, hb, ne, eb⟩ := S.other hw ho hm a
  have mem {v : Word} (hv : v ∈ ws) (e : without m v = without m w) : v ∈ servers no w m := by
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · rw [era_eq, ← e]; exact Reuse.mem_inserts (S.nodup v hv)
    · cases c : no.any (same v) with
      | false => rfl
      | true =>
        obtain ⟨x, hx, e⟩ := List.any_eq_true.mp c
        exact (hno x hx (same_iff.mp e ▸ hv)).elim
  have two {p q : Word} (h : (p, q) ∈ twos (servers no w m)) (hp : p ∈ ws) (hq : q ∈ ws) :
      ∃ G' ∈ grow xs no w G m, Part ws G' ∧ ∀ v ∈ G, v ∈ G' := by
    obtain ⟨G₁, e₁, P₁, h₁⟩ := put_sound S hw ho P hp
    obtain ⟨G₂, e₂, P₂, h₂⟩ := put_sound S hw ho P₁ hq
    exact ⟨G₂, List.mem_filterMap.mpr ⟨_, h, by rw [e₁]; exact e₂⟩, P₂, fun v hv => h₂ v (h₁ v hv)⟩
  rcases mem_twos (mem ha ea) (mem hb eb) ne.symm with h | h
  · exact two h ha hb
  · exact two h hb ha

/-- **Each table has all words of one of the choices.** -/
theorem contexts_sound : ∀ {ms : List Nat} {Gs : List (List Word)}, (∀ m ∈ ms, m ∈ xs) → (∃ G ∈ Gs, Part ws G) →
    ∃ G ∈ contexts xs no w ms Gs, Part ws G
  | [], _, _, h => h
  | m :: ms, Gs, hm, ⟨G, hG, P⟩ => by
    obtain ⟨G', hG', P', _⟩ := grow_sound S hw ho hno P (hm m List.mem_cons_self)
    exact contexts_sound (ms := ms) (fun m' h => hm m' (List.mem_cons_of_mem _ h)) ⟨G', List.mem_flatMap.mpr ⟨G, hG, hG'⟩, P'⟩

end

/-! ## The search -/

/-- The bits of some words together. -/
def start (f : Word → Nat) : List Word → Nat
  | [] => 0
  | v :: G => Nat.lor (f v) (start f G)

/-- **The search.** Each number of the certificate is that of a demand that isn't served yet in the first state. Each of
its words that shares no bit with the state gives a new state in its place. The result is what is left. -/
def walk (t : Reuse.Tree (Nat × List Nat)) : List Nat → List Nat → Option (List Nat)
  | [], st => some st
  | _ :: _, [] => none
  | c :: cs, s :: st => match t.get c with
    | none => none
    | some r => bif Nat.beq (Nat.land s r.1) 0 then walk t cs (push s r.2 st) else none

/-- What a state says about the table `ws`. -/
structure Fits (Z : Setup) (ws : List Word) (w : Word) (s : Nat) : Prop where
  /-- Each word of the table is there, or shares no bit with the state. -/
  word : ∀ v ∈ Z.words, v ∈ ws → Holds Z s v ∨ ∀ b, s.testBit b = true → (Z.mask v).testBit b = true → False
  /-- What is there is a word of the table, with all its bits. -/
  there : ∀ v ∈ Z.words, Holds Z s v →
    v ∈ ws ∧ ∀ m ∈ Z.xs, Z.asksBut m v = true → s.testBit (Z.code (m :: without m v)) = true
  /-- The demands of the absent word are served. -/
  shut : ∀ m ∈ Z.xs, s.testBit (Z.code (m :: without m w)) = true

section
variable {Z : Setup} (G : Z.Good) {ws : List Word} {w : Word} (S : Surplus ws w Z.xs)

theorem start_bit {f : Word → Nat} {b : Nat} : ∀ {G : List Word}, (start f G).testBit b = true ↔
    ∃ v ∈ G, (f v).testBit b = true
  | [] => ⟨fun h => (nomatch (Nat.zero_testBit b).symm.trans h), fun ⟨_, h, _⟩ => nomatch h⟩
  | v :: G => by
    unfold start
    rw [lor_bit, start_bit]
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · exact ⟨v, List.mem_cons_self, h⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
    · rintro ⟨u, hu, h⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inl h
      · exact .inr ⟨u, hu, h⟩

include G in
/-- A bit that two words share is that of a demand which both serve. -/
theorem shared {u v : Word} (hu : u ∈ Z.words) (hv : v ∈ Z.words) (ne : u ≠ v) {b : Nat}
    (h : (Z.mask u).testBit b = true) (h' : (Z.mask v).testBit b = true) :
    ∃ m ∈ Z.xs, b = Z.code (m :: without m u) ∧ without m u = without m v := by
  rcases mask_bit.mp h with rfl | ⟨m, hm, ha, rfl⟩
  · exact (ne (Reuse.own_bit G hu hv h')).elim
  · rcases mask_bit.mp h' with e | ⟨m', hm', ha', e⟩
    · exact (ne (Reuse.own_bit G hv hu (e ▸ h)).symm).elim
    · obtain ⟨rfl, e⟩ := List.cons.inj (Reuse.code_inj G (Reuse.demand_word G hm hu ha) (Reuse.demand_word G hm' hv ha') e)
      exact ⟨m, hm, rfl, e⟩

include G S

theorem in_words (hl : Z.xs.length ≤ Z.long) {v : Word} (hv : v ∈ ws) : v ∈ Z.words :=
  G.all v (S.nodup v hv) (S.over v hv) (Nat.le_trans (length_le_of_nodup (S.nodup v hv) (S.over v hv)) hl)

omit G S in
/-- All demands count if all words do. -/
theorem asks_all (hl : Z.xs.length ≤ Z.long) {m : Nat} (hm : m ∈ Z.xs) {v : Word} (hn : v.Nodup)
    (ho : ∀ x ∈ v, x ∈ Z.xs) : Z.asksBut m v = true := Reuse.asks_but.mpr <| by
  by_cases h : m ∈ v
  · exact .inr h
  · refine .inl (Nat.lt_of_lt_of_le ?_ hl)
    exact length_le_of_nodup (l := m :: v) (List.nodup_cons.mpr ⟨h, hn⟩) fun x hx =>
      (List.mem_cons.mp hx).elim (· ▸ hm) (ho x)

/-- **The start**: with two words for each demand of the absent word. -/
theorem fits_start (hl : Z.xs.length ≤ Z.long) (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ Z.xs) {C : List Word} (P : Part ws C)
    (h : enough Z.xs w C = true) : Fits Z ws w (start Z.mask C) := by
  have inw {v : Word} (hv : v ∈ ws) := in_words G S hl hv
  have full {m : Nat} (hm : m ∈ Z.xs) {v : Word} (hv : v ∈ ws) (e : without m v = without m w) : v ∈ C := by
    obtain ⟨R, p, len⟩ := P.meet S hw ho hm
    have := Nat.le_of_ble_eq_true (List.all_eq_true.mp h m hm)
    have hR : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hR, List.append_nil] at p
    exact (List.mem_filter.mp (p.mem_iff.mp (List.mem_filter.mpr ⟨hv, meets_iff.mpr e⟩))).1
  have bits {v : Word} (hv : v ∈ C) {m : Nat} (hm : m ∈ Z.xs) :
      (start Z.mask C).testBit (Z.code (m :: without m v)) = true :=
    start_bit.mpr ⟨v, hv, mask_bit.mpr (.inr ⟨m, hm, asks_all hl hm (S.nodup v (P.sub v hv)) (S.over v (P.sub v hv)), rfl⟩)⟩
  refine ⟨fun v mv hv => ?_, fun v mv hv => ?_, fun m hm => ?_⟩
  · by_cases c : v ∈ C
    · exact .inl (start_bit.mpr ⟨v, c, mask_bit.mpr (.inl rfl)⟩)
    · refine .inr fun b hb hb' => c ?_
      obtain ⟨u, hu, hb⟩ := start_bit.mp hb
      by_cases e : u = v
      · exact e ▸ hu
      · obtain ⟨m, hm, _, e'⟩ := shared G (inw (P.sub u hu)) mv e hb hb'
        by_cases c' : without m u = without m w
        · exact full hm hv (e'.symm.trans c')
        · exact (e (S.once hm (P.sub u hu) hv e' c')).elim
  · obtain ⟨u, hu, hb⟩ := start_bit.mp hv
    obtain rfl := Reuse.own_bit G mv (inw (P.sub u hu)) hb
    exact ⟨P.sub v hu, fun m hm _ => bits hu hm⟩
  · have := Nat.le_of_ble_eq_true (List.all_eq_true.mp h m hm)
    match e : C.filter fun q => meets w q m, this with
    | v :: _, _ =>
      have hv := List.mem_filter.mp (e ▸ List.mem_cons_self : v ∈ C.filter fun q => meets w q m)
      exact meets_iff.mp hv.2 ▸ bits hv.1 hm

/-- A word of the table that shares no bit with the state can be added. -/
theorem Fits.add {s : Nat} (h : Fits Z ws w s) {u : Word} (mu : u ∈ Z.words) (hu : u ∈ ws)
    (free : ∀ b, s.testBit b = true → (Z.mask u).testBit b = true → False) : Fits Z ws w (Nat.lor s (Z.mask u)) where
  word v mv hv := by
    by_cases e : u = v
    · exact .inl (lor_bit.mpr (.inr (mask_bit.mpr (.inl (by rw [e])))))
    · rcases h.word v mv hv with h' | h'
      · exact .inl (lor_bit.mpr (.inl h'))
      · refine .inr fun b hb hb' => ?_
        rcases lor_bit.mp hb with hb | hb
        · exact h' b hb hb'
        · obtain ⟨m, hm, rfl, e'⟩ := shared G mu mv e hb hb'
          refine e (S.once hm hu hv e' fun c => ?_)
          exact free _ (c ▸ h.shut m hm) hb
  there v mv hv := by
    rcases lor_bit.mp hv with hv | hv
    · exact ⟨(h.there v mv hv).1, fun m hm ha => lor_bit.mpr (.inl ((h.there v mv hv).2 m hm ha))⟩
    · obtain rfl := Reuse.own_bit G mv mu hv
      exact ⟨hu, fun m hm ha => lor_bit.mpr (.inr (mask_bit.mpr (.inr ⟨m, hm, ha, rfl⟩)))⟩
  shut m hm := lor_bit.mpr (.inl (h.shut m hm))

/-- **No table is lost at a demand.** -/
theorem fits_push (hl : Z.xs.length ≤ Z.long) {s : Nat} (h : Fits Z ws w s) {k : Nat} {d : Word} (hd : d ∈ Z.words)
    (free : Nat.beq (Nat.land s (Z.row (Z.masks k) d).1) 0 = true) (st : List Nat) :
    ∃ s' ∈ push s (Z.row (Z.masks k) d).2 st, Fits Z ws w s' := by
  match d, hd, free with
  | [], _, _ =>
    refine ⟨Nat.lor s 0, Reuse.mem_push (land_zero.mpr fun b _ h => ?_) List.mem_cons_self, ?_⟩
    · rw [Nat.zero_testBit] at h; cases h
    · rw [show Nat.lor s 0 = s from Nat.or_zero s]; exact h
  | m :: u, hd, free =>
    obtain ⟨hn, hin, _⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
    have hm : m ∈ Z.xs := hin m List.mem_cons_self
    obtain ⟨v, hv, rfl⟩ := S.each hm hu fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
    have mv := in_words G S hl hv
    have ask := asks_all hl hm (S.nodup v hv) (S.over v hv)
    have no : ∀ b, s.testBit b = true → (Z.mask v).testBit b = true → False := by
      rcases h.word v mv hv with h' | h'
      · exact (land_zero.mp free _ ((h.there v mv h').2 m hm ask) (one_bit.mpr rfl)).elim
      · exact h'
    exact ⟨_, Reuse.mem_push (land_zero.mpr no)
      (List.mem_map.mpr ⟨v, Reuse.mem_inserts (S.nodup v hv), Reuse.look_eq G mv⟩), h.add G S mv hv no⟩

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound (hl : Z.xs.length ≤ Z.long) {k : Nat} : ∀ {cs st st' : List Nat}, walk (Z.rows k) cs st = some st' →
    (∃ s ∈ st, Fits Z ws w s) → ∃ s ∈ st', Fits Z ws w s
  | [], _, _, h, hf => Option.some.inj h ▸ hf
  | _ :: _, [], _, h, _ => nomatch h
  | c :: cs, s :: st, st', h, ⟨s', hs', hf⟩ => by
    unfold walk at h
    match e : (Z.rows k).get c, h with
    | some r, h =>
      dsimp only at h
      cases free : Nat.beq (Nat.land s r.1) 0 with
      | false => rw [free] at h; cases h
      | true =>
        rw [free] at h
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Reuse.Tree.of_get e)
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact walk_sound hl h (fits_push G S hl hf hd free st)
        · exact walk_sound hl h ⟨s', Reuse.mem_push_of hs', hf⟩

end

/-! ## All choices -/

/-- The search ends without a state for each choice, with a certificate each. -/
def closed (Z : Setup) (k : Nat) (w : Word) : List (List Word) → List (List Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | C :: Cs, c :: cs => enough Z.xs w C &&
      (match walk (Z.rows k) c [start (Z.look (Z.masks k)) C] with | some [] => true | _ => false) && closed Z k w Cs cs

/-- No table without `w` has all words of the list `C`. -/
def Closed (xs : List Nat) (w : Word) (C : List Word) : Prop := ∀ ws, Surplus ws w xs → ¬ Part ws C

section
variable {Z : Setup} (G : Z.Good) {w : Word} (hl : Z.xs.length ≤ Z.long) (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ Z.xs)
include G hl hw ho

omit hl hw ho in
theorem start_look {k : Nat} : ∀ {C : List Word}, (∀ v ∈ C, v ∈ Z.words) →
    start (Z.look (Z.masks k)) C = start Z.mask C
  | [], _ => rfl
  | v :: C, h => by
    unfold start
    rw [Reuse.look_eq G (h v List.mem_cons_self), start_look fun v hv => h v (List.mem_cons_of_mem _ hv)]

/-- What is left after a part of the search. If nothing can be left, no table has the words `C`. -/
theorem closed_of {k : Nat} {C : List Word} (h : enough Z.xs w C = true) {c st : List Nat}
    (hc : walk (Z.rows k) c [start (Z.look (Z.masks k)) C] = some st)
    (no : ∀ ws, Surplus ws w Z.xs → ¬ ∃ s ∈ st, Fits Z ws w s) : Closed Z.xs w C := fun ws S P => by
  refine no ws S (walk_sound G S hl hc ⟨_, List.mem_cons_self, ?_⟩)
  rw [start_look G fun v hv => in_words G S hl (P.sub v hv)]
  exact fits_start G S hl hw ho P h

theorem closed_sound {k : Nat} : ∀ {Cs : List (List Word)} {cs : List (List Nat)}, closed Z k w Cs cs = true →
    ∀ C ∈ Cs, Closed Z.xs w C
  | C :: Cs, c :: cs, h, D, hD => by
    obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hD with rfl | hD
    · match e : walk (Z.rows k) c [start (Z.look (Z.masks k)) D], h₂ with
      | some [], _ => exact closed_of G hl hw ho h₁ e fun _ _ ⟨_, h, _⟩ => nomatch h
    · exact closed_sound h₃ D hD

end

end Cleap.Trace.Obs.FieldsEnv.Missing
