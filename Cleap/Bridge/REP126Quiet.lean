import Cleap.Bridge.REP110Walk

/-!
# Cleap.Bridge.REP126Quiet: a search that leaves out most demands of the absent words (step REP126)

doc/TASK-LEAN-AFTER-1201.md; doc/DESIGN.md D24, D33, Q22. The words are tails, their letters the fields. A table lacks the
words `gone`. A demand that an absent word serves has more than one word of the table. Step REP110 first chooses these words
for all such demands, in all ways. That can be over 100,000 starts.

Most of these demands aren't needed for a refutation. Here a start chooses the words for a few of them. The others are
*quiet*: nothing has to serve them, and words may meet there. A state is a number as before. Before each step the bits of the
quiet demands are taken out of it.

* **`quiet`**: the demands of absent words that a start doesn't fill, as bits. So no list of them has to be trusted.
* `walk`: step REP95's search without them. `Fits`, `fits_start`, `fits_push`, **`walk_sound`**: it loses no table.
* `known`, `no`: words that the table has, and words that it hasn't. So a refutation can say that a word is in each table, or
  in none.
* **`refuted`**, **`refuted_sound`**: the starts, and a certificate for each.
* **`shared`**, **`shared_sound`**: all demands of the absent words are quiet. Then one certificate is about many choices of
  absent words. It can end a state by words that no table has together, from a certificate of its own.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Quiet

open Absent (Word era same era_eq same_iff)
open Reuse (Setup inserts push mask_bit lor_bit land_zero one_bit Holds)
open Missing (start start_bit asks_all)
open Pairs (among among_eq asked puts puts_sound contexts contexts_sound Part in_words)

/-! ## The quiet demands -/

/-- The demands of the absent words for which `G` hasn't enough words. -/
def loose (xs : List Nat) (gone G : List Word) : List (Word × Nat) :=
  (asked xs gone).filter fun d => !Nat.blt (among d.2 (era d.2 d.1) gone) (among d.2 (era d.2 d.1) G)

/-- The bits of some demands. -/
def bits (Z : Setup) : List (Word × Nat) → Nat
  | [] => 0
  | d :: ds => Nat.lor (Nat.shiftLeft 1 (Z.code (d.2 :: era d.2 d.1))) (bits Z ds)

/-- **The quiet demands of a start**, as bits. -/
def quiet (Z : Setup) (gone G : List Word) : Nat := bits Z (loose Z.xs gone G)

/-- The words' own bits. -/
def owns (Z : Setup) : List Word → Nat
  | [] => 0
  | v :: vs => Nat.lor (Z.own v) (owns Z vs)

/-- A state without the bits in `Q`. -/
def clear (s Q : Nat) : Nat := Nat.xor (Nat.lor s Q) Q

theorem bits_bit {Z : Setup} {b : Nat} : ∀ {ds : List (Word × Nat)}, (bits Z ds).testBit b = true ↔
    ∃ d ∈ ds, b = Z.code (d.2 :: without d.2 d.1)
  | [] => ⟨fun h => (nomatch (Nat.zero_testBit b).symm.trans h), fun ⟨_, h, _⟩ => nomatch h⟩
  | d :: ds => by
    unfold bits
    rw [lor_bit, one_bit, bits_bit, era_eq]
    constructor
    · rintro (h | ⟨d', h', h⟩)
      · exact ⟨d, List.mem_cons_self, h⟩
      · exact ⟨d', List.mem_cons_of_mem _ h', h⟩
    · rintro ⟨d', h', h⟩
      rcases List.mem_cons.mp h' with rfl | h'
      · exact .inl h
      · exact .inr ⟨d', h', h⟩

theorem owns_bit {Z : Setup} {b : Nat} : ∀ {vs : List Word}, (owns Z vs).testBit b = true ↔ ∃ v ∈ vs, (Z.own v).testBit b = true
  | [] => ⟨fun h => (nomatch (Nat.zero_testBit b).symm.trans h), fun ⟨_, h, _⟩ => nomatch h⟩
  | v :: vs => by
    unfold owns
    rw [lor_bit, owns_bit]
    constructor
    · rintro (h | ⟨v', h', h⟩)
      · exact ⟨v, List.mem_cons_self, h⟩
      · exact ⟨v', List.mem_cons_of_mem _ h', h⟩
    · rintro ⟨v', h', h⟩
      rcases List.mem_cons.mp h' with rfl | h'
      · exact .inl h
      · exact .inr ⟨v', h', h⟩

theorem clear_bit {s Q b : Nat} : (clear s Q).testBit b = true ↔ s.testBit b = true ∧ Q.testBit b = false := by
  show ((s ||| Q) ^^^ Q).testBit b = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_or]
  cases s.testBit b <;> cases Q.testBit b <;> decide

/-- **A demand of an absent word is quiet or has all its words in `G`.** -/
theorem quiet_or {Z : Setup} {gone G : List Word} {g : Word} (hg : g ∈ gone) {m : Nat} (hm : m ∈ Z.xs) :
    (quiet Z gone G).testBit (Z.code (m :: without m g)) = true ∨
      serving m (without m g) gone < serving m (without m g) G := by
  cases c : Nat.blt (among m (era m g) gone) (among m (era m g) G) with
  | true => rw [era_eq, among_eq, among_eq] at c; exact .inr (Nat.blt_eq.mp c)
  | false =>
    refine .inl (bits_bit.mpr ⟨(g, m), List.mem_filter.mpr ⟨?_, by rw [c]; rfl⟩, rfl⟩)
    exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map_of_mem hg⟩

/-! ## The search -/

/-- Whether all these words are there. -/
def has (Z : Setup) (s : Nat) (vs : List Word) : Bool := vs.all fun v => Nat.beq (Nat.land s (Z.own v)) (Z.own v)

/-- **The search.** As in step REP95, each number of the certificate is that of a demand that isn't served yet in the first
state. Here it mustn't be quiet either. The number 1 ends the first state in another way: it has all words of the next of the
lists `cuts`, and no table has these. (As a demand the number 1 would be the first letter and the empty word.) -/
def walk (Z : Setup) (Q : Nat) (t : Reuse.Tree (Nat × List Nat)) : List Nat → List Nat → List (List Word) → Option (List Nat)
  | [], st, _ => some st
  | _ :: _, [], _ => none
  | c :: cs, s :: st, ks =>
    bif Nat.beq c 1 then
      match ks with
      | [] => none
      | k :: ks => bif has Z s k then walk Z Q t cs st ks else none
    else match t.get c with
    | none => none
    | some r => bif Nat.beq (Nat.land (Nat.lor s Q) r.1) 0 then walk Z Q t cs (push (clear s Q) r.2 st) ks else none

/-- What a state says about the table `ws`. The words `no` have their own bits in it too. -/
structure Fits (Z : Setup) (ws gone no : List Word) (Q s : Nat) : Prop where
  /-- Each word of the table is there, or shares only quiet demands with the state. -/
  word : ∀ v ∈ Z.words, v ∈ ws → Holds Z s v ∨
    ∀ b, s.testBit b = true → Q.testBit b = false → (Z.mask v).testBit b = true → False
  /-- What is there is one of the words `no`, or a word of the table with its bits. -/
  there : ∀ v ∈ Z.words, Holds Z s v → v ∈ no ∨ v ∈ ws ∧ ∀ m ∈ Z.xs, Z.asksBut m v = true →
    Q.testBit (Z.code (m :: without m v)) = true ∨ s.testBit (Z.code (m :: without m v)) = true
  /-- The demands of the absent words are quiet or served. -/
  shut : ∀ g ∈ gone, ∀ m ∈ Z.xs,
    Q.testBit (Z.code (m :: without m g)) = true ∨ s.testBit (Z.code (m :: without m g)) = true

section
variable {Z : Setup} (G : Z.Good) {ws gone no : List Word} (S : Lacks ws gone Z.xs) (hl : Z.xs.length ≤ Z.long)
  (hno : ∀ v ∈ no, v ∉ ws)

/-- A state without the quiet bits says the same. No word's own bit is a demand's. -/
theorem Fits.clear {Q s : Nat} (h : Fits Z ws gone no Q s) (hQ : ∀ v ∈ Z.words, Q.testBit (Z.size + Z.code v) = false) :
    Fits Z ws gone no Q (clear s Q) where
  word v mv hv := (h.word v mv hv).imp (fun h' => clear_bit.mpr ⟨h', hQ v mv⟩)
    fun h' b hb => h' b (clear_bit.mp hb).1
  there v mv hv := (h.there v mv (clear_bit.mp hv).1).imp id fun h' => ⟨h'.1, fun m hm ha => by
    cases c : Q.testBit (Z.code (m :: without m v)) with
    | true => exact .inl rfl
    | false => exact .inr (clear_bit.mpr ⟨(h'.2 m hm ha).resolve_left fun h => (nomatch c.symm.trans h), c⟩)⟩
  shut g hg m hm := by
    cases c : Q.testBit (Z.code (m :: without m g)) with
    | true => exact .inl rfl
    | false => exact .inr (clear_bit.mpr ⟨(h.shut g hg m hm).resolve_left fun h => (nomatch c.symm.trans h), c⟩)

include G S

/-- A word of the table that shares only quiet demands with the state can be added. -/
theorem Fits.add {Q s : Nat} (h : Fits Z ws gone no Q s) {u : Word} (mu : u ∈ Z.words) (hu : u ∈ ws)
    (free : ∀ b, s.testBit b = true → Q.testBit b = false → (Z.mask u).testBit b = true → False) :
    Fits Z ws gone no Q (Nat.lor s (Z.mask u)) where
  word v mv hv := by
    by_cases e : u = v
    · exact .inl (lor_bit.mpr (.inr (mask_bit.mpr (.inl (by rw [e])))))
    · rcases h.word v mv hv with h' | h'
      · exact .inl (lor_bit.mpr (.inl h'))
      · refine .inr fun b hb hq hb' => ?_
        rcases lor_bit.mp hb with hb | hb
        · exact h' b hb hq hb'
        · obtain ⟨m, hm, rfl, e'⟩ := Missing.shared G mu mv e hb hb'
          refine e (S.once hm hu hv e' fun g hg c => ?_)
          rcases h.shut g hg m hm with h'' | h''
          · rw [c, hq] at h''; cases h''
          · exact free _ (c ▸ h'') hq hb
  there v mv hv := by
    rcases lor_bit.mp hv with hv | hv
    · exact (h.there v mv hv).imp id fun h' => ⟨h'.1, fun m hm ha => (h'.2 m hm ha).imp id fun h => lor_bit.mpr (.inl h)⟩
    · obtain rfl := Reuse.own_bit G mv mu hv
      exact .inr ⟨hu, fun m hm ha => .inr (lor_bit.mpr (.inr (mask_bit.mpr (.inr ⟨m, hm, ha, rfl⟩))))⟩
  shut g hg m hm := (h.shut g hg m hm).imp id fun h => lor_bit.mpr (.inl h)

include hl hno

/-- **The start.** Each demand of an absent word is quiet or has all its words. -/
theorem fits_start (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) (hn : ∀ v ∈ no, v ∈ Z.words) {C : List Word}
    (P : Part ws C) {Q : Nat} (hq : ∀ g ∈ gone, ∀ m ∈ Z.xs, Q.testBit (Z.code (m :: without m g)) = true ∨
      serving m (without m g) gone < serving m (without m g) C) :
    Fits Z ws gone no Q (Nat.lor (start Z.mask C) (owns Z no)) := by
  have inw {v : Word} (hv : v ∈ ws) := in_words G S hl hv
  have full {g : Word} (h' : g ∈ gone) {m : Nat} (hm : m ∈ Z.xs)
      (many : serving m (without m g) gone < serving m (without m g) C) {v : Word} (hv : v ∈ ws)
      (e : without m v = without m g) : v ∈ C := Decidable.byContradiction fun c => by
    have le := S.most (G := v :: C) (List.nodup_cons.mpr ⟨c, P.nodup⟩)
      (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hv) (P.sub x)) hm (without_nodup (hg g h').1) (without_over (hg g h').2)
    have e : serving m (without m g) (v :: C) = serving m (without m g) C + 1 := by
      unfold serving; rw [List.filter_cons, ite_eq_left (decide_eq_true e)]; rfl
    omega
  have there {v : Word} (hv : v ∈ C) {m : Nat} (hm : m ∈ Z.xs) :
      (Nat.lor (start Z.mask C) (owns Z no)).testBit (Z.code (m :: without m v)) = true :=
    lor_bit.mpr (.inl (start_bit.mpr ⟨v, hv,
      mask_bit.mpr (.inr ⟨m, hm, asks_all hl hm (S.nodup v (P.sub v hv)) (S.over v (P.sub v hv)), rfl⟩)⟩))
  have own {x v : Word} (hx : x ∈ no) (mv : v ∈ Z.words) {b : Nat} (h : (Z.own x).testBit b = true)
      (h' : (Z.mask v).testBit b = true) : v = x := by
    obtain rfl : b = Z.size + Z.code x := one_bit.mp h
    exact (Reuse.own_bit G (hn x hx) mv h').symm
  refine ⟨fun v mv hv => ?_, fun v mv hv => ?_, fun g h' m hm => ?_⟩
  · by_cases c : v ∈ C
    · exact .inl (lor_bit.mpr (.inl (start_bit.mpr ⟨v, c, mask_bit.mpr (.inl rfl)⟩)))
    · refine .inr fun b hb hb'' hb' => c ?_
      rcases lor_bit.mp hb with hb | hb
      · obtain ⟨u, hu, hb⟩ := start_bit.mp hb
        by_cases e : u = v
        · exact e ▸ hu
        · obtain ⟨m, hm, eb, e'⟩ := Missing.shared G (inw (P.sub u hu)) mv e hb hb'
          by_cases c' : ∃ g ∈ gone, without m g = without m u
          · obtain ⟨g, h', c'⟩ := c'
            rcases hq g h' m hm with q | q
            · rw [c', ← eb, hb''] at q; cases q
            · exact full h' hm q hv (e'.symm.trans c'.symm)
          · exact (e (S.once hm (P.sub u hu) hv e' fun g h' e => c' ⟨g, h', e⟩)).elim
      · obtain ⟨x, hx, hb⟩ := owns_bit.mp hb
        exact (hno x hx (own hx mv hb hb' ▸ hv)).elim
  · rcases lor_bit.mp hv with hv | hv
    · obtain ⟨u, hu, hb⟩ := start_bit.mp hv
      obtain rfl := Reuse.own_bit G mv (inw (P.sub u hu)) hb
      exact .inr ⟨P.sub v hu, fun m hm _ => .inr (there hu hm)⟩
    · obtain ⟨x, hx, hb⟩ := owns_bit.mp hv
      exact .inl (own hx mv hb (mask_bit.mpr (.inl rfl)) ▸ hx)
  · rcases hq g h' m hm with q | q
    · exact .inl q
    · refine .inr ?_
      unfold serving at q
      match e : C.filter fun v => decide (without m v = without m g) with
      | [] => rw [e] at q; exact (Nat.not_lt_zero _ q).elim
      | v :: _ =>
        have hv := List.mem_filter.mp (e ▸ List.mem_cons_self : v ∈ C.filter fun v => decide (without m v = without m g))
        exact of_decide_eq_true hv.2 ▸ there hv.1 hm

/-- **No table is lost at a demand.** -/
theorem fits_push {Q s : Nat} (h : Fits Z ws gone no Q s) (hQ : ∀ v ∈ Z.words, Q.testBit (Z.size + Z.code v) = false)
    {k : Nat} {d : Word} (hd : d ∈ Z.words)
    (free : Nat.beq (Nat.land (Nat.lor s Q) (Z.row (Z.masks k) d).1) 0 = true) (st : List Nat) :
    ∃ s' ∈ push (Quiet.clear s Q) (Z.row (Z.masks k) d).2 st, Fits Z ws gone no Q s' := by
  have hc := h.clear hQ
  match d, hd, free with
  | [], _, _ =>
    refine ⟨Nat.lor (Quiet.clear s Q) 0, Reuse.mem_push (land_zero.mpr fun b _ h => ?_) List.mem_cons_self, ?_⟩
    · rw [Nat.zero_testBit] at h; cases h
    · rw [show Nat.lor (Quiet.clear s Q) 0 = Quiet.clear s Q from Nat.or_zero _]; exact hc
  | m :: u, hd, free =>
    obtain ⟨hn, hin, _⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
    have hm : m ∈ Z.xs := hin m List.mem_cons_self
    obtain ⟨v, hv, rfl⟩ := S.each hm hu fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
    have mv := in_words G S hl hv
    have ask := asks_all hl hm (S.nodup v hv) (S.over v hv)
    have none (hb : Q.testBit (Z.code (m :: without m v)) = true ∨ s.testBit (Z.code (m :: without m v)) = true) : False :=
      land_zero.mp free _ (lor_bit.mpr hb.symm) (one_bit.mpr rfl)
    have no' : ∀ b, s.testBit b = true → Q.testBit b = false → (Z.mask v).testBit b = true → False := by
      rcases h.word v mv hv with h' | h'
      · rcases h.there v mv h' with h' | h'
        · exact (hno v h' hv).elim
        · exact (none (h'.2 m hm ask)).elim
      · exact h'
    exact ⟨_, Reuse.mem_push (land_zero.mpr fun b hb hb' => no' b (clear_bit.mp hb).1 (clear_bit.mp hb).2 hb')
      (List.mem_map.mpr ⟨v, Reuse.mem_inserts (S.nodup v hv), Reuse.look_eq G mv⟩),
      hc.add G S mv hv fun b hb => no' b (clear_bit.mp hb).1⟩

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {Q : Nat} (hQ : ∀ v ∈ Z.words, Q.testBit (Z.size + Z.code v) = false) {k : Nat} :
    ∀ {cs st st' : List Nat} {ks : List (List Word)}, (∀ l ∈ ks, (∀ v ∈ l, v ∈ Z.words ∧ v ∉ no) ∧ ¬ ∀ v ∈ l, v ∈ ws) →
      walk Z Q (Z.rows k) cs st ks = some st' →
      (∃ s ∈ st, Fits Z ws gone no Q s) → ∃ s ∈ st', Fits Z ws gone no Q s
  | [], _, _, _, _, h, hf => Option.some.inj h ▸ hf
  | _ :: _, [], _, _, _, h, _ => nomatch h
  | c :: cs, s :: st, st', ks, hk, h, ⟨s', hs', hf⟩ => by
    unfold walk at h
    cases one : Nat.beq c 1 with
    | true =>
      rw [one] at h
      match ks, hk, h with
      | l :: ks, hk, h =>
        dsimp only [Bool.cond_true] at h
        cases e : has Z s l with
        | false => rw [e] at h; cases h
        | true =>
          rw [e] at h
          have hk := List.forall_mem_cons.mp hk
          rcases List.mem_cons.mp hs' with rfl | hs'
          · refine (hk.1.2 fun v hv => ?_).elim
            obtain ⟨mv, nv⟩ := hk.1.1 v hv
            have held : Holds Z s' v := by
              have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp e v hv)
              have own : (Z.own v).testBit (Z.size + Z.code v) = true := one_bit.mpr rfl
              rw [← this] at own
              exact (Nat.testBit_and s' (Z.own v) _ ▸ own |> Bool.and_eq_true_iff.mp).1
            exact ((hf.there v mv held).resolve_left nv).1
          · exact walk_sound hQ hk.2 h ⟨s', hs', hf⟩
    | false =>
      rw [one] at h
      dsimp only [Bool.cond_false] at h
      match e : (Z.rows k).get c, h with
      | some r, h =>
        dsimp only at h
        cases free : Nat.beq (Nat.land (Nat.lor s Q) r.1) 0 with
        | false => rw [free] at h; cases h
        | true =>
          rw [free] at h
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Reuse.Tree.of_get e)
          rcases List.mem_cons.mp hs' with rfl | hs'
          · exact walk_sound hQ hk h (fits_push G S hl hno hf hQ hd free st)
          · exact walk_sound hQ hk h ⟨s', Reuse.mem_push_of hs', hf⟩

end

/-- The bits of the demands of some words are no word's own bit. -/
theorem bits_own {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {gone : List Word} {ds : List (Word × Nat)}
    (hd : ∀ d ∈ ds, d ∈ asked Z.xs gone) (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) (v : Word) :
    (bits Z ds).testBit (Z.size + Z.code v) = false := by
  cases c : (bits Z ds).testBit (Z.size + Z.code v) with
  | false => rfl
  | true =>
    obtain ⟨d, h, e⟩ := bits_bit.mp c
    obtain ⟨h, hm⟩ := Pairs.mem_asked d (hd d h)
    obtain ⟨hn, ho⟩ := hg d.1 h
    have n : (d.2 :: without d.2 d.1).Nodup := List.nodup_cons.mpr ⟨fun h => (mem_without.mp h).2 rfl, without_nodup hn⟩
    have o : ∀ x ∈ d.2 :: without d.2 d.1, x ∈ Z.xs := fun x hx =>
      (List.mem_cons.mp hx).elim (· ▸ hm) fun hx => ho x (mem_without.mp hx).1
    have := Reuse.code_lt G (G.all _ n o (Nat.le_trans (length_le_of_nodup n o) hl))
    omega

/-! ## A refutation -/

/-- The search ends without a state for each start, with a certificate each. -/
def closed (Z : Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) (gone no : List Word) :
    List (List Word) → List (List Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | C :: Cs, c :: cs =>
      (match walk Z (quiet Z gone C) r c [Nat.lor (start (Z.look t) C) (owns Z no)] [] with | some [] => true | _ => false) &&
        closed Z t r gone no Cs cs

/-- **No table without the words `gone` has the words `base` and `known` and none of `no`.** The words are chosen for the
demands `ds`, each an absent word and a letter. -/
def refuted (Z : Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) (base gone known no : List Word)
    (ds : List (Word × Nat)) (cs : List (List Nat)) : Bool :=
  ds.all (fun d => gone.any (same d.1) && Z.xs.any (Nat.beq d.2)) &&
    match puts Z.xs gone known base with
    | none => true
    | some G => closed Z t r gone (gone ++ no) (contexts Z.xs (gone ++ no) gone ds [G]) cs

section
variable {Z : Setup} (G : Z.Good) {ws gone no : List Word} (S : Lacks ws gone Z.xs) (hl : Z.xs.length ≤ Z.long)
  (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) (hno : ∀ v ∈ no, v ∉ ws)
include G S hl hg hno

theorem closed_sound (hn : ∀ v ∈ no, v ∈ Z.words) {k : Nat} : ∀ {Cs : List (List Word)} {cs : List (List Nat)},
    closed Z (Z.masks k) (Z.rows k) gone no Cs cs = true → ∀ C ∈ Cs, ¬ Part ws C
  | C :: Cs, c :: cs, h, D, hD => by
    obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hD with rfl | hD
    · intro P
      match e : walk Z (quiet Z gone D) (Z.rows k) c [Nat.lor (start (Z.look (Z.masks k)) D) (owns Z no)] [], h₂ with
      | some [], _ =>
        obtain ⟨_, h, _⟩ := walk_sound G S hl hno (ks := []) (fun v _ => bits_own G hl (fun _ h => (List.mem_filter.mp h).1) hg v) (fun _ h => nomatch h) e ⟨_, List.mem_cons_self, by
          rw [Missing.start_look G fun v hv => in_words G S hl (P.sub v hv)]
          exact fits_start G S hl hno hg hn P fun g h m hm => quiet_or h hm⟩
        cases h
    · exact closed_sound hn h₃ D hD

/-- **What a certificate proves.** -/
theorem refuted_sound {base known : List Word} {ds : List (Word × Nat)} {cs : List (List Nat)} {k : Nat}
    (hn : ∀ v ∈ no, v ∈ Z.words) (B : Part ws base) (K : ∀ v ∈ known, v ∈ ws)
    (h : refuted Z (Z.masks k) (Z.rows k) base gone known no ds cs = true) : False := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨C, e, P⟩ := puts_sound S B K
  rw [e] at h₂
  have out : ∀ v ∈ gone ++ no, v ∉ ws := fun v hv => (List.mem_append.mp hv).elim (S.absent v) (hno v)
  obtain ⟨D, hD, P'⟩ := contexts_sound S hg out (ds := ds) (Gs := [C]) (fun d hd => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ d hd)
    obtain ⟨x, hx, a⟩ := List.any_eq_true.mp a
    obtain ⟨y, hy, b⟩ := List.any_eq_true.mp b
    exact ⟨same_iff.mp a ▸ hx, Nat.eq_of_beq_eq_true b ▸ hy⟩) ⟨C, List.mem_singleton_self _, P⟩
  exact closed_sound G S hl hg out (fun v hv => (List.mem_append.mp hv).elim (fun hv =>
    G.all v (hg v hv).1 (hg v hv).2 (Nat.le_trans (length_le_of_nodup (hg v hv).1 (hg v hv).2) hl)) (hn v)) h₂ D hD P'

end

/-! ## One refutation for many absent words -/

/-- The words `ps` and `G`, each once. -/
def join : List Word → List Word → List Word
  | [], G => G
  | p :: ps, G => bif (join ps G).any (same p) then join ps G else p :: join ps G

theorem join_part {ws G : List Word} (P : Part ws G) : ∀ {ps : List Word}, (∀ p ∈ ps, p ∈ ws) → Part ws (join ps G)
  | [], _ => P
  | p :: ps, h => by
    have P' := join_part P (ps := ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    unfold join
    cases c : (join ps G).any (same p) with
    | true => exact P'
    | false =>
      exact ⟨List.nodup_cons.mpr ⟨fun h => (nomatch c.symm.trans (List.any_eq_true.mpr ⟨p, h, same_iff.mpr rfl⟩)), P'.nodup⟩,
        fun v hv => (List.mem_cons.mp hv).elim (· ▸ h p List.mem_cons_self) (P'.sub v)⟩

/-- **No table whose absent words are some of `family` has the words `base` and `known` and none of `no`.** All demands of
these words are quiet, so one certificate serves for all choices of absent words, also for none. No table has all words of one
of the lists `cuts`: so a long certificate can be cut in pieces. -/
def shared (Z : Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) (base family known no : List Word)
    (cuts : List (List Word)) (c : List Nat) : Bool :=
  match walk Z (bits Z (asked Z.xs family)) r c [Nat.lor (start (Z.look t) (join known base)) (owns Z no)] cuts with
  | some [] => true
  | _ => false

theorem shared_sound {Z : Setup} (G : Z.Good) {ws gone family known no base : List Word} (S : Lacks ws gone Z.xs)
    (hl : Z.xs.length ≤ Z.long) (hf : ∀ g ∈ family, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) (sub : ∀ g ∈ gone, g ∈ family)
    (hno : ∀ v ∈ no, v ∉ ws) (hn : ∀ v ∈ no, v ∈ Z.words) (B : Part ws base) (K : ∀ v ∈ known, v ∈ ws) {c : List Nat} {k : Nat}
    {cuts : List (List Word)} (hk : ∀ l ∈ cuts, (∀ v ∈ l, v ∈ Z.words ∧ v ∉ no) ∧ ¬ ∀ v ∈ l, v ∈ ws)
    (h : shared Z (Z.masks k) (Z.rows k) base family known no cuts c = true) : False := by
  have P := join_part B K
  unfold shared at h
  match e : walk Z (bits Z (asked Z.xs family)) (Z.rows k) c
      [Nat.lor (start (Z.look (Z.masks k)) (join known base)) (owns Z no)] cuts, h with
  | some [], _ =>
    obtain ⟨_, h, _⟩ := walk_sound G S hl hno (fun v _ => bits_own G hl (fun _ h => h) hf v) hk e ⟨_, List.mem_cons_self, by
      rw [Missing.start_look G fun v hv => in_words G S hl (P.sub v hv)]
      exact fits_start G S hl hno (fun g hg => hf g (sub g hg)) hn P fun g hg m hm =>
        .inl (bits_bit.mpr ⟨(g, m), List.mem_flatMap.mpr ⟨m, hm, List.mem_map_of_mem (sub g hg)⟩, rfl⟩)⟩
    cases h

end Cleap.Trace.Obs.FieldsEnv.Quiet
