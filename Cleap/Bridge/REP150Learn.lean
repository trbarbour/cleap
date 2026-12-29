import Cleap.Bridge.REP128Open
import Cleap.Bridge.Regions

/-!
# Cleap.Bridge.REP150Learn: a search that keeps what it has refuted (step REP150)

doc/TASK-LEAN-AFTER-1314.md; doc/DESIGN.md D24, D33, Q22. A table lacks some given words `gone`, and each demand has one word,
or two if one of them serves it. A state of the search has the words that are known to be in the table. When the search has
refuted a state, only some of its words were used. A *lesson* is such a set of words: no table has all of them. A later state
with these words is refuted at once, and also a state with the same words under other names of the fields, if these names
only exchange the words `gone`.

* **`walk`**: the search. A certificate says at which demand to go on, or which lesson to use. Nothing relies on it.
* `lessons`: the known lessons, with all renamings. `teach`: a certificate for each of some new lessons, which may use those
  before them. `Course`: the words `gone`, the renamings, all lessons and certificates, cut into parts.
* **`Course.sound`**: if the kernel accepts the parts, all lessons hold. The first parts can be premises, such as "it isn't one of
  these tables"; then the lessons are about the other tables.
* **`none_left`**: if the kernel accepts each part, and one of the lessons is the empty set, there is no table.

The kernel runs these programs, on the tables of step REP128.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Learn

open Absent (Word)
open Reuse (Setup Tree inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## Other names -/

/-- Exchanges two fields. -/
def swap (a b x : Nat) : Nat := bif Nat.beq x a then b else bif Nat.beq x b then a else x

/-- Some exchanges, the last one first. -/
def turn : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (a, b) :: t, x => swap a b (turn t x)

theorem swap_swap {a b x : Nat} : swap a b (swap a b x) = x := by
  unfold swap
  cases h₁ : Nat.beq x a with
  | true =>
    obtain rfl := Nat.eq_of_beq_eq_true h₁
    simp only [Bool.cond_true]
    cases h₂ : Nat.beq b x with
    | true => exact Nat.eq_of_beq_eq_true h₂
    | false => rw [Nat.beq_refl]; rfl
  | false =>
    simp only [Bool.cond_false]
    cases h₂ : Nat.beq x b with
    | true => simp only [Bool.cond_true]; rw [Nat.beq_refl]; exact (Nat.eq_of_beq_eq_true h₂).symm
    | false => simp only [Bool.cond_false]; rw [h₁, h₂]; rfl

theorem turn_append {t u : List (Nat × Nat)} {x : Nat} : turn (t ++ u) x = turn t (turn u x) := by
  induction t with
  | nil => rfl
  | cons a t ih => exact congrArg _ ih

theorem turn_back : ∀ {t : List (Nat × Nat)} {x : Nat}, turn t.reverse (turn t x) = x
  | [], _ => rfl
  | (a, b) :: t, x => by
    rw [List.reverse_cons, turn_append]
    show turn t.reverse (swap a b (swap a b (turn t x))) = x
    rw [swap_swap, turn_back]

theorem turn_inj {t : List (Nat × Nat)} {x y : Nat} (h : turn t x = turn t y) : x = y := by
  rw [← turn_back (t := t) (x := x), h, turn_back]

/-! ## The search -/

/-- The states with one more word: the known words `s`, and `f`, the demands that have all their words. `one` has the demands
with one word. -/
noncomputable def branch (one s f : Nat) (es : List Entry) (st : Stack) : Stack :=
  List.rec st (fun e _ st => when% (Nat.beq (Nat.land f e.mask) 0)
    (.cons (Nat.lor s e.mask) (Nat.lor f (Nat.land e.mask (Nat.lor one s))) st) st) es

/-- **The search.** The last bit of each number of the certificate says whether the others are a lesson or a demand. Only
the first `lim` lessons may be used. The search ends well if no state is left. -/
noncomputable def walk (rows : Tree Row) (known : Tree Nat) (one lim : Nat) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => Stack.rec true (fun _ _ _ _ => false) st)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun s f t _ =>
      when% (Nat.beq (Nat.land c 1) 1)
        (when% (Nat.blt (Nat.shiftRight c 1) lim)
          (Option.rec (motive := fun _ => Bool) false (fun b => when% (Nat.beq (Nat.land s b) b) (next t) false)
            (get known (Nat.shiftRight c 1))) false)
        (Option.rec (motive := fun _ => Bool) false (fun r =>
          when% (Nat.beq (Nat.land f r.one) 0) (next (branch one s f r.words t)) false)
          (get rows (Nat.shiftRight c 1)))) st) cs

/-- Goes on with the state that has some more words, given by their numbers. -/
noncomputable def load (size one : Nat) (es : Tree Entry) (go : Nat → Nat → Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) go (fun w _ next s f =>
    Option.rec (motive := fun _ => Bool) (next s f) (fun e => when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own size)) 0)
      (next (Nat.lor s e.mask) (Nat.lor f (Nat.land e.mask (Nat.lor one s)))) (next s f)) (get es w)) ws

/-- The bit of a word in a state. -/
noncomputable def ownBit (Z : Setup) (w : Word) : Nat := bit (Nat.add Z.size (code Z w))

/-- These bits of some words. -/
noncomputable def shut (Z : Setup) (gone : List Word) : Nat := List.rec 0 (fun w _ s => Nat.lor (ownBit Z w) s) gone

/-- The demands that the words `gone` serve. -/
noncomputable def both (Z : Setup) (gone : List Word) : Nat :=
  List.rec 0 (fun g _ s => Nat.lor (List.rec 0 (fun m _ s => Nat.lor (bit (code Z (m :: drop m g))) s) Z.xs) s) gone

/-- All other bits. -/
noncomputable def single (Z : Setup) (gone : List Word) : Nat :=
  (fun a => Nat.xor a (Nat.land a (both Z gone))) (Nat.pred (Nat.shiftLeft 1 (Nat.add Z.size Z.size)))

/-- The bits of the words with other names, by the number of the word. -/
noncomputable def turned (Z : Setup) (t : List (Nat × Nat)) : List Nat := Z.words.map fun w => ownBit Z (w.map (turn t))

/-- The value for a number in a list, looked up in a tree. -/
noncomputable def at_ (t : Tree Nat) (l : List Nat) (n : Nat) : Nat :=
  Option.rec (Option.rec 0 (fun x => x) l[n]?) (fun x => x) (get t n)

/-- A lesson with other names, for one tree. -/
noncomputable def lesson (l : List Nat) (t : Tree Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun n _ s => Nat.lor (at_ t l n) s) ws

/-- All lessons with all renamings. -/
noncomputable def lessons (Z : Setup) (k : Nat) (ts : List (List (Nat × Nat))) (ls : List (List Nat)) : List Nat :=
  ls.flatMap fun ws => ts.map fun t => lesson (turned Z t) (Tree.build k (turned Z t)) ws

/-- Whether each certificate refutes its lesson, with those before it. Each table has the empty word, number 0. -/
noncomputable def teach (Z : Setup) (k : Nat) (gone : List Word) (known : Tree Nat) (each : Nat) (ls : List (List Nat)) :
    Nat → List (List Nat) → Bool :=
  List.rec (motive := fun _ => Nat → List (List Nat) → Bool) (fun _ _ => true) (fun ws _ next lim css =>
    List.rec (motive := fun _ => Bool) false (fun cs css _ =>
      when% (load Z.size (single Z gone) (entries Z k) (fun s f => walk (rows Z k) known (single Z gone) lim cs (.cons s f .nil))
        (0 :: ws) 0 (shut Z gone)) (next (Nat.add lim each) css) false) css) ls

/-- A list of numbers, cut after each 0. -/
def cut : List Nat → List Nat → List (List Nat)
  | [], _ => []
  | x :: xs, l => bif Nat.beq x 0 then l.reverse :: cut xs [] else cut xs (x :: l)

/-- The words `gone`, the renamings, and all lessons with their certificates, in parts. -/
structure Course where
  /-- The words that no table has. -/
  gone : List Word
  /-- The renamings, as exchanges of two fields. -/
  turns : List (List (Nat × Nat))
  /-- The lessons of each part, with 0 after each. -/
  parts : List (List Nat)
  /-- Their certificates. -/
  steps : List (List Nat)

/-- The lessons of some parts. -/
def told (ps : List (List Nat)) : List (List Nat) := ps.flatMap fun p => cut p []

/-- **Whether a part is right.** `deep` is the depth of the tree of the lessons. -/
noncomputable def Course.check (C : Course) (Z : Setup) (k deep i : Nat) : Bool :=
  teach Z k C.gone (Tree.build deep (lessons Z k C.turns (told C.parts))) C.turns.length (cut (C.parts[i]?.getD []) [])
    (Nat.mul C.turns.length (told (C.parts.take i)).length) (cut (C.steps[i]?.getD []) [])

/-- A renaming only exchanges the words `gone`. -/
def fair (xs : List Nat) (gone : List Word) (t : List (Nat × Nat)) : Bool :=
  (gone.map (List.map (turn t.reverse))).isPerm gone && xs.all fun x => decide (turn t x ∈ xs ∧ turn t.reverse x ∈ xs)

/-- What is needed of the words `gone`: no two serve the same demand. -/
def apart (xs : List Nat) (gone : List Word) : Bool :=
  gone.all (fun g => decide (g.Nodup ∧ ∀ x ∈ g, x ∈ xs)) &&
    xs.all fun m => decide (gone.map (without m)).Nodup

/-! ## Nothing is lost -/

section
variable {Z : Setup} (G : Z.Good) {ws gone : List Word} (S : Lacks ws gone Z.xs) (hl : Z.xs.length ≤ Z.long)

include G in
/-- The words are numbered by their places. -/
theorem code_at {n : Nat} {v : Word} (hv : Z.words[n]? = some v) : Z.code v = n := by
  have a : (Z.words.map Z.code)[n]? = some (Z.code v) := by rw [List.getElem?_map, hv]; rfl
  rw [G.apart] at a
  obtain ⟨hn, a⟩ := List.getElem?_eq_some_iff.mp a
  rw [List.getElem_range] at a
  exact a.symm

theorem one_quota {m : Nat} (hm : m ∈ Z.xs) (ha : apart Z.xs gone = true) {u : Word} : serving m u gone ≤ 1 := by
  have hn := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2 m hm)
  rw [Lacks.serving_count]
  exact List.nodup_iff_count.mp hn u

/-- What a state says: the words `H` are in the table, and `s` has their bits. `f` has the demands all of whose words are
known, and words that are known or not in the table. -/
structure Holds (Z : Setup) (ws : List Word) (H : Word → Prop) (s f : Nat) : Prop where
  /-- The words are in the table. -/
  sub : ∀ v, H v → v ∈ ws
  /-- A demand has its bit exactly if one of them serves it. -/
  served : ∀ m u, m :: u ∈ Z.words → (s.testBit (Z.code (m :: u)) = true ↔ ∃ v, H v ∧ without m v = u)
  /-- A word has its bit exactly if it is one of them. -/
  known : ∀ v ∈ Z.words, (s.testBit (Z.size + Z.code v) = true ↔ H v)
  /-- These demands have no other word. -/
  full : ∀ m u, m :: u ∈ Z.words → (f.testBit (Z.code (m :: u)) = true ↔ ∀ v ∈ ws, without m v = u → H v)
  /-- These words aren't new. -/
  shut : ∀ v ∈ Z.words, f.testBit (Z.size + Z.code v) = true → v ∈ ws → H v

/-- What a state says, for some words. -/
def Fits (Z : Setup) (ws : List Word) (s f : Nat) : Prop := ∃ H, Holds Z ws H s f

theorem ownBit_iff {w : Word} {b : Nat} : (ownBit Z w).testBit b = true ↔ b = Z.size + Z.code w := by
  unfold ownBit; rw [bit_iff, code_eq]; exact Iff.rfl

include G hl in
theorem both_bit (ha : apart Z.xs gone = true) {m : Nat} {u : Word} (hd : m :: u ∈ Z.words) :
    (both Z gone).testBit (Z.code (m :: u)) = true ↔ ∃ g ∈ gone, without m g = u := by
  refine (union_bit (f := fun g => (List.rec 0 (fun m _ s => Nat.lor (bit (code Z (m :: drop m g))) s) Z.xs : Nat))).trans ?_
  refine exists_congr fun g => and_congr_right fun hg => ?_
  rw [union_bit]
  have hg := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).1 g hg)
  constructor
  · rintro ⟨m', hm', e⟩
    rw [bit_iff, code_eq, drop_eq] at e
    obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (ask_of G hl hg.1 hg.2 hm') e)
    rfl
  · rintro rfl
    exact ⟨m, (G.only _ hd).2.1 m List.mem_cons_self, by rw [bit_iff, code_eq, drop_eq]⟩

theorem single_bit {b : Nat} (hb : b < Z.size + Z.size) :
    (single Z gone).testBit b = true ↔ ¬ (both Z gone).testBit b = true := by
  have e : (Nat.pred (Nat.shiftLeft 1 (Nat.add Z.size Z.size))).testBit b = true := by
    have : Nat.pred (Nat.shiftLeft 1 (Nat.add Z.size Z.size)) = 2 ^ (Z.size + Z.size) - 1 := by
      show Nat.pred (1 <<< (Z.size + Z.size)) = _
      rw [Nat.one_shiftLeft]; rfl
    rw [this]; exact Reuse.ones_bit hb
  show ((_ ^^^ (_ &&& _) : Nat).testBit b = true) ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, e]
  cases (both Z gone).testBit b <;> decide

include G S hl

/-- **A new word of the table.** -/
theorem Holds.add {H : Word → Prop} {s f : Nat} (h : Holds Z ws H s f) (ha : apart Z.xs gone = true) {v : Word}
    (hv : v ∈ ws) (new : ¬ H v) {k : Nat} :
    Fits Z ws (Nat.lor s (entry Z k v).mask) (Nat.lor f (Nat.land (entry Z k v).mask (Nat.lor (single Z gone) s))) := by
  have mv := Pairs.in_words G S hl hv
  have own {x : Word} (hx : x ∈ Z.words) : (entry Z k v).mask.testBit (Z.size + Z.code x) = true ↔ x = v := by
    rw [mask_bit]
    constructor
    · rintro (e | ⟨m', hm', e⟩)
      · exact code_inj G hx mv (Nat.add_left_cancel e)
      · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)
          (e ▸ code_lt G (ask_of G hl (S.nodup v hv) (S.over v hv) hm'))).elim
    · rintro rfl; exact .inl rfl
  have ask {m : Nat} {u : Word} (hd : m :: u ∈ Z.words) :
      (entry Z k v).mask.testBit (Z.code (m :: u)) = true ↔ without m v = u := by
    rw [mask_bit]
    constructor
    · rintro (e | ⟨m', hm', e⟩)
      · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
      · obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (ask_of G hl (S.nodup v hv) (S.over v hv) hm') e)
        rfl
    · rintro rfl
      exact .inr ⟨m, (G.only _ hd).2.1 m List.mem_cons_self, rfl⟩
  refine ⟨fun x => H x ∨ x = v, fun x hx => hx.elim (h.sub x) (· ▸ hv), fun m u hd => ?_, fun x hx => ?_, fun m u hd => ?_,
    fun x hx => ?_⟩
  · rw [lor_bit, h.served m u hd, ask hd]
    constructor
    · rintro (⟨x, hx, e⟩ | e)
      · exact ⟨x, .inl hx, e⟩
      · exact ⟨v, .inr rfl, e⟩
    · rintro ⟨x, hx | rfl, e⟩
      · exact .inl ⟨x, hx, e⟩
      · exact .inr e
  · rw [lor_bit, h.known x hx, own hx]
  · have hm : m ∈ Z.xs := (G.only _ hd).2.1 m List.mem_cons_self
    have hu := (List.nodup_cons.mp (G.only _ hd).1).2
    have hi : ∀ x ∈ u, x ∈ Z.xs ∧ x ≠ m := fun x hx => ⟨(G.only _ hd).2.1 x (List.mem_cons_of_mem _ hx),
      fun e => (List.nodup_cons.mp (G.only _ hd).1).1 (e ▸ hx)⟩
    have hb : Z.code (m :: u) < Z.size + Z.size := Nat.lt_of_lt_of_le (code_lt G hd) (Nat.le_add_right _ _)
    have q := one_quota hm ha (u := u)
    rw [lor_bit, h.full m u hd, land_bit, lor_bit, ask hd, single_bit hb, both_bit G hl ha hd, h.served m u hd]
    constructor
    · rintro (a | ⟨e, a | ⟨g, hg, a⟩⟩) x hx e'
      · exact .inl (a x hx e')
      · exact .inr (S.once hm hx hv (e'.trans e.symm) fun g hg c => a ⟨g, hg, c.trans e'⟩)
      · by_cases c₁ : x = v
        · exact .inr c₁
        cases c : s.testBit (Z.size + Z.code x) with
        | true => exact .inl ((h.known x (Pairs.in_words G S hl hx)).mp c)
        | false =>
        have c := fun h' => Bool.false_ne_true (c.symm.trans ((h.known x (Pairs.in_words G S hl hx)).mpr h'))
        have c₂ : x ≠ g := fun c' => c (c' ▸ hg)
        have c₃ : v ≠ g := fun c' => new (c' ▸ hg)
        have le := S.most (G := [x, v, g]) (List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_cons.mp h with h | h
            · exact c₁ h
            · exact c₂ (List.mem_singleton.mp h), List.nodup_cons.mpr
            ⟨fun h => c₃ (List.mem_singleton.mp h), List.pairwise_singleton _ _⟩⟩) (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hx
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hv
            · exact List.mem_singleton.mp hy ▸ h.sub g hg) hm hu hi
        have three : serving m u [x, v, g] = 3 := by
          unfold serving
          rw [List.filter_cons, List.filter_cons, List.filter_cons, ite_eq_left (decide_eq_true e'),
            ite_eq_left (decide_eq_true e), ite_eq_left (decide_eq_true a)]
          rfl
        exact absurd le (by omega)
    · intro a
      by_cases e : without m v = u
      · refine .inr ⟨e, ?_⟩
        cases c : (both Z gone).testBit (Z.code (m :: u)) with
        | false => exact .inl fun a => (by rw [(both_bit G hl ha hd).mpr a] at c; cases c)
        | true =>
          refine .inr ?_
          obtain ⟨g, hg, e'⟩ := (both_bit G hl ha hd).mp c
          have two : 2 ≤ serving m u ws := by
            rw [S.quota m hm u hu hi]
            have : 0 < serving m u gone := List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, decide_eq_true e'⟩)
            omega
          unfold serving at two
          have hn := S.distinct.sublist (List.filter_sublist (p := fun v => decide (without m v = u)))
          have mem {x : Word} (h : x ∈ ws.filter fun v => decide (without m v = u)) : x ∈ ws ∧ without m x = u :=
            ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
          match l : ws.filter fun v => decide (without m v = u), two with
          | x :: y :: _, _ =>
            rw [l] at hn mem
            have hx := mem List.mem_cons_self
            have hy := mem (List.mem_cons_of_mem _ List.mem_cons_self)
            rcases a x hx.1 hx.2 with h' | rfl
            · exact ⟨x, h', hx.2⟩
            · rcases a y hy.1 hy.2 with h' | rfl
              · exact ⟨y, h', hy.2⟩
              · exact ((List.nodup_cons.mp hn).1 List.mem_cons_self).elim
      · exact .inl fun x hx e' => (a x hx e').resolve_right fun c => e (c ▸ e')
  · rw [lor_bit, land_bit, own hx]
    rintro (a | ⟨a, _⟩) hx'
    · exact .inl (h.shut x hx a hx')
    · exact .inr a

omit G in
/-- The state before the first word. -/
theorem start (ha : apart Z.xs gone = true) (G : Z.Good) : Fits Z ws 0 (shut Z gone) := by
  have z {b : Nat} : ¬ (0 : Nat).testBit b = true := fun h => by rw [Nat.zero_testBit] at h; cases h
  have sh {b : Nat} (h : (shut Z gone).testBit b = true) : ∃ g ∈ gone, b = Z.size + Z.code g := by
    obtain ⟨g, hg, e⟩ := union_bit.mp h
    exact ⟨g, hg, ownBit_iff.mp e⟩
  refine ⟨fun _ => False, nofun, fun m u _ => ⟨fun h => (z h).elim, fun ⟨_, h, _⟩ => h.elim⟩,
    fun v _ => ⟨fun h => (z h).elim, False.elim⟩, fun m u hd => ⟨fun h => ?_, fun h => ?_⟩, fun v hv h hv' => ?_⟩
  · obtain ⟨g, _, e⟩ := sh h
    exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
  · obtain ⟨hn, hi, _⟩ := G.only _ hd
    obtain ⟨v, hv, e⟩ := S.each (hi m List.mem_cons_self) (List.nodup_cons.mp hn).2 fun x hx =>
      ⟨hi x (List.mem_cons_of_mem _ hx), fun e => (List.nodup_cons.mp hn).1 (e ▸ hx)⟩
    exact (h v hv e).elim
  · obtain ⟨g, hg, e⟩ := sh h
    have hg' := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).1 g hg)
    have mg : g ∈ Z.words := G.all g hg'.1 hg'.2 (Nat.le_trans (length_le_of_nodup hg'.1 hg'.2) hl)
    exact S.absent g hg (code_inj G hv mg (Nat.add_left_cancel e) ▸ hv')

/-- **A demand with a word still missing**: one of its words is new. -/
theorem fits_push {H : Word → Prop} {s f : Nat} (h : Holds Z ws H s f) (ha : apart Z.xs gone = true) {k n : Nat} {r : Row}
    (hr : (rows Z k).get n = some r) (free : Nat.beq (Nat.land f r.one) 0 = true) (st : Stack) :
    Stack.Has (Fits Z ws) (branch (single Z gone) s f r.words st) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Tree.of_get hr)
  match d, hd with
  | [], _ =>
    show Stack.Has _ (when% (Nat.beq (Nat.land f 0) 0) _ _)
    rw [show Nat.land f 0 = 0 from Nat.and_zero f]
    refine .inl ?_
    show Fits Z ws (Nat.lor s 0) (Nat.lor f (Nat.land 0 _))
    rw [show Nat.land 0 _ = 0 from Nat.zero_and _, show Nat.lor s 0 = s from Nat.or_zero s,
      show Nat.lor f 0 = f from Nat.or_zero f]
    exact ⟨H, h⟩
  | m :: u, hd =>
    rw [row_eq G hl hd] at free ⊢
    have hm : m ∈ Z.xs := (G.only _ hd).2.1 m List.mem_cons_self
    obtain ⟨v, hv, e, new⟩ : ∃ v ∈ ws, without m v = u ∧ ¬ H v := by
      match l : ws.filter fun v => decide (without m v = u) && !s.testBit (Z.size + Z.code v) with
      | [] =>
        refine (land_zero.mp free _ ((h.full m u hd).mpr fun v hv e => ?_) (bit_iff.mpr rfl)).elim
        cases c : s.testBit (Z.size + Z.code v) with
        | true => exact (h.known v (Pairs.in_words G S hl hv)).mp c
        | false =>
          have := List.mem_filter (p := fun v => decide (without m v = u) && !s.testBit (Z.size + Z.code v)) |>.mpr
            ⟨hv, by rw [decide_eq_true e, c]; rfl⟩
          rw [l] at this; cases this
      | v :: _ =>
        obtain ⟨hv, e⟩ := List.mem_filter.mp (l ▸ List.mem_cons_self :
          v ∈ ws.filter fun v => decide (without m v = u) && !s.testBit (Z.size + Z.code v))
        obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.mp e
        refine ⟨v, hv, of_decide_eq_true e₁, fun h' => ?_⟩
        rw [(h.known v (Pairs.in_words G S hl hv)).mpr h'] at e₂; cases e₂
    have mv := Pairs.in_words G S hl hv
    have no : Nat.beq (Nat.land f (entry Z k v).mask) 0 = true := land_zero.mpr fun b h₁ h₂ => new <| by
      rcases mask_bit.mp h₂ with rfl | ⟨m', hm', rfl⟩
      · exact h.shut v mv h₁ hv
      · exact (h.full m' _ (ask_of G hl (S.nodup v hv) (S.over v hv) hm')).mp h₁ v hv rfl
    have old : ∀ {es : List Entry}, entry Z k v ∈ es → Stack.Has (Fits Z ws) (branch (single Z gone) s f es st) := by
      intro es
      induction es with
      | nil => exact nofun
      | cons e es ih =>
        intro he
        show Stack.Has _ (when% (Nat.beq (Nat.land f e.mask) 0) _ _)
        rcases List.mem_cons.mp he with rfl | he
        · rw [no]; exact .inl (h.add G S hl ha hv new)
        · cases Nat.beq (Nat.land f e.mask) 0 with
          | true => exact .inr (ih he)
          | false => exact ih he
    exact old (List.mem_map_of_mem (e ▸ mem_inserts (S.nodup v hv)))

omit G S hl in
theorem branch_old {P : Nat → Nat → Prop} {one s f : Nat} {st : Stack} (h : Stack.Has P st) : ∀ {es : List Entry},
    Stack.Has P (branch one s f es st)
  | [] => h
  | e :: es => by
    show Stack.Has _ (when% (Nat.beq (Nat.land f e.mask) 0) _ _)
    cases Nat.beq (Nat.land f e.mask) 0 with
    | true => exact .inr (branch_old h)
    | false => exact branch_old h

/-- **The search loses no table**, whatever the certificate is, if the lessons are right. -/
theorem walk_sound (ha : apart Z.xs gone = true) {k lim : Nat} {known : Tree Nat}
    (hk : ∀ n b, n < lim → known.get n = some b → Dead Z ws b) : ∀ {cs : List Nat} {st : Stack},
    walk (rows Z k) known (single Z gone) lim cs st = true → ¬ Stack.Has (Fits Z ws) st
  | [], .nil, _ => nofun
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons s f t, h => by
    have ih {st : Stack} := walk_sound ha (k := k) hk (cs := cs) (st := st)
    replace h : (when% (Nat.beq (Nat.land c 1) 1)
        (when% (Nat.blt (Nat.shiftRight c 1) lim)
          (Option.rec (motive := fun _ => Bool) false (fun b => when% (Nat.beq (Nat.land s b) b)
            (walk (rows Z k) known (single Z gone) lim cs t) false) (get known (Nat.shiftRight c 1))) false)
        (Option.rec (motive := fun _ => Bool) false (fun r => when% (Nat.beq (Nat.land f r.one) 0)
          (walk (rows Z k) known (single Z gone) lim cs (branch (single Z gone) s f r.words t)) false)
          (get (rows Z k) (Nat.shiftRight c 1))) : Bool) = true := h
    rw [get_eq, get_eq] at h
    intro hs
    cases c₁ : Nat.beq (Nat.land c 1) 1 with
    | true =>
      rw [c₁] at h
      cases c₂ : Nat.blt (Nat.shiftRight c 1) lim with
      | false => rw [c₂] at h; cases h
      | true =>
        rw [c₂] at h
        cases e : known.get (Nat.shiftRight c 1) with
        | none => rw [e] at h; cases h
        | some b =>
          rw [e] at h
          replace h : (when% (Nat.beq (Nat.land s b) b) (walk (rows Z k) known (single Z gone) lim cs t) false : Bool) =
            true := h
          cases c₃ : Nat.beq (Nat.land s b) b with
          | false => rw [c₃] at h; cases h
          | true =>
            rw [c₃] at h
            rcases hs with ⟨H, hs⟩ | hs
            · refine hk _ b (Nat.blt_eq.mp c₂) e fun v hv hb => hs.sub v ((hs.known v hv).mp ?_)
              rw [← Nat.eq_of_beq_eq_true c₃] at hb
              exact (land_bit.mp hb).1
            · exact ih h hs
    | false =>
      rw [c₁] at h
      cases e : (rows Z k).get (Nat.shiftRight c 1) with
      | none => rw [e] at h; cases h
      | some r =>
        rw [e] at h
        replace h : (when% (Nat.beq (Nat.land f r.one) 0) (walk (rows Z k) known (single Z gone) lim cs
          (branch (single Z gone) s f r.words t)) false : Bool) = true := h
        cases c₃ : Nat.beq (Nat.land f r.one) 0 with
        | false => rw [c₃] at h; cases h
        | true =>
          rw [c₃] at h
          rcases hs with ⟨H, hs⟩ | hs
          · exact ih h (fits_push G S hl hs ha e c₃ t)
          · exact ih h (branch_old hs)

theorem load_sound (ha : apart Z.xs gone = true) {k : Nat} {go : Nat → Nat → Bool}
    (hg : ∀ s f, go s f = true → ¬ Fits Z ws s f) : ∀ {l : List Nat} {s f : Nat}, (∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws) →
      load Z.size (single Z gone) (entries Z k) go l s f = true → ¬ Fits Z ws s f
  | [], s, f, _, h => hg s f h
  | n :: l, s, f, hw, h => by
    have ih {s f : Nat} := load_sound ha (k := k) hg (l := l) (s := s) (f := f) fun v hv h =>
      hw v hv (List.mem_cons_of_mem _ h)
    replace h : (Option.rec (motive := fun _ => Bool) (load Z.size (single Z gone) (entries Z k) go l s f) (fun e =>
      when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own Z.size)) 0)
        (load Z.size (single Z gone) (entries Z k) go l (Nat.lor s e.mask)
          (Nat.lor f (Nat.land e.mask (Nat.lor (single Z gone) s))))
        (load Z.size (single Z gone) (entries Z k) go l s f)) (get (entries Z k) n) : Bool) = true := h
    rw [get_eq] at h
    cases e : (entries Z k).get n with
    | none => rw [e] at h; exact ih h
    | some x =>
      rw [e] at h
      obtain ⟨v, hv, rfl, rfl⟩ : ∃ v ∈ Z.words, Z.code v = n ∧ entry Z k v = x := by
        have h := Tree.get_at e
        rw [List.getElem?_map] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨v, List.mem_of_getElem? hv, code_at G hv, rfl⟩
      replace h : (when% (Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0) _ _ : Bool) = true := h
      cases c : Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0 with
      | false => rw [c] at h; exact ih h
      | true =>
        rw [c] at h
        rintro ⟨H, F⟩
        have new : ¬ H v := fun hv' => land_zero.mp c _ ((F.known v hv).mpr hv') (shift_own.mpr (by rw [code_eq]))
        exact ih h (F.add G S hl ha (hw v hv List.mem_cons_self) new)

end

/-! ## Lessons -/

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {gone : List Word}
variable {P : List Word → Prop}

/-- **A lesson**: no table with `P` and without the words `gone` has all words with these numbers. -/
def Told (P : List Word → Prop) (Z : Setup) (gone : List Word) (l : List Nat) : Prop :=
  ∀ ws, P ws → Lacks ws gone Z.xs → ¬ ∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws

theorem at_eq {k : Nat} {l : List Nat} {n x : Nat} (h : l[n]? = some x) : at_ (Tree.build k l) l n = x := by
  unfold at_
  rw [get_eq]
  cases e : (Tree.build k l).get n with
  | none => rw [h]
  | some y => exact Option.some.inj ((Tree.get_at e).symm.trans h)

include G

/-- **A lesson holds with other names**, if these only exchange the words `gone`. -/
theorem lesson_sound {t : List (Nat × Nat)} (ht : fair Z.xs gone t = true) {l : List Nat} (h : Told P Z gone l)
    {k : Nat} {ws : List Word} (hw : P (ws.map (List.map (turn t.reverse)))) (S : Lacks ws gone Z.xs) : Dead Z ws (lesson (turned Z t) (Tree.build k (turned Z t)) l) := by
  obtain ⟨p, hx⟩ := Bool.and_eq_true_iff.mp ht
  have p := Cleap.Bridge.Regions.isPerm_sound p
  have hx := fun x h => of_decide_eq_true (List.all_eq_true.mp hx x h)
  intro hs
  have back {v : Word} : (v.map (turn t)).map (turn t.reverse) = v := by
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => turn_back).trans (List.map_id' v)
  have forth {x : Nat} : turn t (turn t.reverse x) = x := by
    have := turn_back (t := t.reverse) (x := x)
    rwa [List.reverse_reverse] at this
  have S' : Lacks (ws.map (List.map (turn t.reverse))) gone Z.xs :=
    ((S.map fun _ _ => turn_inj).perm p).congr fun x => ⟨fun h => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact (hx y hy).2, fun h => List.mem_map.mpr ⟨turn t x, (hx x h).1, turn_back⟩⟩
  refine h _ hw S' fun v hv hc => List.mem_map.mpr ⟨v.map (turn t), ?_, back⟩
  have mv : v.map (turn t) ∈ Z.words := by
    obtain ⟨hn, hi, hs⟩ := G.only v hv
    refine G.all _ (nodup_map hn fun x _ y _ => turn_inj) (fun y hy => ?_) (by rw [List.length_map]; exact hs)
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hy
    exact (hx x (hi x hx')).1
  refine hs _ mv (union_bit.mpr ⟨_, hc, ?_⟩)
  have : (turned Z t)[Z.code v]? = some (ownBit Z (v.map (turn t))) := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hv
    have := code_at G (List.getElem?_eq_some_iff.mpr ⟨hi, e⟩)
    unfold turned
    rw [this, List.getElem?_map, List.getElem?_eq_getElem hi, e]; rfl
  rw [at_eq this, ownBit_iff]

omit G in
theorem lessons_at {k : Nat} {ts : List (List (Nat × Nat))} {A B : List (List Nat)} {n b : Nat}
    (hn : n < ts.length * A.length) (h : (lessons Z k ts (A ++ B))[n]? = some b) :
    ∃ l ∈ A, ∃ t ∈ ts, b = lesson (turned Z t) (Tree.build k (turned Z t)) l := by
  have e : (lessons Z k ts A).length = ts.length * A.length := by
    unfold lessons
    clear hn h
    induction A with
    | nil => rfl
    | cons a A ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons, Nat.mul_succ, Nat.add_comm]
  unfold lessons at h e
  rw [List.flatMap_append, List.getElem?_append_left (e ▸ hn)] at h
  obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp (List.mem_of_getElem? h)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  exact ⟨l, hl, t, ht, rfl⟩

include hl

theorem teach_sound (ha : apart Z.xs gone = true) {ts : List (List (Nat × Nat))} (ht : ts.all (fair Z.xs gone) = true)
    (hP : ∀ t ∈ ts, ∀ ws, P ws → P (ws.map (List.map (turn t.reverse))))
    {k deep : Nat} {all : List (List Nat)} : ∀ {ls css A B : List (List Nat)}, all = A ++ (ls ++ B) → (∀ l ∈ A, Told P Z gone l) →
      teach Z k gone (Tree.build deep (lessons Z k ts all)) ts.length ls (Nat.mul ts.length A.length) css = true →
      ∀ l ∈ ls, Told P Z gone l
  | [], _, _, _, _, _, _ => nofun
  | _ :: _, [], _, _, _, _, h => nomatch h
  | l :: ls, cs :: css, A, B, e, hA, h => by
    replace h : (when% (load Z.size (single Z gone) (entries Z k) (fun s f => walk (rows Z k)
        (Tree.build deep (lessons Z k ts all)) (single Z gone) (Nat.mul ts.length A.length) cs (.cons s f .nil)) (0 :: l) 0 (shut Z gone))
      (teach Z k gone (Tree.build deep (lessons Z k ts all)) ts.length ls (Nat.add (Nat.mul ts.length A.length) ts.length) css)
      false : Bool) = true := h
    cases c : (load Z.size (single Z gone) (entries Z k) (fun s f => walk (rows Z k)
        (Tree.build deep (lessons Z k ts all)) (single Z gone) (Nat.mul ts.length A.length) cs (.cons s f .nil)) (0 :: l) 0 (shut Z gone)) with
    | false => rw [c] at h; cases h
    | true =>
      rw [c] at h
      have one : Told P Z gone l := fun ws hp S hw => by
        refine load_sound G S hl ha (fun s f h F => ?_) (fun v hv hc => ?_) c (start S hl ha G)
        case refine_2 =>
          rcases List.mem_cons.mp hc with hc | hc
          · have e : Z.code [] = 0 := by
              show Reuse.rank Z.ks [] [] = 0
              unfold Reuse.rank; cases Z.ks <;> rfl
            exact code_inj G hv (Pairs.in_words G S hl S.empty) (hc.trans e.symm) ▸ S.empty
          · exact hw v hv hc
        refine walk_sound G S hl ha (fun n b hn hb => ?_) h (.inl F)
        have hb := Tree.get_at hb
        rw [e] at hb
        obtain ⟨l', hl', t, ht', rfl⟩ := lessons_at hn hb
        exact lesson_sound G (List.all_eq_true.mp ht t ht') (hA l' hl') (hP t ht' ws hp) S
      have hA' : ∀ x ∈ A ++ [l], Told P Z gone x := fun x hx => (List.mem_append.mp hx).elim (hA x) fun hx =>
        List.mem_singleton.mp hx ▸ one
      have ih := teach_sound ha ht hP (all := all) (ls := ls) (css := css) (A := A ++ [l]) (B := B)
        (by rw [e, List.append_assoc]; rfl) hA' (by rw [List.length_append]; exact h)
      exact fun x hx => (List.mem_cons.mp hx).elim (· ▸ one) (ih x)

/-- **All lessons hold**, if the first `b` parts are given and each other part is right. -/
theorem Course.sound {C : Course} (ha : apart Z.xs C.gone = true) (ht : C.turns.all (fair Z.xs C.gone) = true)
    (hP : ∀ t ∈ C.turns, ∀ ws, P ws → P (ws.map (List.map (turn t.reverse)))) {k deep b : Nat}
    (hb : ∀ l ∈ told (C.parts.take b), Told P Z C.gone l) (h : ∀ i, b ≤ i → i < C.parts.length → C.check Z k deep i = true) :
    ∀ i, b ≤ i → i ≤ C.parts.length → ∀ l ∈ told (C.parts.take i), Told P Z C.gone l
  | 0, h₀, _ => Nat.le_zero.mp h₀ ▸ hb
  | i + 1, h₀, hi => by
    rcases Nat.lt_or_eq_of_le h₀ with h₀ | rfl
    case inr => exact hb
    have h₀ := Nat.le_of_lt_succ h₀
    have ih := Course.sound ha ht hP hb h i h₀ (Nat.le_of_succ_le hi)
    have hc := h i h₀ hi
    unfold Course.check at hc
    have e : C.parts = C.parts.take i ++ (C.parts[i] :: C.parts.drop (i + 1)) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have e' : told C.parts = told (C.parts.take i) ++ (cut C.parts[i] [] ++ told (C.parts.drop (i + 1))) := by
      conv => lhs; rw [e]
      unfold told
      rw [List.flatMap_append, List.flatMap_cons]
    rw [List.getElem?_eq_getElem hi, Option.getD_some] at hc
    have new := teach_sound G hl ha ht hP e' ih hc
    intro l hl'
    rw [List.take_succ_eq_append_getElem hi] at hl'
    unfold told at hl'
    rw [List.flatMap_append] at hl'
    rcases List.mem_append.mp hl' with h' | h'
    · exact ih l h'
    · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h'
      exact new l h'

/-- **If one of the lessons has no words, there is no table without the words `gone`.** -/
theorem none_left {C : Course} (ha : apart Z.xs C.gone = true) (ht : C.turns.all (fair Z.xs C.gone) = true) {k deep : Nat}
    (h : ∀ i < C.parts.length, C.check Z k deep i = true) (he : (told C.parts).any List.isEmpty = true) {ws : List Word} :
    ¬ Lacks ws C.gone Z.xs := fun S => by
  obtain ⟨l, hl', e⟩ := List.any_eq_true.mp he
  obtain rfl := List.isEmpty_iff.mp e
  exact Course.sound G hl ha ht (P := fun _ => True) (fun _ _ _ _ => trivial) (b := 0) (fun _ hl => by rw [List.take_zero] at hl; cases hl)
    (fun i _ => h i) _ (Nat.zero_le _) (Nat.le_refl _) [] (by rwa [List.take_length]) ws trivial S fun _ _ => nofun

end

end Cleap.Trace.Obs.FieldsEnv.Open.Learn
