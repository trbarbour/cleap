import Cleap.Bridge.REP62Tight

/-!
# Cleap.Bridge.REP62Search: a search for all normalized tight tables, with a proof that it skips none (step REP62)

doc/TASK-LEAN-AFTER-811.md; doc/NOTE-SEVEN-FIELDS.md; doc/DESIGN.md D24, D33, Q22. A *demand* `m :: u` is a letter `m`
and a word `u` without it. A word *serves* it if it is `u` once `m` is taken out. A tight table has exactly one word for
each demand. So the search takes a demand that isn't served yet, and tries each word that serves it and shares no demand
with the words that are there.

Which demand comes next is not decided here. It is the *certificate*: a list of numbers, made by a program that nothing
relies on. A poor choice makes the search longer. It can't lose a table.

* `read`: the certificate from lines of hexadecimal digits, three for each number.
* `rank`, `mask`: numbers for words, and the set of demands that a word serves, as the bits of a number. Each word has a
  bit of its own too, so a state of the search is one number.
* `run`: the search. It keeps a stack of states and refuses to end while one is left.
* **`run_sound`**, **`search_complete`**: each normalized tight table is one of the states that `run` returns.
* **`search_tight`**: and each of these states is a normalized tight table. So the search returns exactly these tables.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Search

/-! ## The program -/

/-- The words that become `u` if `m` is taken out, except `u` itself. -/
def inserts (m : Nat) : List Nat → List (List Nat)
  | [] => [[m]]
  | x :: u => (m :: x :: u) :: (inserts m u).map (x :: ·)

/-- How many of the letters in the list are smaller than `x`. -/
def below (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => bif Nat.blt y x then Nat.succ (below x ys) else below x ys

/-- The place of a word in alphabetic order. `ks` has the number of words that begin with a given letter, then with two
given letters, and so on; `seen` has the letters before. That it is this place isn't used: `Setup.apart` is checked. -/
def rank : List Nat → List Nat → List Nat → Nat
  | k :: ks, seen, x :: w => Nat.succ (Nat.add (Nat.mul (Nat.sub x (below x seen)) k) (rank ks (x :: seen) w))
  | _, _, _ => 0

/-- What a search needs: the letters, and a number for each word. -/
structure Setup where
  /-- The letters. -/
  xs : List Nat
  /-- For `rank`. -/
  ks : List Nat
  /-- The words, in the order of their numbers. -/
  words : List (List Nat)
  /-- A number above that of each word. -/
  size : Nat

namespace Setup

variable (S : Setup)

/-- The number of a word. -/
def code (w : List Nat) : Nat := rank S.ks [] w

/-- The bits of a word: one for each demand that it serves, and one of its own above all demands. -/
def mask (w : List Nat) : Nat :=
  S.xs.foldr (fun m s => Nat.lor (Nat.shiftLeft 1 (S.code (m :: without m w))) s)
    (Nat.shiftLeft 1 (Nat.add S.size (S.code w)))

end Setup

/-- A tree to look things up by number. -/
inductive Tree (α : Type) where
  /-- Nothing. -/
  | leaf : Tree α
  /-- The first value, and the trees for odd and for even numbers. -/
  | node : α → Tree α → Tree α → Tree α

namespace Tree

variable {α : Type}

/-- The values at the even places of a list if the flag is set, at the odd places otherwise. -/
def half : Bool → List α → List α
  | _, [] => []
  | true, x :: xs => x :: half false xs
  | false, _ :: xs => half true xs

/-- The tree of a list, up to a depth. -/
def build : Nat → List α → Tree α
  | 0, _ | _ + 1, [] => .leaf
  | d + 1, x :: xs => .node x (build d (half true xs)) (build d (half false xs))

/-- The value for a number: `fuel` limits the steps down. -/
def get : Nat → Tree α → Nat → Option α
  | 0, _, _ | _ + 1, .leaf, _ => none
  | f + 1, .node x l r, n =>
    bif Nat.beq n 0 then some x
    else bif Nat.beq (Nat.mod n 2) 1 then get f l (Nat.div n 2) else get f r (Nat.pred (Nat.div n 2))

end Tree

/-- The states after a word is added, for each of the words that shares no bit with the state. -/
def push (s : Nat) : List Nat → List Nat → List Nat
  | [], st => st
  | e :: es, st => bif Nat.beq (Nat.land s e) 0 then Nat.lor s e :: push s es st else push s es st

/-- One number of the certificate, for the state on top of the stack: `[]` says that all demands are served, and the state
is kept. A demand is refused if it is served. -/
def step (S : Setup) (full s : Nat) (st acc : List Nat) : Option (List Nat) → Option (List Nat × List Nat)
  | none => none
  | some [] => bif Nat.beq (Nat.land s full) full then some (st, s :: acc) else none
  | some (m :: u) => bif Nat.beq (Nat.land s (Nat.shiftLeft 1 (S.code (m :: u)))) 0
      then some (push s ((u :: inserts m u).map S.mask) st, acc) else none

/-- **The search.** It returns the states in which each demand is served, once no other state is left. -/
def run (S : Setup) (d full : Nat) (t : Tree (List Nat)) : List Nat → List Nat → List Nat → Option (List Nat)
  | [], [], acc => some acc
  | [], _ :: _, _ | _ :: _, [], _ => none
  | c :: cs, s :: st, acc => match step S full s st acc (t.get d c) with
    | none => none
    | some (st', acc') => run S d full t cs st' acc'

/-- The state with the given words, if no two share a bit. -/
def begin (S : Setup) : List (List Nat) → Nat → Option Nat
  | [], s => some s
  | w :: ws, s => bif Nat.beq (Nat.land s (S.mask w)) 0 then begin S ws (Nat.lor s (S.mask w)) else none

/-- The pairs in the order of the letters. -/
def pairs : List Nat → List (List Nat)
  | [] => []
  | x :: xs => xs.map (fun y => [x, y]) ++ pairs xs

/-- The search from the increasing pairs. `d` is a depth for the tree. -/
def search (S : Setup) (d : Nat) (cert : List Nat) : Option (List Nat) :=
  match begin S (pairs S.xs) 0 with
  | none => none
  | some s => run S d (Nat.sub (Nat.shiftLeft 1 S.size) 2) (Tree.build d S.words) cert [s] []

/-- The numbers in one line, in front of `acc`: digits to the base 4096, after a first digit 1. -/
def unpack : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, n, acc => bif Nat.ble n 1 then acc else unpack f (Nat.shiftRight n 12) (Nat.mod n 4096 :: acc)

/-- The numbers in some lines, of at most 40 numbers each. -/
def read : List Nat → List Nat
  | [] => []
  | n :: ns => unpack 40 n [] ++ read ns

/-- The setup for the letters `0` to `n - 1`. -/
def setup (n : Nat) (ks : List Nat) (size : Nat) : Setup := ⟨List.range n, ks, seqs (List.range n) n, size⟩

/-- The table that a state stands for. -/
def Holds (S : Setup) (s : Nat) (w : List Nat) : Prop := s.testBit (S.size + S.code w) = true

/-! ## It skips nothing -/

/-- What is checked about a setup: the numbers of its words are `0`, `1`, `2`, and so on, and all words are there. -/
structure Setup.Good (S : Setup) : Prop where
  /-- There are letters. -/
  letters : S.xs ≠ []
  /-- Each word is there. -/
  all : ∀ w : List Nat, w.Nodup → (∀ x ∈ w, x ∈ S.xs) → w ∈ S.words
  /-- And no other. -/
  only : ∀ w ∈ S.words, w.Nodup ∧ ∀ x ∈ w, x ∈ S.xs
  /-- They are numbered in this order. -/
  apart : S.words.map S.code = List.range S.size

theorem mem_inserts {m : Nat} : ∀ {w : List Nat}, w.Nodup → w ∈ without m w :: inserts m (without m w)
  | [], _ => List.mem_cons_self
  | x :: w, h => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp h
    by_cases e : x = m
    · subst e
      have e' : without x (x :: w) = w := by
        have : without x (x :: w) = without x w := by
          rw [without, List.filter_cons, decide_eq_true rfl]; rfl
        rw [this, without_self hx]
      rw [e']
      refine List.mem_cons_of_mem _ ?_
      cases w with
      | nil => exact List.mem_cons_self
      | cons y w => exact List.mem_cons_self
    · have e' : without m (x :: w) = x :: without m w := by
        rw [without, List.filter_cons, decide_eq_false e]; rfl
      rw [e']
      rcases List.mem_cons.mp (mem_inserts (m := m) hn) with h | h
      · rw [← h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h))

theorem one_bit {i b : Nat} : (Nat.shiftLeft 1 i).testBit b = true ↔ b = i := by
  show (1 <<< i).testBit b = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff]
  exact ⟨Eq.symm, Eq.symm⟩

theorem lor_bit {a c b : Nat} : (Nat.lor a c).testBit b = true ↔ a.testBit b = true ∨ c.testBit b = true := by
  show (a ||| c).testBit b = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem land_bit {a c b : Nat} : (Nat.land a c).testBit b = true ↔ a.testBit b = true ∧ c.testBit b = true := by
  show (a &&& c).testBit b = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]

/-- Two numbers share no bit. -/
theorem land_zero {a c : Nat} : Nat.beq (Nat.land a c) 0 = true ↔ ∀ b, a.testBit b = true → c.testBit b = true → False := by
  constructor
  · intro h b ha hc
    have := land_bit.mpr ⟨ha, hc⟩
    rw [Nat.eq_of_beq_eq_true h, Nat.zero_testBit] at this
    cases this
  · intro h
    refine (Nat.beq_eq ▸ Nat.eq_of_testBit_eq fun b => ?_ : Nat.beq (Nat.land a c) 0 = true)
    rw [Nat.zero_testBit]
    cases e : (Nat.land a c).testBit b with
    | false => rfl
    | true => exact (h b (land_bit.mp e).1 (land_bit.mp e).2).elim

namespace Tree

variable {α : Type}

theorem of_mem_half {x : α} : ∀ {b : Bool} {xs : List α}, x ∈ half b xs → x ∈ xs
  | _, [], h => h
  | true, y :: xs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (of_mem_half h)
  | false, _ :: xs, h => List.mem_cons_of_mem _ (of_mem_half (b := true) h)

/-- Whatever is found was in the list. That it is at the right place isn't needed. -/
theorem of_get {x : α} : ∀ {f d n : Nat} {xs : List α}, get f (build d xs) n = some x → x ∈ xs
  | 0, _, _, _, h => nomatch h
  | _ + 1, 0, _, _, h => nomatch h
  | _ + 1, _ + 1, _, [], h => nomatch h
  | f + 1, d + 1, n, y :: xs, h => by
    unfold build get at h
    cases e : Nat.beq n 0 with
    | true =>
      rw [e] at h
      exact Option.some.inj h ▸ List.mem_cons_self
    | false =>
      rw [e] at h
      cases e' : Nat.beq (Nat.mod n 2) 1 with
      | true => rw [e'] at h; exact List.mem_cons_of_mem _ (of_mem_half (of_get h))
      | false => rw [e'] at h; exact List.mem_cons_of_mem _ (of_mem_half (of_get h))

end Tree

/-- The library's lemma for this uses the axiom of choice. -/
theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun x hx y hy e => ?_⟩
    exact Nat.lt_irrefl _ (List.mem_singleton.mp hy ▸ e ▸ List.mem_range.mp hx)

theorem setup_good {n : Nat} {ks : List Nat} {size : Nat} (h : n ≠ 0)
    (e : (setup n ks size).words.map (setup n ks size).code = List.range size) : (setup n ks size).Good where
  letters h' := h (by have := congrArg List.length h'; rwa [setup, List.length_range] at this)
  all _ hn hin := mem_seqs_of hn hin (List.length_range (n := n) ▸ length_le_of_nodup hn hin)
  only _ hw := ⟨nodup_of_mem_seqs hw, of_mem_seqs hw⟩
  apart := e

section Sound

variable {S : Setup} (G : S.Good)

include G

theorem code_lt {w : List Nat} (hw : w ∈ S.words) : S.code w < S.size :=
  List.mem_range.mp (G.apart ▸ List.mem_map_of_mem hw)

theorem code_inj {v w : List Nat} (hv : v ∈ S.words) (hw : w ∈ S.words) (e : S.code v = S.code w) : v = w := by
  have hn : (S.words.map S.code).Nodup := G.apart ▸ nodup_range S.size
  have key : ∀ {ws : List (List Nat)}, (ws.map S.code).Nodup → v ∈ ws → w ∈ ws → v = w := by
    intro ws
    induction ws with
    | nil => intro _ h; cases h
    | cons a ws ih =>
      intro hn hv hw
      obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp (List.map_cons ▸ hn)
      rcases List.mem_cons.mp hv with e₁ | hv <;> rcases List.mem_cons.mp hw with e₂ | hw
      · exact e₁.trans e₂.symm
      · exact (h₁ (e₁ ▸ e ▸ List.mem_map_of_mem hw)).elim
      · exact (h₁ (e₂ ▸ e ▸ List.mem_map_of_mem hv)).elim
      · exact ih h₂ hv hw
  exact key hn hv hw

theorem demand_mem {m : Nat} {w : List Nat} (hm : m ∈ S.xs) (hw : w ∈ S.words) : m :: without m w ∈ S.words := by
  obtain ⟨hn, hin⟩ := G.only w hw
  refine G.all _ (List.nodup_cons.mpr ⟨fun h => (mem_without.mp h).2 rfl, hn.sublist List.filter_sublist⟩) fun x hx => ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hin x (mem_without.mp hx).1

omit G in
theorem mask_bit {w : List Nat} {b : Nat} : (S.mask w).testBit b = true ↔
    b = S.size + S.code w ∨ ∃ m ∈ S.xs, b = S.code (m :: without m w) := by
  unfold Setup.mask
  generalize S.xs = xs
  induction xs with
  | nil =>
    rw [List.foldr_nil, one_bit]
    exact ⟨.inl, fun h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩
  | cons m xs ih =>
    rw [List.foldr_cons, lor_bit, one_bit, ih]
    constructor
    · rintro (h | h | ⟨m', h', h⟩)
      · exact .inr ⟨m, List.mem_cons_self, h⟩
      · exact .inl h
      · exact .inr ⟨m', List.mem_cons_of_mem _ h', h⟩
    · rintro (h | ⟨m', h', h⟩)
      · exact .inr (.inl h)
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact .inl h
        · exact .inr (.inr ⟨m', h', h⟩)

/-- The table `F` is still possible in the state `s`: each of its words is there or shares no bit with it, and each word
that is there is one of `F` with all its bits. -/
structure Fits (S : Setup) (F : List Nat → Prop) (s : Nat) : Prop where
  /-- The words of the table. -/
  word : ∀ w, F w → Holds S s w ∨ ∀ b, s.testBit b = true → (S.mask w).testBit b = true → False
  /-- The words that are there. -/
  there : ∀ w ∈ S.words, Holds S s w → F w ∧ ∀ m ∈ S.xs, s.testBit (S.code (m :: without m w)) = true

variable {F : List Nat → Prop} (T : Tight S.xs F)

include T

theorem mem_words {w : List Nat} (h : F w) : w ∈ S.words := G.all w (T.word w h).1 (T.word w h).2

omit G T in
theorem Fits.zero : Fits S F 0 where
  word _ _ := .inr fun b h _ => by rw [Nat.zero_testBit] at h; cases h
  there w _ h := by unfold Holds at h; rw [Nat.zero_testBit] at h; cases h

/-- A word of the table that shares no bit with the state can be added. -/
theorem Fits.add {s : Nat} (h : Fits S F s) {w : List Nat} (hw : F w)
    (free : ∀ b, s.testBit b = true → (S.mask w).testBit b = true → False) : Fits S F (Nat.lor s (S.mask w)) where
  word v hv := by
    have mv := mem_words G T hv
    have mw := mem_words G T hw
    by_cases e : v = w
    · exact .inl (lor_bit.mpr (.inr (mask_bit.mpr (.inl (by rw [e])))))
    · rcases h.word v hv with h | h
      · exact .inl (lor_bit.mpr (.inl h))
      · refine .inr fun b hb hb' => ?_
        rcases lor_bit.mp hb with hb | hb
        · exact h b hb hb'
        · have low : ∀ {m u}, m ∈ S.xs → u ∈ S.words → ∀ {k}, S.code (m :: without m u) = S.size + k → False :=
            fun hm hu _ e => Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G (demand_mem G hm hu))
          rcases mask_bit.mp hb with rfl | ⟨m, hm, rfl⟩ <;> rcases mask_bit.mp hb' with e' | ⟨m', hm', e'⟩
          · exact e (code_inj G mv mw (Nat.add_left_cancel e'.symm))
          · exact low hm' mv e'.symm
          · exact low hm mw e'
          · obtain ⟨rfl, e'⟩ := List.cons.inj (code_inj G (demand_mem G hm mw) (demand_mem G hm' mv) e')
            exact e (T.one m hm v w hv hw e'.symm)
  there v mv hv := by
    have mw := mem_words G T hw
    rcases lor_bit.mp hv with hv | hv
    · exact ⟨(h.there v mv hv).1, fun m hm => lor_bit.mpr (.inl ((h.there v mv hv).2 m hm))⟩
    · rcases mask_bit.mp hv with e | ⟨m, hm, e⟩
      · obtain rfl := code_inj G mv mw (Nat.add_left_cancel e)
        exact ⟨hw, fun m hm => lor_bit.mpr (.inr (mask_bit.mpr (.inr ⟨m, hm, rfl⟩)))⟩
      · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G (demand_mem G hm mw))).elim

omit G T in
theorem mem_push {s : Nat} {e : Nat} (free : Nat.beq (Nat.land s e) 0 = true) : ∀ {es st : List Nat}, e ∈ es →
    Nat.lor s e ∈ push s es st
  | e' :: es, st, h => by
    unfold push
    rcases List.mem_cons.mp h with rfl | h
    · rw [free]; exact List.mem_cons_self
    · cases Nat.beq (Nat.land s e') 0 with
      | true => exact List.mem_cons_of_mem _ (mem_push free h)
      | false => exact mem_push free h

omit G T in
theorem mem_push_of {s x : Nat} : ∀ {es st : List Nat}, x ∈ st → x ∈ push s es st
  | [], _, h => h
  | e :: es, st, h => by
    unfold push
    cases Nat.beq (Nat.land s e) 0 with
    | true => exact List.mem_cons_of_mem _ (mem_push_of h)
    | false => exact mem_push_of h

/-- **No table is lost at a demand**: if `F` is possible in `s`, then in one of the states after it. -/
theorem fits_push {s : Nat} (h : Fits S F s) {m : Nat} {u : List Nat} (hd : m :: u ∈ S.words)
    (free : Nat.beq (Nat.land s (Nat.shiftLeft 1 (S.code (m :: u)))) 0 = true) (st : List Nat) :
    ∃ s' ∈ push s ((u :: inserts m u).map S.mask) st, Fits S F s' := by
  obtain ⟨hn, hin⟩ := G.only _ hd
  obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
  have hm : m ∈ S.xs := hin m List.mem_cons_self
  obtain ⟨w, hw, rfl⟩ := T.some m hm u hu fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
  have no : ∀ b, s.testBit b = true → (S.mask w).testBit b = true → False := by
    rcases h.word w hw with h' | h'
    · exact (land_zero.mp free _ ((h.there w (mem_words G T hw) h').2 m hm) (one_bit.mpr rfl)).elim
    · exact h'
  exact ⟨_, mem_push (land_zero.mpr no) (List.mem_map_of_mem (mem_inserts (T.word w hw).1)), h.add G T hw no⟩

omit T in
theorem code_ne {m : Nat} {u : List Nat} (hd : m :: u ∈ S.words) : S.code (m :: u) ≠ 0 := fun e =>
  nomatch code_inj G hd (G.all [] .nil fun _ h => nomatch h) (e.trans (show 0 = S.code [] by
    unfold Setup.code; cases S.ks <;> rfl))

omit G T in
/-- The library's lemma for this uses the axiom of choice. -/
theorem ones_bit : ∀ {c k : Nat}, c < k → (2 ^ k - 1).testBit c = true
  | c, k + 1, h => by
    have pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [Nat.pow_succ]; omega
    rw [e]
    cases c with
    | zero => rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
    | succ c =>
      rw [Nat.testBit_succ, show (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 by omega]
      exact ones_bit (Nat.lt_of_succ_lt_succ h)

omit T in
/-- The bits of all demands. -/
theorem full_bit {d : List Nat} (hd : d ∈ S.words) (h0 : S.code d ≠ 0) :
    (Nat.sub (Nat.shiftLeft 1 S.size) 2).testBit (S.code d) = true := by
  have hlt := code_lt G hd
  generalize S.code d = c at hlt h0 ⊢
  generalize S.size = n at hlt ⊢
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have e : Nat.sub (Nat.shiftLeft 1 (k + 1)) 2 = 2 * (2 ^ k - 1) := by
    show 1 <<< (k + 1) - 2 = _
    rw [Nat.one_shiftLeft, Nat.pow_succ]
    omega
  rw [e, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)]
  exact ones_bit (Nat.lt_of_succ_lt_succ hlt)

omit T in
/-- A state that serves all demands stands for the table. -/
theorem holds_iff {s : Nat} (h : Fits S F s) (e : Nat.beq (Nat.land s (Nat.sub (Nat.shiftLeft 1 S.size) 2))
    (Nat.sub (Nat.shiftLeft 1 S.size) 2) = true) : ∀ w ∈ S.words, F w ↔ Holds S s w := by
  refine fun w hw => ⟨fun hf => ?_, fun h' => (h.there w hw h').1⟩
  rcases h.word w hf with h' | h'
  · exact h'
  · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ G.letters
    have hd := demand_mem G hm hw
    have b := full_bit G hd (code_ne G hd)
    rw [← Nat.eq_of_beq_eq_true e] at b
    exact (h' _ (land_bit.mp b).1 (mask_bit.mpr (.inr ⟨m, hm, rfl⟩))).elim

omit G T in
theorem mem_acc {d full : Nat} {t : Tree (List Nat)} {x : Nat} : ∀ {cs st acc sols : List Nat},
    run S d full t cs st acc = some sols → x ∈ acc → x ∈ sols
  | [], [], _, _, h, hx => Option.some.inj h ▸ hx
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h
  | c :: cs, s :: st, acc, sols, h, hx => by
    unfold run at h
    cases e : step S full s st acc (t.get d c) with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      refine mem_acc h ?_
      match t.get d c, e with
      | some [], e =>
        dsimp only [step] at e
        cases e' : Nat.beq (Nat.land s full) full with
        | false => rw [e'] at e; cases e
        | true => rw [e'] at e; cases e; exact List.mem_cons_of_mem _ hx
      | some (m :: u), e =>
        dsimp only [step] at e
        cases e' : Nat.beq (Nat.land s (Nat.shiftLeft 1 (S.code (m :: u)))) 0 with
        | false => rw [e'] at e; cases e
        | true => rw [e'] at e; cases e; exact hx

/-- **The search skips nothing**, whatever the certificate is: if it ends and the table is possible in one of the states on
the stack, it is one of those that are returned. -/
theorem run_sound {d : Nat} : ∀ {cs st acc sols : List Nat},
    run S d (Nat.sub (Nat.shiftLeft 1 S.size) 2) (Tree.build d S.words) cs st acc = some sols →
    (∃ s ∈ st, Fits S F s) → ∃ s ∈ sols, ∀ w ∈ S.words, F w ↔ Holds S s w
  | [], [], _, _, _, ⟨_, h, _⟩ => nomatch h
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h
  | c :: cs, s :: st, acc, sols, h, ⟨s', hs', hf⟩ => by
    unfold run at h
    cases e : step S (Nat.sub (Nat.shiftLeft 1 S.size) 2) s st acc ((Tree.build d S.words).get d c) with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      cases eg : (Tree.build d S.words).get d c with
      | none => rw [eg] at e; cases e
      | some x =>
        have hx := Tree.of_get eg
        rw [eg] at e
        match x, hx, e with
        | [], _, e =>
          dsimp only [step] at e
          cases e' : Nat.beq (Nat.land s (Nat.sub (Nat.shiftLeft 1 S.size) 2)) (Nat.sub (Nat.shiftLeft 1 S.size) 2) with
          | false => rw [e'] at e; cases e
          | true =>
            rw [e'] at e; cases e
            rcases List.mem_cons.mp hs' with rfl | hs'
            · exact ⟨s', mem_acc h List.mem_cons_self, holds_iff G hf e'⟩
            · exact run_sound h ⟨s', hs', hf⟩
        | m :: u, hx, e =>
          dsimp only [step] at e
          cases e' : Nat.beq (Nat.land s (Nat.shiftLeft 1 (S.code (m :: u)))) 0 with
          | false => rw [e'] at e; cases e
          | true =>
            rw [e'] at e; cases e
            rcases List.mem_cons.mp hs' with rfl | hs'
            · exact run_sound h (fits_push G T hf hx e' st)
            · exact run_sound h ⟨s', mem_push_of hs', hf⟩

omit G T in
theorem of_pairs : ∀ {xs : List Nat}, Normal xs F → ∀ w ∈ pairs xs, F w
  | [], _, _, h => nomatch h
  | x :: xs, hn, w, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hn
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact h₁ y hy
    · exact of_pairs h₂ w h

theorem fits_begin : ∀ {ws : List (List Nat)} {s s' : Nat}, (∀ w ∈ ws, F w) → Fits S F s → begin S ws s = some s' →
    Fits S F s'
  | [], _, _, _, h, e => Option.some.inj e ▸ h
  | w :: ws, s, s', hw, h, e => by
    unfold begin at e
    cases e' : Nat.beq (Nat.land s (S.mask w)) 0 with
    | false => rw [e'] at e; cases e
    | true =>
      rw [e'] at e
      exact fits_begin (fun v hv => hw v (List.mem_cons_of_mem _ hv))
        (h.add G T (hw w List.mem_cons_self) (land_zero.mp e')) e

/-- **Each normalized tight table is one of those that the search returns.** -/
theorem search_complete (N : Normal S.xs F) {d : Nat} {cert sols : List Nat} (h : search S d cert = some sols) :
    ∃ s ∈ sols, ∀ w ∈ S.words, F w ↔ Holds S s w := by
  unfold search at h
  cases e : begin S (pairs S.xs) 0 with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    exact run_sound G T h ⟨s, List.mem_cons_self, fits_begin G T (of_pairs N) Fits.zero e⟩

end Sound

/-! ## What it returns is a table -/

section Real

variable {S : Setup} (G : S.Good)

theorem perm_inserts {m : Nat} : ∀ {u w : List Nat}, w ∈ inserts m u → w.Perm (m :: u)
  | [], w, h => List.mem_singleton.mp h ▸ List.Perm.refl _
  | x :: u, w, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.Perm.refl _
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact ((perm_inserts hv).cons x).trans (List.Perm.swap m x u)

/-- The state is made of words that share no bit. -/
structure Real (S : Setup) (s : Nat) : Prop where
  /-- Each bit is one of a word that is there. -/
  from_word : ∀ b, s.testBit b = true → ∃ w ∈ S.words, Holds S s w ∧ (S.mask w).testBit b = true
  /-- Each such word has all its bits. -/
  all_bits : ∀ w ∈ S.words, Holds S s w → ∀ b, (S.mask w).testBit b = true → s.testBit b = true
  /-- And no two share one. -/
  apart : ∀ v ∈ S.words, ∀ w ∈ S.words, Holds S s v → Holds S s w → ∀ b, (S.mask v).testBit b = true →
    (S.mask w).testBit b = true → v = w

include G

theorem own_bit {v w : List Nat} (hv : v ∈ S.words) (hw : w ∈ S.words)
    (h : (S.mask w).testBit (S.size + S.code v) = true) : v = w := by
  rcases mask_bit.mp h with e | ⟨m, hm, e⟩
  · exact code_inj G hv hw (Nat.add_left_cancel e)
  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G (demand_mem G hm hw))).elim

theorem holds_add {s : Nat} {v w : List Nat} (hv : v ∈ S.words) (hw : w ∈ S.words) :
    Holds S (Nat.lor s (S.mask w)) v ↔ Holds S s v ∨ v = w := by
  refine lor_bit.trans (or_congr Iff.rfl ⟨own_bit G hv hw, ?_⟩)
  rintro rfl
  exact mask_bit.mpr (.inl rfl)

omit G in
theorem Real.zero : Real S 0 where
  from_word b h := by rw [Nat.zero_testBit] at h; cases h
  all_bits _ _ h := by unfold Holds at h; rw [Nat.zero_testBit] at h; cases h
  apart _ _ _ _ h := by unfold Holds at h; rw [Nat.zero_testBit] at h; cases h

theorem Real.add {s : Nat} (h : Real S s) {w : List Nat} (hw : w ∈ S.words)
    (free : Nat.beq (Nat.land s (S.mask w)) 0 = true) : Real S (Nat.lor s (S.mask w)) := by
  have free := land_zero.mp free
  refine ⟨fun b hb => ?_, fun v hv hh b hb => ?_, fun v hv x hx h₁ h₂ b hb hb' => ?_⟩
  · rcases lor_bit.mp hb with hb | hb
    · obtain ⟨v, hv, h₁, h₂⟩ := h.from_word b hb
      exact ⟨v, hv, (holds_add G hv hw).mpr (.inl h₁), h₂⟩
    · exact ⟨w, hw, (holds_add G hw hw).mpr (.inr rfl), hb⟩
  · rcases (holds_add G hv hw).mp hh with hh | rfl
    · exact lor_bit.mpr (.inl (h.all_bits v hv hh b hb))
    · exact lor_bit.mpr (.inr hb)
  · rcases (holds_add G hv hw).mp h₁ with a | rfl <;> rcases (holds_add G hx hw).mp h₂ with a' | rfl
    · exact h.apart v hv x hx a a' b hb hb'
    · exact (free b (h.all_bits v hv a b hb) hb').elim
    · exact (free b (h.all_bits x hx a' b hb') hb).elim
    · rfl

/-- The words that serve a demand are words of the setup. -/
theorem mem_row {m : Nat} {u w : List Nat} (hd : m :: u ∈ S.words) (h : w ∈ u :: inserts m u) : w ∈ S.words := by
  obtain ⟨hn, hin⟩ := G.only _ hd
  rcases List.mem_cons.mp h with rfl | h
  · exact G.all _ (List.nodup_cons.mp hn).2 fun x hx => hin x (List.mem_cons_of_mem _ hx)
  · have hp := perm_inserts h
    exact G.all _ (hp.nodup_iff.mpr hn) fun x hx => hin x (hp.mem_iff.mp hx)

omit G in
theorem push_all {P : Nat → Prop} {s : Nat} : ∀ {es st : List Nat},
    (∀ e ∈ es, Nat.beq (Nat.land s e) 0 = true → P (Nat.lor s e)) → (∀ x ∈ st, P x) → ∀ x ∈ push s es st, P x
  | [], _, _, h => h
  | e :: es, st, he, h => by
    have ih := push_all (es := es) (fun e' h' => he e' (List.mem_cons_of_mem _ h')) h
    unfold push
    cases e' : Nat.beq (Nat.land s e) 0 with
    | false => exact ih
    | true =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he e List.mem_cons_self e'
      · exact ih x hx

/-- What holds in the first state, and stays if a word is added, holds in each state that is returned. -/
theorem run_all {P : Nat → Prop} (add : ∀ s, P s → ∀ w ∈ S.words, Nat.beq (Nat.land s (S.mask w)) 0 = true →
    P (Nat.lor s (S.mask w))) {d full : Nat} : ∀ {cs st acc sols : List Nat},
    run S d full (Tree.build d S.words) cs st acc = some sols → (∀ s ∈ st, P s) →
    (∀ s ∈ acc, P s ∧ Nat.beq (Nat.land s full) full = true) → ∀ s ∈ sols, P s ∧ Nat.beq (Nat.land s full) full = true
  | [], [], _, _, h, _, ha => Option.some.inj h ▸ ha
  | [], _ :: _, _, _, h, _, _ => nomatch h
  | _ :: _, [], _, _, h, _, _ => nomatch h
  | c :: cs, s :: st, acc, sols, h, hs, ha => by
    have hs' : ∀ x ∈ st, P x := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    unfold run at h
    cases e : step S full s st acc ((Tree.build d S.words).get d c) with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      cases eg : (Tree.build d S.words).get d c with
      | none => rw [eg] at e; cases e
      | some x =>
        have hx := Tree.of_get eg
        rw [eg] at e
        match x, hx, e with
        | [], _, e =>
          dsimp only [step] at e
          cases e' : Nat.beq (Nat.land s full) full with
          | false => rw [e'] at e; cases e
          | true =>
            rw [e'] at e; cases e
            refine run_all add h hs' fun y hy => ?_
            rcases List.mem_cons.mp hy with rfl | hy
            · exact ⟨hs _ List.mem_cons_self, e'⟩
            · exact ha y hy
        | m :: u, hx, e =>
          dsimp only [step] at e
          cases e' : Nat.beq (Nat.land s (Nat.shiftLeft 1 (S.code (m :: u)))) 0 with
          | false => rw [e'] at e; cases e
          | true =>
            rw [e'] at e; cases e
            refine run_all add h (push_all (fun k hk free => ?_) hs') ha
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
            exact add s (hs s List.mem_cons_self) w (mem_row G hx hw) free

theorem begin_real : ∀ {ws : List (List Nat)} {s s' : Nat}, (∀ w ∈ ws, w ∈ S.words) → Real S s → begin S ws s = some s' →
    Real S s' ∧ (∀ v ∈ S.words, Holds S s v → Holds S s' v) ∧ ∀ w ∈ ws, Holds S s' w
  | [], _, _, _, h, e => Option.some.inj e ▸ ⟨h, fun _ _ h => h, nofun⟩
  | w :: ws, s, s', hw, h, e => by
    have mw := hw w List.mem_cons_self
    unfold begin at e
    cases e' : Nat.beq (Nat.land s (S.mask w)) 0 with
    | false => rw [e'] at e; cases e
    | true =>
      rw [e'] at e
      obtain ⟨h₁, h₂, h₃⟩ := begin_real (fun v hv => hw v (List.mem_cons_of_mem _ hv)) (h.add G mw e') e
      refine ⟨h₁, fun v hv hh => h₂ v hv ((holds_add G hv mw).mpr (.inl hh)), fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h₂ v mw ((holds_add G mw mw).mpr (.inr rfl))
      · exact h₃ v hv

theorem Real.tight {s : Nat} (h : Real S s) (e : Nat.beq (Nat.land s (Nat.sub (Nat.shiftLeft 1 S.size) 2))
    (Nat.sub (Nat.shiftLeft 1 S.size) 2) = true) : Tight S.xs fun w => w ∈ S.words ∧ Holds S s w where
  word w hw := G.only w hw.1
  some m hm u hu hin := by
    have hd : m :: u ∈ S.words := G.all _ (List.nodup_cons.mpr ⟨fun h => (hin m h).2 rfl, hu⟩) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm
      · exact (hin x hx).1
    have b := full_bit G hd (code_ne G hd)
    rw [← Nat.eq_of_beq_eq_true e] at b
    obtain ⟨w, hw, hh, hb⟩ := h.from_word _ (land_bit.mp b).1
    rcases mask_bit.mp hb with e | ⟨m', hm', e⟩
    · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (demand_mem G hm' hw) e)
      exact ⟨w, ⟨hw, hh⟩, rfl⟩
  one m hm w v hw hv e := h.apart w hw.1 v hv.1 hw.2 hv.2 (S.code (m :: without m w))
    (mask_bit.mpr (.inr ⟨m, hm, rfl⟩)) (mask_bit.mpr (.inr ⟨m, hm, by rw [e]⟩))

omit G in
theorem normal_of_pairs {F : List Nat → Prop} : ∀ {xs : List Nat}, (∀ w ∈ pairs xs, F w) → Normal xs F
  | [], _ => .nil
  | _ :: _, h => List.pairwise_cons.mpr ⟨fun _ hy => h _ (List.mem_append_left _ (List.mem_map_of_mem hy)),
      normal_of_pairs fun w hw => h w (List.mem_append_right _ hw)⟩

omit G in
theorem of_mem_pairs : ∀ {xs w : List Nat}, xs.Nodup → w ∈ pairs xs → w.Nodup ∧ ∀ x ∈ w, x ∈ xs
  | [], _, _, h => nomatch h
  | x :: xs, w, hn, h => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      refine ⟨List.nodup_cons.mpr ⟨fun e => hx (List.mem_singleton.mp e ▸ hy),
        List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton.mp hz ▸ hy)
    · obtain ⟨a, b⟩ := of_mem_pairs hn h
      exact ⟨a, fun z hz => List.mem_cons_of_mem _ (b z hz)⟩

/-- **Each state that the search returns stands for a normalized tight table.** -/
theorem search_tight (hn : S.xs.Nodup) {d : Nat} {cert sols : List Nat} (h : search S d cert = some sols) :
    ∀ s ∈ sols, Tight S.xs (fun w => w ∈ S.words ∧ Holds S s w) ∧ Normal S.xs fun w => w ∈ S.words ∧ Holds S s w := by
  have mp : ∀ w ∈ pairs S.xs, w ∈ S.words := fun w hw => G.all w (of_mem_pairs hn hw).1 (of_mem_pairs hn hw).2
  unfold search at h
  cases e : begin S (pairs S.xs) 0 with
  | none => rw [e] at h; cases h
  | some s₀ =>
    rw [e] at h
    obtain ⟨h₁, _, h₃⟩ := begin_real G mp Real.zero e
    intro s hs
    obtain ⟨⟨a, b⟩, c⟩ := run_all G (P := fun s => Real S s ∧ ∀ w ∈ pairs S.xs, Holds S s w)
      (fun s ⟨hr, hp⟩ w hw free => ⟨hr.add G hw free, fun v hv => (holds_add G (mp v hv) hw).mpr (.inl (hp v hv))⟩)
      h (fun x hx => List.mem_singleton.mp hx ▸ ⟨h₁, h₃⟩) nofun s hs
    exact ⟨a.tight G c, normal_of_pairs fun w hw => ⟨mp w hw, b w hw⟩⟩

/-- **The search returns exactly the normalized tight tables**, for whatever certificate it ends. -/
theorem search_exact (hn : S.xs.Nodup) {d : Nat} {cert sols : List Nat} (h : search S d cert = some sols)
    (F : List Nat → Prop) : (Tight S.xs F ∧ Normal S.xs F) ↔ ∃ s ∈ sols, ∀ w, F w ↔ w ∈ S.words ∧ Holds S s w := by
  constructor
  · rintro ⟨T, N⟩
    obtain ⟨s, hs, e⟩ := search_complete G T N h
    exact ⟨s, hs, fun w => ⟨fun hw => ⟨mem_words G T hw, (e w (mem_words G T hw)).mp hw⟩, fun hw => (e w hw.1).mpr hw.2⟩⟩
  · rintro ⟨s, hs, e⟩
    obtain rfl : F = fun w => w ∈ S.words ∧ Holds S s w := funext fun w => propext (e w)
    exact search_tight G hn h s hs

end Real

end Cleap.Trace.Obs.FieldsEnv.Search
