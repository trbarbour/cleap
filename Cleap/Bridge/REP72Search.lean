import Cleap.Bridge.REP72Family

/-!
# Cleap.Bridge.REP72Search: a search for bijective tables that reuses what failed (step REP72)

doc/TASK-LEAN-AFTER-867.md; doc/NOTE-ONE-EXTRA-TAIL.md, case B; doc/DESIGN.md D24, D33, Q22. A *demand* `m :: u` is a
letter `m` and a word `u` without it. A word *serves* it if it is `u` once `m` is taken out. A table with bijective
deletions has exactly one word for each demand. So the search takes a demand that isn't served, and tries each word that
serves it and shares no demand with the words that are there.

A branch also ends if the words that are there include some that are known to be refuted, under any names of the letters and
in either direction. So a refutation is found once and used for each of its images.

Which demand comes next, and where a refuted set is used, is the *certificate*. It is made by a program that nothing relies
on. A poor one makes the search fail or takes longer. It can't lose a table.

* `run`: the search. A state is one number, with a bit for each demand that is served and one for each word that is there.
  The rows of the demands are in a tree, so the kernel works each of them out once.
* **`run_sound`**: a table that is possible at the start is one of the states that `run` returns.
* **`Item`**, `checkAll`, **`all_refuted`**: a list of refutations, each of which may use those before it.
* `tables`, **`tables_exact`**: exactly the tables with some given words. `whole_real`: a check that
  given words are a table.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Reuse

open Bij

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
given letters, and so on; `seen` has the letters before. That it is this place isn't used: `Setup.Good.apart` is checked. -/
def rank : List Nat → List Nat → List Nat → Nat
  | k :: ks, seen, x :: w => Nat.succ (Nat.add (Nat.mul (Nat.sub x (below x seen)) k) (rank ks (x :: seen) w))
  | _, _, _ => 0

/-- The same for the word without `m`. -/
def rankBut (m : Nat) : List Nat → List Nat → List Nat → Nat
  | k :: ks, seen, x :: w => bif Nat.beq x m then rankBut m (k :: ks) seen w
      else Nat.succ (Nat.add (Nat.mul (Nat.sub x (below x seen)) k) (rankBut m ks (x :: seen) w))
  | _, _, _ => 0

/-- What a search needs: the letters, the longest words, and a number for each word. -/
structure Setup where
  /-- The letters. -/
  xs : List Nat
  /-- Longer words and demands are left out. -/
  long : Nat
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

/-- The number of the demand `m :: without m w`. -/
def codeBut (m : Nat) (w : List Nat) : Nat := match S.ks with
  | [] => 0
  | k :: ks => Nat.succ (Nat.add (Nat.mul m k) (rankBut m ks [m] w))

/-- Whether a word is short enough. -/
def asks (w : List Nat) : Bool := Nat.ble w.length S.long

/-- Whether the demand `m :: without m w` of a word is short enough: the word is shorter than the limit, or has `m`. -/
def asksBut (m : Nat) (w : List Nat) : Bool := bif Nat.blt w.length S.long then true else w.any (Nat.beq m)

/-- The bit of a word itself, above those of all demands. -/
def own (w : List Nat) : Nat := Nat.shiftLeft 1 (Nat.add S.size (S.code w))

/-- The bits of a word: one for each demand that it serves, and its own. -/
def mask (w : List Nat) : Nat :=
  S.xs.foldr (fun m s => bif S.asksBut m w then Nat.lor (Nat.shiftLeft 1 (S.codeBut m w)) s else s) (S.own w)

/-- The bits of all demands. -/
def full : Nat := Nat.sub (Nat.shiftLeft 1 S.size) 2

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

/-- The value for a number. -/
def get : Tree α → Nat → Option α
  | .leaf, _ => none
  | .node x l r, n =>
    bif Nat.beq n 0 then some x
    else bif Nat.beq (Nat.land n 1) 1 then l.get (Nat.shiftRight n 1) else r.get (Nat.pred (Nat.shiftRight n 1))

end Tree

/-- The bits of all words, to look up. The kernel works each of them out once. -/
def Setup.masks (S : Setup) (d : Nat) : Tree Nat := Tree.build d (S.words.map S.mask)

/-- The bits of a word, looked up. -/
def Setup.look (S : Setup) (t : Tree Nat) (w : List Nat) : Nat := match t.get (S.code w) with
  | some e => e
  | none => S.mask w

/-- The row of a demand: its bit, and the bits of each word that serves it. For the empty word, which is no demand, it is a
step that changes nothing. -/
def Setup.row (S : Setup) (t : Tree Nat) : List Nat → Nat × List Nat
  | [] => (0, [0])
  | m :: u => (Nat.shiftLeft 1 (S.code (m :: u)), (u :: inserts m u).map (S.look t))

/-- All rows, to look up. -/
def Setup.rows (S : Setup) (d : Nat) : Tree (Nat × List Nat) := Tree.build d (S.words.map (S.row (S.masks d)))

/-- The states after a word is added, for each of the words that shares no bit with the state. -/
def push (s : Nat) : List Nat → List Nat → List Nat
  | [], st => st
  | e :: es, st => bif Nat.beq (Nat.land s e) 0 then Nat.lor s e :: push s es st else push s es st

/-- Whether all words of a list are there. -/
def has (S : Setup) (s : Nat) (ws : List (List Nat)) : Bool :=
  ws.all fun w => Nat.beq (Nat.land s (S.own w)) (S.own w)

/-- **The search.** The arguments are the certificate, the states still to be done, the refuted sets still to be used, and
the tables found. The number 0 ends a branch by the next refuted set. The number 1 ends it as a table. Any other number is
that of a demand, which must not be served. (Number 1 would be the first letter and the empty word. The word for that is
the letter alone, and it is given at the start.) The search returns the tables once no other state is left. -/
def run (S : Setup) (full : Nat) (t : Tree (Nat × List Nat)) :
    List Nat → List Nat → List (List (List Nat)) → List Nat → Option (List Nat)
  | [], [], _, acc => some acc
  | [], _ :: _, _, _ | _ :: _, [], _, _ => none
  | c :: cs, s :: st, ks, acc =>
    bif Nat.beq c 0 then
      match ks with
      | k :: ks => bif has S s k then run S full t cs st ks acc else none
      | [] => none
    else bif Nat.beq c 1 then bif Nat.beq (Nat.land s full) full then run S full t cs st ks (s :: acc) else none
    else match t.get c with
      | none => none
      | some r => bif Nat.beq (Nat.land s r.1) 0 then run S full t cs (push s r.2 st) ks acc else none

/-- The state with the given words, if no two share a bit. `f` gives the bits of a word. -/
def begin (f : List Nat → Nat) : List (List Nat) → Nat → Option Nat
  | [], s => some s
  | w :: ws, s => bif Nat.beq (Nat.land s (f w)) 0 then begin f ws (Nat.lor s (f w)) else none

/-- **All tables with the words `ws`.** `d` is a depth for the trees. -/
def tables (S : Setup) (d : Nat) (ws : List (List Nat)) (ks : List (List (List Nat))) (cert : List Nat) :
    Option (List Nat) :=
  match begin (S.look (S.masks d)) ws 0 with
  | none => none
  | some s => run S S.full (S.rows d) cert [s] ks []

/-! ### Certificates as numbers -/

/-- The digits of a number, `b` bits each, in front of `acc`. The number has a first digit 1 that is left out. -/
def unpack (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, n, acc =>
    bif Nat.ble n 1 then acc else unpack b f (Nat.shiftRight n b) (Nat.land n (Nat.pred (Nat.shiftLeft 1 b)) :: acc)

/-- The digits of some numbers, with at most 60 for each. -/
def read (b : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => unpack b 60 n [] ++ read b ns

/-- Words from their letters, one more than the letter each, with 0 after each word. -/
def split : List Nat → List Nat → List (List Nat)
  | [], _ => []
  | x :: xs, w => bif Nat.beq x 0 then w.reverse :: split xs [] else split xs (Nat.pred x :: w)

/-- Words from numbers. -/
def wordsOf (ns : List Nat) : List (List Nat) := split (read 4 ns) []

/-! ### Refutations that use others -/

/-- The words with other names for the letters `0`, `1`, `2` and so on, read backwards if the flag is set. -/
def image (ys : List Nat) (back : Bool) (ws : List (List Nat)) : List (List Nat) :=
  ws.map fun w => let v := w.map fun i => ys.getD i 0
    bif back then v.reverse else v

/-- A refutation: some words, the certificate, and which refuted sets it uses. Each of these is its place in the list of
those known, the letters that its letters become, and whether it is read backwards. -/
structure Item where
  /-- The words that no table has. -/
  start : List (List Nat)
  /-- The certificate. -/
  cert : List Nat
  /-- The refuted sets, in the order of their use. -/
  uses : List (Nat × List Nat × Bool)

/-- Whether the names are fit for the letters `0` to `n - 1`. -/
def fit (xs : List Nat) (n : Nat) (ys : List Nat) : Bool := Nat.beq ys.length n && decide ys.Nodup && ys.all xs.contains

/-- The refuted sets that an item uses, if the names are fit and no word is too long. -/
def known (S : Setup) (base : List (Nat × List (List Nat))) (uses : List (Nat × List Nat × Bool)) :
    Option (List (List (List Nat))) :=
  match uses with
  | [] => some []
  | (i, ys, back) :: us => match base[i]?, known S base us with
    | some (n, ws), some ks => bif fit S.xs n ys && ws.all S.asks then some (image ys back ws :: ks) else none
    | _, _ => none

/-- Whether an item is right, with the refuted sets of `base`. -/
def check (S : Setup) (d : Nat) (base : List (Nat × List (List Nat))) (it : Item) : Bool :=
  it.start.all (fun w => decide w.Nodup && (S.asks w && w.all S.xs.contains)) &&
  match known S base it.uses with
  | none => false
  | some ks => match tables S d it.start ks it.cert with
    | some [] => true
    | _ => false

/-- **Whether all items are right.** Each may use those before it, the last one first, and then those of `base`. A member of
`base` has the number of letters and the words. -/
def checkAll (S : Setup) (d : Nat) : List (Nat × List (List Nat)) → List Item → Bool
  | _, [] => true
  | base, it :: its => check S d base it && checkAll S d ((S.xs.length, it.start) :: base) its

/-- The table that a state stands for. -/
def Holds (S : Setup) (s : Nat) (w : List Nat) : Prop := s.testBit (S.size + S.code w) = true

/-! ## Bits -/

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

namespace Tree

variable {α : Type}

theorem half_get : ∀ (xs : List α) (n : Nat), (half true xs)[n]? = xs[2 * n]? ∧ (half false xs)[n]? = xs[2 * n + 1]?
  | [], _ => ⟨rfl, rfl⟩
  | _ :: _, 0 => by
    rename_i xs
    refine ⟨rfl, ?_⟩
    exact (half_get xs 0).1
  | _ :: xs, n + 1 => ⟨(half_get xs n).2, (half_get xs (n + 1)).1⟩

/-- **What is found for a number is at this place in the list.** -/
theorem get_at {x : α} : ∀ {d n : Nat} {xs : List α}, get (build d xs) n = some x → xs[n]? = some x
  | 0, _, _, h => nomatch h
  | _ + 1, _, [], h => nomatch h
  | d + 1, n, y :: xs, h => by
    have e₂ : Nat.shiftRight n 1 = n / 2 := Nat.shiftRight_succ n 0
    have e₃ : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n
    unfold build get at h
    rw [e₂, e₃] at h
    cases e : Nat.beq n 0 with
    | true =>
      rw [e] at h
      cases Nat.eq_of_beq_eq_true e
      exact h
    | false =>
      have hn : n ≠ 0 := fun h => by rw [h] at e; cases e
      rw [e] at h
      cases e' : Nat.beq (n % 2) 1 with
      | true =>
        rw [e'] at h
        have := Nat.eq_of_beq_eq_true e'
        obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        rw [show (2 * k + 1) / 2 = k by omega] at h
        exact (half_get xs k).1 ▸ get_at h
      | false =>
        rw [e'] at h
        have : n % 2 ≠ 1 := fun h => by rw [h] at e'; cases e'
        obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 + 1 := ⟨n / 2 - 1, by omega⟩
        rw [show Nat.pred ((2 * k + 1 + 1) / 2) = k by show (2 * k + 1 + 1) / 2 - 1 = k; omega] at h
        exact (half_get xs k).2 ▸ get_at h

theorem of_get {x : α} {d n : Nat} {xs : List α} (h : get (build d xs) n = some x) : x ∈ xs :=
  List.mem_of_getElem? (get_at h)

end Tree

/-! ## Setups -/

/-- The library's lemma for this uses the axiom of choice. -/
theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun x hx y hy e => ?_⟩
    exact Nat.lt_irrefl _ (List.mem_singleton.mp hy ▸ e ▸ List.mem_range.mp hx)

/-- What is checked about a setup: all words up to the length are there, and their numbers are `0`, `1`, `2`, and so on. -/
structure Setup.Good (S : Setup) : Prop where
  /-- Each word is there. -/
  all : ∀ w : List Nat, w.Nodup → (∀ x ∈ w, x ∈ S.xs) → w.length ≤ S.long → w ∈ S.words
  /-- And no other. -/
  only : ∀ w ∈ S.words, w.Nodup ∧ (∀ x ∈ w, x ∈ S.xs) ∧ w.length ≤ S.long
  /-- They are numbered in this order. -/
  apart : S.words.map S.code = List.range S.size

/-- The setup for words of at most `long` of the letters `0` to `n - 1`. -/
def setup (n long : Nat) (ks : List Nat) (size : Nat) : Setup := ⟨List.range n, long, ks, seqs (List.range n) long, size⟩

theorem length_of_mem_seqs {α : Type} [DecidableEq α] {xs : List α} : ∀ {n : Nat} {l : List α}, l ∈ seqs xs n → l.length ≤ n
  | 0, _, h => by cases List.mem_singleton.mp h; exact Nat.le_refl _
  | n + 1, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.zero_le _
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (length_of_mem_seqs (List.mem_filter.mp hl).1)

theorem setup_good {n long : Nat} {ks : List Nat} {size : Nat}
    (e : (setup n long ks size).words.map (setup n long ks size).code = List.range size) : (setup n long ks size).Good where
  all _ hn hin hl := mem_seqs_of hn hin hl
  only _ hw := ⟨nodup_of_mem_seqs hw, of_mem_seqs hw, length_of_mem_seqs hw⟩
  apart := e

theorem mem_inserts {m : Nat} : ∀ {w : List Nat}, w.Nodup → w ∈ without m w :: inserts m (without m w)
  | [], _ => List.mem_cons_self
  | x :: w, h => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp h
    by_cases e : x = m
    · subst e
      rw [without_same, without_self hx]
      refine List.mem_cons_of_mem _ ?_
      cases w with
      | nil => exact List.mem_cons_self
      | cons y w => exact List.mem_cons_self
    · rw [without_other e]
      rcases List.mem_cons.mp (mem_inserts (m := m) hn) with h | h
      · rw [← h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h))

section Good

variable {S : Setup} (G : S.Good)

include G

theorem code_lt {w : List Nat} (hw : w ∈ S.words) : S.code w < S.size :=
  List.mem_range.mp (G.apart ▸ List.mem_map_of_mem hw)

theorem code_inj {v w : List Nat} (hv : v ∈ S.words) (hw : w ∈ S.words) (e : S.code v = S.code w) : v = w :=
  nodup_map_inj (G.apart ▸ nodup_range S.size) v hv w hw e

omit G in
theorem asks_but {m : Nat} {w : List Nat} : S.asksBut m w = true ↔ w.length < S.long ∨ m ∈ w := by
  unfold Setup.asksBut
  have e : w.any (Nat.beq m) = true ↔ m ∈ w := List.any_eq_true.trans
    ⟨fun ⟨x, hx, h⟩ => Nat.eq_of_beq_eq_true h ▸ hx, fun h => ⟨m, h, Nat.beq_refl m⟩⟩
  cases h : Nat.blt w.length S.long with
  | true => exact ⟨fun _ => .inl (Nat.blt_eq.mp h), fun _ => rfl⟩
  | false =>
    rw [Bool.cond_false, e]
    exact ⟨.inr, fun h' => h'.resolve_left fun h' => by rw [Nat.blt_eq.mpr h'] at h; cases h⟩

theorem demand_word {m : Nat} {w : List Nat} (hm : m ∈ S.xs) (hw : w ∈ S.words)
    (ha : S.asksBut m w = true) : m :: without m w ∈ S.words := by
  obtain ⟨hn, hin, hl⟩ := G.only w hw
  refine G.all _ (List.nodup_cons.mpr ⟨fun h => (mem_without.mp h).2 rfl, hn.sublist List.filter_sublist⟩) (fun x hx => ?_) ?_
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hm
    · exact hin x (mem_without.mp hx).1
  · rcases asks_but.mp ha with h | h
    · exact Nat.le_trans (Nat.succ_le_succ (List.length_filter_le ..)) h
    · exact Nat.le_trans (Nat.le_of_eq (without_length hn h)) hl

omit G in
theorem rank_but {m : Nat} : ∀ {ks seen w : List Nat}, rankBut m ks seen w = rank ks seen (without m w)
  | [], _, _ => by unfold rankBut rank; rfl
  | _ :: _, _, [] => rfl
  | k :: ks, seen, x :: w => by
    unfold rankBut
    cases e : Nat.beq x m with
    | true => rw [Nat.eq_of_beq_eq_true e, without_same]; exact rank_but
    | false =>
      rw [without_other fun h => by rw [h, Nat.beq_refl] at e; cases e]
      unfold rank
      rw [Bool.cond_false, rank_but]

omit G in
theorem code_but {m : Nat} {w : List Nat} : S.codeBut m w = S.code (m :: without m w) := by
  unfold Setup.codeBut Setup.code
  cases S.ks with
  | nil => rfl
  | cons k ks => dsimp only; rw [rank_but]; rfl

omit G in
theorem mask_bit {w : List Nat} {b : Nat} : (S.mask w).testBit b = true ↔
    b = S.size + S.code w ∨ ∃ m ∈ S.xs, S.asksBut m w = true ∧ b = S.code (m :: without m w) := by
  unfold Setup.mask
  generalize S.xs = xs
  induction xs with
  | nil =>
    rw [List.foldr_nil, Setup.own, one_bit]
    exact ⟨.inl, fun h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩
  | cons m xs ih =>
    rw [List.foldr_cons]
    cases ha : S.asksBut m w with
    | true =>
      rw [Bool.cond_true, lor_bit, one_bit, ih, code_but]
      constructor
      · rintro (h | h | ⟨m', h', h⟩)
        · exact .inr ⟨m, List.mem_cons_self, ha, h⟩
        · exact .inl h
        · exact .inr ⟨m', List.mem_cons_of_mem _ h', h⟩
      · rintro (h | ⟨m', h', h⟩)
        · exact .inr (.inl h)
        · rcases List.mem_cons.mp h' with rfl | h'
          · exact .inl h.2
          · exact .inr (.inr ⟨m', h', h⟩)
    | false =>
      rw [Bool.cond_false, ih]
      refine or_congr Iff.rfl ⟨fun ⟨m', h', h⟩ => ⟨m', List.mem_cons_of_mem _ h', h⟩, fun ⟨m', h', h⟩ => ?_⟩
      rcases List.mem_cons.mp h' with rfl | h'
      · rw [ha] at h; cases h.1
      · exact ⟨m', h', h⟩

/-- Looking up gives the bits of the word. -/
theorem look_eq {d : Nat} {w : List Nat} (hw : w ∈ S.words) : S.look (S.masks d) w = S.mask w := by
  unfold Setup.look
  cases e : (S.masks d).get (S.code w) with
  | none => rfl
  | some x =>
    have h := Tree.get_at e
    rw [List.getElem?_map] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have mv := List.mem_of_getElem? hv
    have : (S.words.map S.code)[S.code w]? = some (S.code v) := by rw [List.getElem?_map, hv]; rfl
    rw [G.apart, List.getElem?_range (code_lt G hw)] at this
    exact congrArg S.mask (code_inj G mv hw (Option.some.inj this).symm)

/-- The own bit of a word is a bit of no other. -/
theorem own_bit {v w : List Nat} (hv : v ∈ S.words) (hw : w ∈ S.words)
    (h : (S.mask w).testBit (S.size + S.code v) = true) : v = w := by
  rcases mask_bit.mp h with e | ⟨m, hm, ha, e⟩
  · exact code_inj G hv hw (Nat.add_left_cancel e)
  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G (demand_word G hm hw ha))).elim

theorem code_ne {m : Nat} {u : List Nat} (hd : m :: u ∈ S.words) : S.code (m :: u) ≠ 0 := fun e =>
  nomatch code_inj G hd (G.all [] .nil (fun _ h => nomatch h) (Nat.zero_le _)) (e.trans (show 0 = S.code [] by
    unfold Setup.code; cases S.ks <;> rfl))

/-- The bits of all demands. -/
theorem full_bit {d : List Nat} (hd : d ∈ S.words) (h0 : S.code d ≠ 0) : S.full.testBit (S.code d) = true := by
  have hlt := code_lt G hd
  unfold Setup.full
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

theorem served {s : Nat} (e : Nat.beq (Nat.land s S.full) S.full = true) {m : Nat} {u : List Nat}
    (hd : m :: u ∈ S.words) : s.testBit (S.code (m :: u)) = true := by
  have b := full_bit G hd (code_ne G hd)
  rw [← Nat.eq_of_beq_eq_true e] at b
  exact (land_bit.mp b).1

/-! ## Nothing is skipped -/

/-- The table `F` is still possible in the state `s`: each of its words is there or shares no bit with it, and each word
that is there is one of `F` with all its bits. -/
structure Fits (S : Setup) (F : List Nat → Prop) (s : Nat) : Prop where
  /-- The words of the table. -/
  word : ∀ w ∈ S.words, F w → Holds S s w ∨ ∀ b, s.testBit b = true → (S.mask w).testBit b = true → False
  /-- The words that are there. -/
  there : ∀ w ∈ S.words, Holds S s w →
    F w ∧ ∀ m ∈ S.xs, S.asksBut m w = true → s.testBit (S.code (m :: without m w)) = true

variable {F : List Nat → Prop} (T : Fam S.xs F)

omit G in
theorem Fits.zero : Fits S F 0 where
  word _ _ _ := .inr fun b h _ => by rw [Nat.zero_testBit] at h; cases h
  there w _ h := by unfold Holds at h; rw [Nat.zero_testBit] at h; cases h

include T

/-- A word of the table that shares no bit with the state can be added. -/
theorem Fits.add {s : Nat} (h : Fits S F s) {w : List Nat} (mw : w ∈ S.words) (hw : F w)
    (free : ∀ b, s.testBit b = true → (S.mask w).testBit b = true → False) : Fits S F (Nat.lor s (S.mask w)) where
  word v mv hv := by
    by_cases e : v = w
    · exact .inl (lor_bit.mpr (.inr (mask_bit.mpr (.inl (by rw [e])))))
    · rcases h.word v mv hv with h | h
      · exact .inl (lor_bit.mpr (.inl h))
      · refine .inr fun b hb hb' => ?_
        rcases lor_bit.mp hb with hb | hb
        · exact h b hb hb'
        · rcases mask_bit.mp hb with rfl | ⟨m, hm, ha, rfl⟩
          · exact e (own_bit G mw mv hb').symm
          · rcases mask_bit.mp hb' with e' | ⟨m', hm', ha', e'⟩
            · exact e (own_bit G mv mw (e' ▸ hb))
            · obtain ⟨rfl, e'⟩ := List.cons.inj
                (code_inj G (demand_word G hm mw ha) (demand_word G hm' mv ha') e')
              exact e (T.one m hm v w hv hw e'.symm)
  there v mv hv := by
    rcases lor_bit.mp hv with hv | hv
    · exact ⟨(h.there v mv hv).1, fun m hm ha => lor_bit.mpr (.inl ((h.there v mv hv).2 m hm ha))⟩
    · obtain rfl := own_bit G mv mw hv
      exact ⟨hw, fun m hm ha => lor_bit.mpr (.inr (mask_bit.mpr (.inr ⟨m, hm, ha, rfl⟩)))⟩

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

omit G T in
theorem inserts_length {m : Nat} : ∀ {u w : List Nat}, w ∈ inserts m u → w.length = u.length + 1
  | [], _, h => by cases List.mem_singleton.mp h; rfl
  | x :: u, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact congrArg Nat.succ (inserts_length hv)

/-- **No table is lost at a demand**: if `F` is possible in `s`, then in one of the states after it. -/
theorem fits_push {s : Nat} (h : Fits S F s) {k : Nat} {d : List Nat} (hd : d ∈ S.words)
    (free : Nat.beq (Nat.land s (S.row (S.masks k) d).1) 0 = true) (st : List Nat) :
    ∃ s' ∈ push s (S.row (S.masks k) d).2 st, Fits S F s' := by
  match d, hd, free with
  | [], _, _ =>
    refine ⟨Nat.lor s 0, mem_push (land_zero.mpr fun b _ h => ?_) List.mem_cons_self, ?_⟩
    · rw [Nat.zero_testBit] at h; cases h
    · rw [show Nat.lor s 0 = s from Nat.or_zero s]; exact h
  | m :: u, hd, free =>
    obtain ⟨hn, hin, hl⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
    have hm : m ∈ S.xs := hin m List.mem_cons_self
    obtain ⟨w, hw, rfl⟩ := T.some m hm u hu fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
    have hi := mem_inserts (m := m) (T.word w hw).1
    have hlw : w.length ≤ (m :: without m w).length := by
      rcases List.mem_cons.mp hi with e | hi
      · exact Nat.le_trans (Nat.le_of_eq (congrArg List.length e)) (Nat.le_succ _)
      · exact Nat.le_of_eq (inserts_length hi)
    have mw : w ∈ S.words := G.all w (T.word w hw).1 (T.word w hw).2 (Nat.le_trans hlw hl)
    have ask : S.asksBut m w = true := asks_but.mpr <| by
      by_cases h : m ∈ w
      · exact .inr h
      · rw [without_self h] at hl; exact .inl hl
    have no : ∀ b, s.testBit b = true → (S.mask w).testBit b = true → False := by
      rcases h.word w mw hw with h' | h'
      · exact (land_zero.mp free _ ((h.there w mw h').2 m hm ask) (one_bit.mpr rfl)).elim
      · exact h'
    refine ⟨_, mem_push (land_zero.mpr no) (List.mem_map.mpr ⟨w, hi, look_eq G mw⟩), h.add G T mw hw no⟩

omit G T in
theorem has_word {s : Nat} {ws : List (List Nat)} (h : has S s ws = true) : ∀ w ∈ ws, Holds S s w := fun w hw => by
  have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp h w hw)
  have b : (Nat.land s (S.own w)).testBit (S.size + S.code w) = true := by rw [this]; exact one_bit.mpr rfl
  exact (land_bit.mp b).1

/-- A state that serves all demands stands for the table. -/
theorem holds_iff {s : Nat} (h : Fits S F s) (e : Nat.beq (Nat.land s S.full) S.full = true) :
    ∀ w ∈ S.words, F w ↔ Holds S s w := by
  refine fun w hw => ⟨fun hf => ?_, fun h' => (h.there w hw h').1⟩
  rcases h.word w hw hf with h' | h'
  · exact h'
  · match w, hw, hf with
    | [], _, hf => exact (T.none hf).elim
    | m :: v, hw, hf =>
      obtain ⟨hn, hin, hl⟩ := G.only _ hw
      have hm := hin m List.mem_cons_self
      have e₁ : without m (m :: v) = v := by rw [without_same, without_self (List.nodup_cons.mp hn).1]
      exact (h' _ (served G e hw) (mask_bit.mpr (.inr ⟨m, hm, asks_but.mpr (.inr List.mem_cons_self), by rw [e₁]⟩))).elim

omit G T in
/-- The three ways in which the search goes on. -/
theorem run_step {S : Setup} {full : Nat} {t : Tree (Nat × List Nat)} {c s : Nat} {cs st : List Nat}
    {ks : List (List (List Nat))} {acc sols : List Nat} (h : run S full t (c :: cs) (s :: st) ks acc = some sols) :
    (∃ k ks', ks = k :: ks' ∧ has S s k = true ∧ run S full t cs st ks' acc = some sols) ∨
    (Nat.beq (Nat.land s full) full = true ∧ run S full t cs st ks (s :: acc) = some sols) ∨
    ∃ r, t.get c = some r ∧ Nat.beq (Nat.land s r.1) 0 = true ∧ run S full t cs (push s r.2 st) ks acc = some sols := by
  unfold run at h
  cases e₀ : Nat.beq c 0 with
  | true =>
    rw [e₀, Bool.cond_true] at h
    match ks, h with
    | k :: ks, h =>
      dsimp only at h
      cases e : has S s k with
      | false => rw [e] at h; cases h
      | true => rw [e] at h; exact .inl ⟨k, ks, rfl, e, h⟩
  | false =>
    rw [e₀, Bool.cond_false] at h
    cases e₁ : Nat.beq c 1 with
    | true =>
      rw [e₁, Bool.cond_true] at h
      cases e : Nat.beq (Nat.land s full) full with
      | false => rw [e] at h; cases h
      | true => rw [e] at h; exact .inr (.inl ⟨rfl, h⟩)
    | false =>
      rw [e₁, Bool.cond_false] at h
      match t.get c, h with
      | some r, h =>
        dsimp only at h
        cases e : Nat.beq (Nat.land s r.1) 0 with
        | false => rw [e] at h; cases h
        | true => rw [e] at h; exact .inr (.inr ⟨r, rfl, e, h⟩)

omit G T in
theorem mem_acc {t : Tree (Nat × List Nat)} {x full : Nat} : ∀ {cs st : List Nat} {ks : List (List (List Nat))}
    {acc sols : List Nat}, run S full t cs st ks acc = some sols → x ∈ acc → x ∈ sols
  | [], [], _, _, _, h, hx => Option.some.inj h ▸ hx
  | [], _ :: _, _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, _, h, _ => nomatch h
  | c :: cs, s :: st, ks, acc, sols, h, hx => by
    rcases run_step h with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
    · exact mem_acc h hx
    · exact mem_acc h (List.mem_cons_of_mem _ hx)
    · exact mem_acc h hx

/-- **The search skips nothing**, whatever the certificate is: if it ends, the sets `ks` are refuted, and the table is
possible in one of the states, it is one of those that are returned. -/
theorem run_sound {d : Nat} : ∀ {cs st : List Nat} {ks : List (List (List Nat))} {acc sols : List Nat},
    run S S.full (S.rows d) cs st ks acc = some sols →
    (∀ k ∈ ks, Refuted S.xs k ∧ ∀ w ∈ k, w ∈ S.words) → (∃ s ∈ st, Fits S F s) →
    ∃ s ∈ sols, ∀ w ∈ S.words, F w ↔ Holds S s w
  | [], [], _, _, _, _, _, ⟨_, h, _⟩ => nomatch h
  | [], _ :: _, _, _, _, h, _, _ => nomatch h
  | _ :: _, [], _, _, _, h, _, _ => nomatch h
  | c :: cs, s :: st, ks, acc, sols, h, hk, ⟨s', hs', hf⟩ => by
    rcases run_step h with ⟨k, ks', rfl, e, h⟩ | ⟨e, h⟩ | ⟨r, eg, e, h⟩
    · rcases List.mem_cons.mp hs' with rfl | hs'
      · obtain ⟨h₁, h₂⟩ := hk k List.mem_cons_self
        exact (h₁ F T fun w hw => (hf.there w (h₂ w hw) (has_word e w hw)).1).elim
      · exact run_sound h (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) ⟨s', hs', hf⟩
    · rcases List.mem_cons.mp hs' with rfl | hs'
      · exact ⟨s', mem_acc h List.mem_cons_self, holds_iff G T hf e⟩
      · exact run_sound h hk ⟨s', hs', hf⟩
    · obtain ⟨d', hd, rfl⟩ := List.mem_map.mp (Tree.of_get eg)
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact run_sound h hk (fits_push G T hf hd e st)
      · exact run_sound h hk ⟨s', mem_push_of hs', hf⟩

theorem fits_begin {d : Nat} : ∀ {ws : List (List Nat)} {s s' : Nat}, (∀ w ∈ ws, w ∈ S.words ∧ F w) → Fits S F s →
    begin (S.look (S.masks d)) ws s = some s' → Fits S F s'
  | [], _, _, _, h, e => Option.some.inj e ▸ h
  | w :: ws, s, s', hw, h, e => by
    obtain ⟨h₁, h₂⟩ := hw w List.mem_cons_self
    unfold begin at e
    rw [look_eq G h₁] at e
    cases e' : Nat.beq (Nat.land s (S.mask w)) 0 with
    | false => rw [e'] at e; cases e
    | true =>
      rw [e'] at e
      exact fits_begin (fun v hv => hw v (List.mem_cons_of_mem _ hv)) (h.add G T h₁ h₂ (land_zero.mp e')) e

/-- **Each table with the words `ws` is one of those that the search returns.** -/
theorem tables_complete {d : Nat} {ws : List (List Nat)} {ks : List (List (List Nat))} {cert sols : List Nat}
    (h : tables S d ws ks cert = some sols) (hk : ∀ k ∈ ks, Refuted S.xs k ∧ ∀ w ∈ k, w ∈ S.words)
    (hw : ∀ w ∈ ws, w ∈ S.words ∧ F w) : ∃ s ∈ sols, ∀ w ∈ S.words, F w ↔ Holds S s w := by
  unfold tables at h
  cases e : begin (S.look (S.masks d)) ws 0 with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    exact run_sound G T h hk ⟨s, List.mem_cons_self, fits_begin G T hw Fits.zero e⟩

end Good

/-! ## Refutations that use others -/

/-- What is known of a member of `base`: the number of letters, and words that no table has. -/
def Known (b : Nat × List (List Nat)) : Prop :=
  Refuted (List.range b.1) b.2 ∧ ∀ w ∈ b.2, w.Nodup ∧ ∀ x ∈ w, x ∈ List.range b.1

theorem getD_inj : ∀ {ys : List Nat}, ys.Nodup → ∀ {i j : Nat}, i < ys.length → j < ys.length →
    ys.getD i 0 = ys.getD j 0 → i = j := by
  intro ys hn i j hi hj e
  rw [← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hj)] at e
  exact hn.getElem_inj.mp e

theorem image_refuted {S : Setup} (G : S.Good) {n : Nat} {ws : List (List Nat)} (h : Known (n, ws)) {ys : List Nat}
    (hf : fit S.xs n ys = true) (hl : ws.all S.asks = true) (back : Bool) :
    Refuted S.xs (image ys back ws) ∧ ∀ w ∈ image ys back ws, w ∈ S.words := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨hf, hin⟩ := Bool.and_eq_true_iff.mp hf
  obtain ⟨hn, hd⟩ := Bool.and_eq_true_iff.mp hf
  have hn := Nat.eq_of_beq_eq_true hn
  have hd := of_decide_eq_true hd
  have lt : ∀ {x}, x ∈ List.range n → x < ys.length := fun h => hn ▸ List.mem_range.mp h
  have sub : ∀ x ∈ List.range n, ys.getD x 0 ∈ S.xs := fun x hx => by
    rw [← List.getElem_eq_getD (h := lt hx)]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hin _ (List.getElem_mem _))
  have inj : ∀ x ∈ List.range n, ∀ y ∈ List.range n, ys.getD x 0 = ys.getD y 0 → x = y := fun x hx y hy =>
    getD_inj hd (lt hx) (lt hy)
  have r := h₁.onto (xs := S.xs) (σ := fun i => ys.getD i 0) (fun w hw => (h₂ w hw).2) inj sub
  have word : ∀ w ∈ ws, (w.map fun i => ys.getD i 0).Nodup ∧ (∀ x ∈ w.map fun i => ys.getD i 0, x ∈ S.xs) ∧
      (w.map fun i => ys.getD i 0).length ≤ S.long := fun w hw => by
    refine ⟨nodup_map (h₂ w hw).1 fun x hx y hy => inj x ((h₂ w hw).2 x hx) y ((h₂ w hw).2 y hy), fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact sub y ((h₂ w hw).2 y hy)
    · rw [List.length_map]
      exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hl w hw)
  cases back with
  | false =>
    refine ⟨r, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, b, c⟩ := word w hw
    exact G.all _ a b c
  | true =>
    have e : image ys true ws = (ws.map (List.map fun i => ys.getD i 0)).map List.reverse := by
      rw [List.map_map]; rfl
    refine ⟨e ▸ r.back, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, b, c⟩ := word w hw
    refine G.all _ (nodup_back.mpr a) (fun x hx => b x (List.mem_reverse.mp hx)) ?_
    exact Nat.le_trans (Nat.le_of_eq List.length_reverse) c

theorem known_refuted {S : Setup} (G : S.Good) {base : List (Nat × List (List Nat))} (hb : ∀ b ∈ base, Known b) :
    ∀ {uses : List (Nat × List Nat × Bool)} {ks : List (List (List Nat))}, known S base uses = some ks →
    ∀ k ∈ ks, Refuted S.xs k ∧ ∀ w ∈ k, w ∈ S.words
  | [], _, h => by cases h; exact fun _ h => nomatch h
  | (i, ys, back) :: us, ks, h => by
    unfold known at h
    cases e₁ : base[i]? with
    | none => rw [e₁] at h; cases h
    | some b =>
      cases e₂ : known S base us with
      | none => rw [e₁, e₂] at h; cases h
      | some ks' =>
        obtain ⟨n, ws⟩ := b
        rw [e₁, e₂] at h
        dsimp only at h
        cases e : fit S.xs n ys && ws.all S.asks with
        | false => rw [e] at h; cases h
        | true =>
          rw [e] at h
          cases h
          obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp e
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact image_refuted G (hb _ (List.mem_of_getElem? e₁)) h₁ h₂ back
          · exact known_refuted G hb e₂ k hk

theorem mem_of_all {S : Setup} (G : S.Good) {ws : List (List Nat)}
    (h : ws.all (fun w => decide w.Nodup && (S.asks w && w.all S.xs.contains)) = true) :
    ∀ w ∈ ws, w ∈ S.words := fun w hw => by
  obtain ⟨a, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h w hw)
  obtain ⟨b, c⟩ := Bool.and_eq_true_iff.mp h
  exact G.all w (of_decide_eq_true a) (fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp c x hx))
    (Nat.le_of_ble_eq_true b)

theorem check_refuted {S : Setup} (G : S.Good) {d : Nat} {base : List (Nat × List (List Nat))} (hb : ∀ b ∈ base, Known b)
    {it : Item} (h : check S d base it = true) :
    Refuted S.xs it.start ∧ ∀ w ∈ it.start, w.Nodup ∧ ∀ x ∈ w, x ∈ S.xs := by
  unfold check at h
  obtain ⟨h₀, h⟩ := Bool.and_eq_true_iff.mp h
  have hw := mem_of_all G h₀
  refine ⟨fun F hF hs => ?_, fun w h => ⟨(G.only w (hw w h)).1, (G.only w (hw w h)).2.1⟩⟩
  cases e₁ : known S base it.uses with
  | none => rw [e₁] at h; cases h
  | some ks =>
    rw [e₁] at h
    dsimp only at h
    cases e₂ : tables S d it.start ks it.cert with
    | none => rw [e₂] at h; cases h
    | some sols =>
      rw [e₂] at h
      match sols, e₂, h with
      | [], e₂, _ =>
        obtain ⟨_, h, _⟩ := tables_complete G hF e₂ (known_refuted G hb e₁) fun w h => ⟨hw w h, hs w h⟩
        cases h

/-- **All items are refutations.** -/
theorem all_refuted {S : Setup} (G : S.Good) (hx : S.xs = List.range S.xs.length) {d : Nat} :
    ∀ {its : List Item} {base : List (Nat × List (List Nat))}, (∀ b ∈ base, Known b) → checkAll S d base its = true →
    ∀ it ∈ its, Known (S.xs.length, it.start)
  | [], _, _, _, _, h => nomatch h
  | it :: its, base, hb, h, i, hi => by
    unfold checkAll at h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    have k : Known (S.xs.length, it.start) := by
      have := check_refuted G hb h₁
      rw [hx] at this
      exact this
    rcases List.mem_cons.mp hi with rfl | hi
    · exact k
    · refine all_refuted G hx (fun b h => ?_) h₂ i hi
      rcases List.mem_cons.mp h with rfl | h
      · exact k
      · exact hb b h

/-! ## Words that make a table -/

/-- The bits of a state after some words are added: no two of them share one. -/
theorem begin_bits {S : Setup} : ∀ {ws : List (List Nat)} {s s' : Nat}, begin S.mask ws s = some s' →
    (∀ b, s'.testBit b = true ↔ s.testBit b = true ∨ ∃ w ∈ ws, (S.mask w).testBit b = true) ∧
    (∀ w ∈ ws, ∀ b, s.testBit b = true → (S.mask w).testBit b = true → False) ∧
    ws.Pairwise fun v w => ∀ b, (S.mask v).testBit b = true → (S.mask w).testBit b = true → False
  | [], _, _, h => by
    cases h
    exact ⟨fun b => ⟨.inl, fun h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩, (fun _ h => nomatch h), .nil⟩
  | w :: ws, s, s', h => by
    unfold begin at h
    cases e : Nat.beq (Nat.land s (S.mask w)) 0 with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      obtain ⟨h₁, h₂, h₃⟩ := begin_bits h
      refine ⟨fun b => ?_, fun v hv b hs hb => ?_, List.pairwise_cons.mpr ⟨fun v hv b hb hb' =>
        h₂ v hv b (lor_bit.mpr (.inr hb)) hb', h₃⟩⟩
      · rw [h₁ b, lor_bit]
        constructor
        · rintro ((h | h) | ⟨v, hv, h⟩)
          · exact .inl h
          · exact .inr ⟨w, List.mem_cons_self, h⟩
          · exact .inr ⟨v, List.mem_cons_of_mem _ hv, h⟩
        · rintro (hs | ⟨v, hv, hv'⟩)
          · exact .inl (.inl hs)
          · rcases List.mem_cons.mp hv with rfl | hv
            · exact .inl (.inr hv')
            · exact .inr ⟨v, hv, hv'⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact land_zero.mp e b hs hb
        · exact h₂ v hv b (lor_bit.mpr (.inl hs)) hb

theorem apart_of {α : Type} {f : α → Nat} : ∀ {ws : List α},
    (ws.Pairwise fun v w => ∀ b, (f v).testBit b = true → (f w).testBit b = true → False) →
    ∀ v ∈ ws, ∀ w ∈ ws, ∀ b, (f v).testBit b = true → (f w).testBit b = true → v = w
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | a :: ws, h, v, hv, w, hw, b, hb, hb' => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hv with rfl | hv' <;> rcases List.mem_cons.mp hw with rfl | hw'
    · rfl
    · exact (h₁ w hw' b hb hb').elim
    · exact (h₁ v hv' b hb' hb).elim
    · exact apart_of h₂ v hv' w hw' b hb hb'

/-- **Words that share no demand and serve all are a table with bijective deletions.** -/
theorem table_real {S : Setup} (G : S.Good) (hl : S.xs.length ≤ S.long) {ws : List (List Nat)} (hw : ∀ w ∈ ws, w ∈ S.words)
    {s : Nat} (e : begin S.mask ws 0 = some s) (h : Nat.beq (Nat.land s S.full) S.full = true) : Bijective ws S.xs := by
  obtain ⟨h₁, _, h₃⟩ := begin_bits e
  have asks : ∀ {m u}, m ∈ S.xs → u.Nodup → (∀ x ∈ u, x ∈ S.xs ∧ x ≠ m) → m :: u ∈ S.words := by
    intro m u hm hu hs
    have hn : (m :: u).Nodup := List.nodup_cons.mpr ⟨fun h => (hs m h).2 rfl, hu⟩
    have hin : ∀ x ∈ m :: u, x ∈ S.xs := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm
      · exact (hs x hx).1
    exact G.all _ hn hin (Nat.le_trans (length_le_of_nodup hn hin) hl)
  have apart := apart_of h₃
  refine ⟨?_, fun w h => (G.only w (hw w h)).1, fun w h => (G.only w (hw w h)).2.1, fun m hm u hu hs => ?_,
    fun m hm w h v h' e => ?_⟩
  · refine h₃.imp fun {v w} h e => ?_
    subst e
    exact h _ (mask_bit.mpr (.inl rfl)) (mask_bit.mpr (.inl rfl))
  · have hd := asks hm hu hs
    rcases (h₁ _).mp (served G h hd) with h | ⟨w, h', hb⟩
    · rw [Nat.zero_testBit] at h; cases h
    · refine ⟨w, h', ?_⟩
      rcases mask_bit.mp hb with e | ⟨m', hm', ha, e⟩
      · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
      · obtain ⟨rfl, e⟩ := List.cons.inj (code_inj G hd (demand_word G hm' (hw w h') ha) e)
        exact e.symm
  · have ha : ∀ w ∈ ws, S.asksBut m w = true := fun w h => asks_but.mpr <| by
      have hv := G.only w (hw w h)
      by_cases h' : m ∈ w
      · exact .inr h'
      · refine .inl (Nat.lt_of_lt_of_le ?_ hl)
        exact length_le_of_nodup (List.nodup_cons.mpr ⟨h', hv.1⟩) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hm
          · exact hv.2.1 x hx
    exact apart w h v h' _ (mask_bit.mpr (.inr ⟨m, hm, ha w h, rfl⟩)) (mask_bit.mpr (.inr ⟨m, hm, ha v h', by rw [e]⟩))

/-- A state that is made of the words `ws`, which include `ws₀`. -/
def Made (S : Setup) (ws₀ : List (List Nat)) (s : Nat) : Prop :=
  ∃ ws, (∀ w ∈ ws, w ∈ S.words) ∧ (∀ w ∈ ws₀, w ∈ ws) ∧ begin S.mask ws 0 = some s

theorem begin_look {S : Setup} (G : S.Good) {d : Nat} : ∀ {ws : List (List Nat)} {s : Nat}, (∀ w ∈ ws, w ∈ S.words) →
    begin (S.look (S.masks d)) ws s = begin S.mask ws s
  | [], _, _ => rfl
  | w :: ws, s, h => by
    unfold begin
    rw [look_eq G (h w List.mem_cons_self), begin_look G fun v hv => h v (List.mem_cons_of_mem _ hv)]

theorem begin_more {f : List Nat → Nat} {w : List Nat} : ∀ {ws : List (List Nat)} {s s' : Nat}, begin f ws s = some s' →
    Nat.beq (Nat.land s' (f w)) 0 = true → begin f (ws ++ [w]) s = some (Nat.lor s' (f w))
  | [], _, _, h, e => by
    cases h
    show (bif _ then _ else _) = _
    rw [e]; rfl
  | v :: ws, s, s', h, e => by
    unfold begin at h
    show (bif _ then _ else _) = _
    cases e' : Nat.beq (Nat.land s (f v)) 0 with
    | false => rw [e'] at h; cases h
    | true => rw [e'] at h; exact begin_more h e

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

/-- The words that serve a demand are words of the setup. -/
theorem mem_row {S : Setup} (G : S.Good) {m : Nat} {u w : List Nat} (hd : m :: u ∈ S.words) (h : w ∈ u :: inserts m u) :
    w ∈ S.words := by
  obtain ⟨hn, hin, hl⟩ := G.only _ hd
  rcases List.mem_cons.mp h with rfl | h
  · exact G.all _ (List.nodup_cons.mp hn).2 (fun x hx => hin x (List.mem_cons_of_mem _ hx))
      (Nat.le_trans (Nat.le_succ _) hl)
  · have hp : ∀ {u w : List Nat}, w ∈ inserts m u → w.Perm (m :: u) := by
      intro u
      induction u with
      | nil => exact fun h => List.mem_singleton.mp h ▸ List.Perm.refl _
      | cons x u ih =>
        intro w h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.Perm.refl _
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
          exact ((ih hv).cons x).trans (List.Perm.swap m x u)
    have hp := hp h
    exact G.all _ (hp.nodup_iff.mpr hn) (fun x hx => hin x (hp.mem_iff.mp hx)) (hp.length_eq ▸ hl)

theorem run_made {S : Setup} (G : S.Good) {d : Nat} {ws₀ : List (List Nat)} : ∀ {cs st : List Nat}
    {ks : List (List (List Nat))} {acc sols : List Nat}, run S S.full (S.rows d) cs st ks acc = some sols →
    (∀ s ∈ st, Made S ws₀ s) → (∀ s ∈ acc, Made S ws₀ s ∧ Nat.beq (Nat.land s S.full) S.full = true) →
    ∀ s ∈ sols, Made S ws₀ s ∧ Nat.beq (Nat.land s S.full) S.full = true
  | [], [], _, _, _, h, _, ha => Option.some.inj h ▸ ha
  | [], _ :: _, _, _, _, h, _, _ => nomatch h
  | _ :: _, [], _, _, _, h, _, _ => nomatch h
  | c :: cs, s :: st, ks, acc, sols, h, hs, ha => by
    have hs' : ∀ x ∈ st, Made S ws₀ x := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    rcases run_step h with ⟨_, _, _, _, h⟩ | ⟨e, h⟩ | ⟨r, eg, _, h⟩
    · exact run_made G h hs' ha
    · refine run_made G h hs' fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hs _ List.mem_cons_self, e⟩
      · exact ha x hx
    · obtain ⟨d', hd, rfl⟩ := List.mem_map.mp (Tree.of_get eg)
      refine run_made G h (push_all (fun e he free => ?_) hs') ha
      have m := hs s List.mem_cons_self
      match d', hd, he with
      | [], _, he =>
        cases List.mem_singleton.mp he
        rw [show Nat.lor s 0 = s from Nat.or_zero s]; exact m
      | _ :: _, hd, he =>
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
        have mw := mem_row G hd hw
        rw [look_eq G mw] at free ⊢
        obtain ⟨ws, h₁, h₂, h₃⟩ := m
        refine ⟨ws ++ [w], fun v hv => ?_, fun v hv => List.mem_append_left _ (h₂ v hv), begin_more h₃ free⟩
        rcases List.mem_append.mp hv with hv | hv
        · exact h₁ v hv
        · exact List.mem_singleton.mp hv ▸ mw

/-- Whether the words `ws` are a table: they share no demand and serve all. -/
def whole (S : Setup) (d : Nat) (ws : List (List Nat)) : Bool :=
  ws.all (fun w => decide w.Nodup && (S.asks w && w.all S.xs.contains)) &&
  match begin (S.look (S.masks d)) ws 0 with
  | none => false
  | some s => Nat.beq (Nat.land s S.full) S.full

/-- **Such words are a table with bijective deletions.** -/
theorem whole_real {S : Setup} (G : S.Good) (hl : S.xs.length ≤ S.long) {d : Nat} {ws : List (List Nat)}
    (h : whole S d ws = true) : Bijective ws S.xs := by
  unfold whole at h
  obtain ⟨h₀, h⟩ := Bool.and_eq_true_iff.mp h
  have hw := mem_of_all G h₀
  rw [begin_look G hw] at h
  cases e : begin S.mask ws 0 with
  | none => rw [e] at h; cases h
  | some s => rw [e] at h; exact table_real G hl hw e h

/-- **The search returns exactly the tables with the words `ws`**, if one of these is a letter alone. -/
theorem tables_exact {S : Setup} (G : S.Good) (hl : S.xs.length ≤ S.long) {d : Nat} {ws : List (List Nat)}
    {cert sols : List Nat} (h : tables S d ws [] cert = some sols) (hw : ∀ w ∈ ws, w ∈ S.words) {x : Nat} (hx : [x] ∈ ws)
    {F : List Nat → Prop} : (Fam S.xs F ∧ ∀ w ∈ ws, F w) ↔ ∃ s ∈ sols, ∀ w, F w ↔ w ∈ S.words ∧ Holds S s w := by
  constructor
  · rintro ⟨hF, hs⟩
    obtain ⟨s, hs, h⟩ := tables_complete G hF h (fun _ h => nomatch h) fun w h => ⟨hw w h, hs w h⟩
    refine ⟨s, hs, fun w => ⟨fun hf => ?_, fun hf => (h w hf.1).mpr hf.2⟩⟩
    obtain ⟨h₁, h₂⟩ := hF.word w hf
    have mw := G.all w h₁ h₂ (Nat.le_trans (length_le_of_nodup h₁ h₂) hl)
    exact ⟨mw, (h w mw).mp hf⟩
  · rintro ⟨s, hs, hF⟩
    unfold tables at h
    cases e : begin (S.look (S.masks d)) ws 0 with
    | none => rw [e] at h; cases h
    | some s₀ =>
      rw [e] at h
      obtain ⟨⟨vs, h₁, h₂, h₃⟩, hf⟩ := run_made G (ws₀ := ws) h (fun s hs => by
        cases List.mem_singleton.mp hs
        exact ⟨ws, hw, fun _ h => h, begin_look G hw ▸ e⟩) (fun _ h => nomatch h) s hs
      have b := table_real G hl h₁ h₃ hf
      have iff : ∀ w, F w ↔ w ∈ vs := fun w => by
        rw [hF w]
        constructor
        · rintro ⟨mw, h⟩
          rcases ((begin_bits h₃).1 _).mp h with h | ⟨v, hv, h⟩
          · rw [Nat.zero_testBit] at h; cases h
          · exact own_bit G mw (h₁ v hv) h ▸ hv
        · exact fun h => ⟨h₁ w h, ((begin_bits h₃).1 _).mpr (.inr ⟨w, h, mask_bit.mpr (.inl rfl)⟩)⟩
      obtain rfl : F = (· ∈ vs) := funext fun w => propext (iff w)
      have xs : x ∈ S.xs := (G.only _ (hw _ hx)).2.1 x List.mem_cons_self
      refine ⟨b.fam fun h => ?_, h₂⟩
      have := b.once x xs _ h _ (h₂ _ hx) (by rw [without_same])
      cases this

end Cleap.Trace.Obs.FieldsEnv.Reuse
