import Cleap.Bridge.REP186Fast

/-!
# Cleap.Bridge.REP194Shared: one search for many pairs of absent lists (step REP194)

doc/trace/REP194.md; results in doc/reports/REPORT-REP194.md. A table lacks a fixed list `p` and one other list `q`. Many `q` are to be refuted,
and much of the work is the same for them.

* A *lesson* has some words and some lists. It says that no table without `p` and one of these lists has all of the words.
* A state of the search is about a lesson: it has some words of the table, as three numbers with a bit for each demand. `f` says that the
  demand has all its words, `s` that it has room for one more at most, and `r` for two more. For a word itself there is a bit too.
  This is the search of step REP192, but here `f` counts a word more wherever one of the lists of the lesson may serve the demand. The search
  can't go on at such a demand, unless the lesson has one list only.
* So a lesson holds for each list that serves none of the demands that its proof used. A later proof may use a lesson if it holds for all lists
  that this proof is about, and also under the other names of the fields that keep `p` (`Turns`).

**`walk`** is the search, for many lessons in a row. A certificate says at which demand to go on, or which lesson to use, and nothing relies on
it. **`all_told`**: if the searches end, all lessons hold.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Shared

open Absent (Word)
open Reuse (Setup inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)
open Several (forced forced_eq)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## Lessons -/

/-- The digits of a number to the base 2,048, the lowest first, up to the last one, which is 1. There are 1,000 at most before it. -/
noncomputable def digits (n : Nat) (t : List Nat) : List Nat :=
  Nat.rec (fun _ => t) (fun _ next n => when% (Nat.beq n 1) t (Nat.land n 2047 :: next (Nat.shiftRight n 11))) 1000 n

/-- What is before the first `0`, and what is after it. -/
noncomputable def before (l : List Nat) : List Nat := List.rec [] (fun x _ r => when% (Nat.beq x 0) [] (x :: r)) l
noncomputable def after (l : List Nat) : List Nat := List.rec [] (fun x l r => when% (Nat.beq x 0) l r) l

/-- The numbers below `k`, and whether all numbers pass a test. The kernel is twice as fast with these as with `List.filter` and `List.all`. -/
noncomputable def keep (k : Nat) (l : List Nat) : List Nat := List.rec [] (fun x _ r => when% (Nat.blt x k) (x :: r) r) l
noncomputable def every (f : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun x _ r => when% (f x) r false) l

theorem of_keep {k x : Nat} : ∀ {l : List Nat}, x ∈ keep k l → x < k
  | [], h => by cases h
  | y :: l, h => by
    change x ∈ (when% (Nat.blt y k) (y :: keep k l) (keep k l) : List Nat) at h
    cases e : Nat.blt y k with
    | true =>
      rw [e] at h
      exact (List.mem_cons.mp h).elim (fun h => h ▸ Nat.blt_eq.mp e) of_keep
    | false => rw [e] at h; exact of_keep h

theorem of_every {f : Nat → Bool} {x : Nat} : ∀ {l : List Nat}, every f l = true → x ∈ l → f x = true
  | y :: l, h, m => by
    change (when% (f y) (every f l) false : Bool) = true at h
    cases e : f y with
    | true =>
      rw [e] at h
      exact (List.mem_cons.mp m).elim (fun m => m ▸ e) (of_every h)
    | false => rw [e] at h; cases h

theorem some_not {β : Type} {f : β → Bool} : ∀ {l : List β}, l.all f = false → ∃ x ∈ l, ¬ f x = true
  | x :: l, h => by
    cases e : f x with
    | false => exact ⟨x, .head _, by rw [e]; exact Bool.false_ne_true⟩
    | true =>
      rw [List.all_cons, e, Bool.true_and] at h
      obtain ⟨y, hy, e⟩ := some_not h
      exact ⟨y, .tail _ hy, e⟩

/-- What the lessons are about: the words with their numbers, the list `p`, the other names of the fields, the number of the names that undo
them, and a number for each lesson, which has its words and then its lists. -/
structure Course where
  Z : Setup
  word : Nat → Word
  p : Word
  turn : Nat → Word → Word
  undo : Nat → Nat
  data : Nat → Nat
  /-- The lists of a lesson as one number, with a bit for each. -/
  sets : Nat → Nat
  /-- The mask of a word, the masks of the words that serve a demand, and the number of a word with other names. They can be looked up in tables. -/
  mask_ : Nat → Nat
  rows : Nat → List Nat
  image : Nat → Nat → Nat

/-- Some numbers as one, with a bit for each. -/
noncomputable def together (l : List Nat) : Nat := List.rec 0 (fun q _ s => Nat.lor (bit q) s) l

namespace Course
variable (C : Course)

/-- The words of a lesson, as numbers. -/
noncomputable def words (i : Nat) : List Nat := keep C.Z.size (before (digits (C.data i) []))

/-- Its lists, as numbers. -/
noncomputable def lists (i : Nat) : List Nat := keep C.Z.size (after (digits (C.data i) []))

/-- **A lesson**: no table without `p` and one of the lists has all the words. -/
def Told (i : Nat) : Prop := ∀ q ∈ C.lists i, ∀ ws, Lacks ws [C.p, C.word q] C.Z.xs → ¬ ∀ w ∈ C.words i, C.word w ∈ ws

end Course

/-! ## The search -/

/-- The states still to be refuted, each with the number of its lesson. -/
inductive Stack where
  /-- None. -/
  | nil : Stack
  /-- One more. -/
  | cons : Nat → Nat → Nat → Nat → Stack → Stack

/-- One state for each mask of a word that can be new. -/
noncomputable def branch (f s r i : Nat) (es : List Nat) (t : Stack) : Stack :=
  List.rec t (fun e _ t => when% (Nat.beq (Nat.land f e) 0)
    (.cons (Nat.lor f (Nat.land e s)) (Nat.lor s (Nat.land e r)) (Nat.lor r e) i t) t) es

/-- **The search.** An even number is a demand, an odd one a lesson with other names. `stop` has the demands where a lesson can't go on, `ok` says
whether it may use another one, and `known` has the bits of the words of that one. -/
noncomputable def walk (rows : Nat → List Nat) (stop : Nat → Nat) (ok : Nat → Nat → Bool) (known : Nat → Nat) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => Stack.rec true (fun _ _ _ _ _ _ => false) st)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun f s r i t _ => (fun n =>
      when% (Nat.beq (Nat.land c 1) 0)
        (when% (Nat.beq (Nat.land (Nat.lor f (stop i)) (bit n)) 0) (next (branch f s r i (rows n) t)) false)
        (when% (Nat.beq (Nat.land f (known n)) (known n)) (when% (ok i n) (next t) false) false)) (Nat.shiftRight c 1)) st) cs

/-- The mask of a word: a bit for each demand that it serves, and one for itself. -/
noncomputable def mask (Z : Setup) (w : Word) : Nat := (entry Z 0 w).mask

/-- The masks of the words that serve the demand with a number. If there is none, the mask `0`, which changes no state. -/
noncomputable def row (Z : Setup) (word : Nat → Word) (n : Nat) : List Nat :=
  when% (Nat.blt n Z.size) (List.rec [0] (fun m u _ => (u :: ins m u).map fun v => forced (fun n => mask Z (word n)) (code Z v)) (word n)) [0]

/-- All bits below `n`. -/
def ones (n : Nat) : Nat := Nat.pred (Nat.pow 2 n)

/-- The state with some more words. Nothing changes for a word that is known. -/
noncomputable def load (es : List Nat) : Nat → Nat → Nat → Nat → Stack → Stack :=
  List.rec (fun f s r i t => .cons f s r i t) (fun e _ next f s r i t => when% (Nat.beq (Nat.land f e) 0)
    (next (Nat.lor f (Nat.land e s)) (Nat.lor s (Nat.land e r)) (Nat.lor r e) i t) (next f s r i t)) es

namespace Course
variable (C : Course)

/-- The bits of all lists of a lesson, and whether it has just one. -/
noncomputable def served (i : Nat) : Nat := List.rec 0 (fun q _ s => Nat.lor (forced C.mask_ q) s) (forced C.lists i)
noncomputable def lone (i : Nat) : Bool := Nat.beq (forced C.lists i).length 1

/-- What the lists change: all their bits if there is just one list, and else those of the demands. -/
noncomputable def change (i : Nat) : Nat := when% (C.lone i) (C.served i) (Nat.land (C.served i) (ones C.Z.size))

/-- The demands where the search can't go on. -/
noncomputable def stop (i : Nat) : Nat := when% (C.lone i) 0 (Nat.land (C.served i) (ones C.Z.size))

/-- The bits of the words that are absent, `p` and perhaps the only list. -/
noncomputable def shut (i : Nat) : Nat := Nat.lor (bit (Nat.add C.Z.size (code C.Z C.p)))
  (when% (C.lone i) (List.rec 0 (fun q _ _ => bit (Nat.add C.Z.size q)) (forced C.lists i)) 0)

/-- The first state of a lesson, on other ones: with the empty word and those of the lesson. `a` is the mask of `p`, and `b` what the lists change. -/
noncomputable def begin_ (a b i : Nat) : Stack → Stack := (fun low all => load ((0 :: forced C.words i).map (forced C.mask_))
  (Nat.xor (Nat.lor a b) (Nat.land (Nat.lor a b) low)) (Nat.xor all (Nat.land (Nat.lor a b) low)) (Nat.xor all (Nat.land (Nat.land a b) low)) i)
    (ones C.Z.size) (ones (Nat.add C.Z.size C.Z.size))

/-- The number `12 * l + t` stands for lesson `l` with the names `t`. -/
noncomputable def known (n : Nat) : Nat := List.rec 0
  (fun w _ s => Nat.lor (bit (Nat.add C.Z.size (C.image (Nat.mod n 12) w))) s) (forced C.words (Nat.div n 12))

/-- May lesson `i` use it? It is an earlier one, it holds for all lists of `i`, and its words aren't those that are absent. -/
noncomputable def ok (i n : Nat) : Bool := Nat.blt (Nat.div n 12) i && (Nat.beq (Nat.land (forced C.known n) (forced C.shut i)) 0 &&
  every (fun q => Nat.testBit (forced C.sets (Nat.div n 12)) (C.image (C.undo (Nat.mod n 12)) q)) (forced C.lists i))

/-- The first states of `k` lessons from `i` on. -/
noncomputable def starts (a : Nat) (k : Nat) : Nat → Stack :=
  Nat.rec (fun _ => .nil) (fun _ next i => C.begin_ a (forced C.change i) i (next (Nat.succ i))) k

/-- **Whether a certificate proves `k` lessons from `i` on.** -/
noncomputable def teach (i k : Nat) (cs : List Nat) : Bool :=
  walk (forced C.rows) (forced C.stop) (fun i => forced (C.ok i)) (forced C.known) cs (C.starts (forced C.mask_ (code C.Z C.p)) k i)

end Course

/-! ## Bits -/

theorem ones_bit : ∀ {n b : Nat}, (ones n).testBit b = decide (b < n)
  | 0, b => by
    show (0 : Nat).testBit b = _
    rw [Nat.zero_testBit, decide_eq_false (Nat.not_lt_zero _)]
  | n + 1, b => by
    have e : ones (n + 1) = 2 * ones n + 1 := by
      have : 0 < 2 ^ n := Nat.two_pow_pos n
      show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1
      omega
    match b with
    | 0 =>
      rw [e, Nat.testBit_zero, decide_eq_true (by omega), decide_eq_true (Nat.succ_pos _)]
    | b + 1 =>
      rw [e, Nat.testBit_succ, show (2 * ones n + 1) / 2 = ones n by omega, ones_bit]
      exact decide_eq_decide.mpr ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩

/-- How many of the words have the bit. -/
noncomputable def count (Z : Setup) (b : Nat) (l : List Word) : Nat := (l.filter fun v => (mask Z v).testBit b).length

theorem count_cons {Z : Setup} {b : Nat} {v : Word} {l : List Word} :
    count Z b (v :: l) = (if (mask Z v).testBit b = true then 1 else 0) + count Z b l := by
  unfold count
  cases e : (mask Z v).testBit b with
  | true => rw [List.filter_cons, ite_eq_left e, ite_eq_left rfl, List.length_cons, Nat.add_comm]
  | false => rw [List.filter_cons, ite_eq_right (by rw [e]; exact Bool.false_ne_true), ite_eq_right Bool.false_ne_true, Nat.zero_add]


/-- What a state says: it has some words of the table, and its numbers tell how much room is left. `R` is the room of each bit. -/
def Fits (Z : Setup) (ws : List Word) (R : Nat → Nat) (f s r : Nat) : Prop :=
  ∃ H : List Word, H.Nodup ∧ (∀ v ∈ H, v ∈ ws) ∧ ∀ b < Z.size + Z.size, (f.testBit b = true ↔ R b ≤ count Z b H) ∧
    (s.testBit b = true ↔ R b ≤ count Z b H + 1) ∧ (r.testBit b = true ↔ R b ≤ count Z b H + 2)

/-- One of the states for the lesson `i` says something true. -/
def Stack.Has (P : Nat → Nat → Nat → Prop) (i : Nat) : Stack → Prop
  | .nil => False
  | .cons f s r j t => (j = i ∧ P f s r) ∨ Has P i t

theorem branch_old {P : Nat → Nat → Nat → Prop} {i f s r j : Nat} {t : Stack} (h : t.Has P i) : ∀ {es : List Nat}, (branch f s r j es t).Has P i
  | [] => h
  | e :: es => by
    show Stack.Has P i (when% (Nat.beq (Nat.land f e) 0) (.cons _ _ _ _ (branch f s r j es t)) (branch f s r j es t))
    cases Nat.beq (Nat.land f e) 0 with
    | true => exact .inr (branch_old h)
    | false => exact branch_old h

theorem branch_new {P : Nat → Nat → Nat → Prop} {i f s r e : Nat} {t : Stack} (free : Nat.beq (Nat.land f e) 0 = true)
    (h : P (Nat.lor f (Nat.land e s)) (Nat.lor s (Nat.land e r)) (Nat.lor r e)) : ∀ {es : List Nat}, e ∈ es → (branch f s r i es t).Has P i
  | e' :: es, he => by
    show Stack.Has P i (when% (Nat.beq (Nat.land f e') 0) (.cons _ _ _ _ (branch f s r i es t)) (branch f s r i es t))
    rcases List.mem_cons.mp he with rfl | he
    · rw [free]; exact .inl ⟨rfl, h⟩
    · cases Nat.beq (Nat.land f e') 0 with
      | true => exact .inr (branch_new free h he)
      | false => exact branch_new free h he

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long)

include G in
/-- A word has its own bit, and no other word has it. -/
theorem own_bit {v w : Word} (hv : v ∈ Z.words) (hw : w ∈ Z.words) (cv : ∀ m ∈ Z.xs, m :: without m v ∈ Z.words) :
    (mask Z v).testBit (Z.size + Z.code w) = true ↔ v = w := by
  refine mask_bit.trans ⟨?_, fun e => .inl (by rw [e])⟩
  rintro (e | ⟨m, hm, e⟩)
  · exact (code_inj G hw hv (Nat.add_left_cancel e)).symm
  · have := code_lt G (cv m hm); omega

include G in
/-- A word has the bit of a demand exactly if it serves it. -/
theorem ask_bit {m : Nat} {u v : Word} (hd : m :: u ∈ Z.words) (cv : ∀ m ∈ Z.xs, m :: without m v ∈ Z.words) :
    (mask Z v).testBit (Z.code (m :: u)) = true ↔ without m v = u := by
  refine mask_bit.trans ⟨?_, ?_⟩
  · rintro (e | ⟨m', hm', e⟩)
    · have := code_lt G hd; omega
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (cv m' hm') e)
      rfl
  · rintro rfl
    exact .inr ⟨m, (G.only _ hd).2.1 m List.mem_cons_self, rfl⟩

include G in
theorem mask_lt {v : Word} (hv : v ∈ Z.words) (cv : ∀ m ∈ Z.xs, m :: without m v ∈ Z.words) {b : Nat} (h : (mask Z v).testBit b = true) :
    b < Z.size + Z.size ∧ (b < Z.size → ∃ m u, m :: u ∈ Z.words ∧ b = Z.code (m :: u)) ∧
      (¬ b < Z.size → ∃ w ∈ Z.words, b = Z.size + Z.code w) := by
  rcases mask_bit.mp h with e | ⟨m, hm, e⟩
  · have := code_lt G hv
    exact ⟨by omega, fun _ => by exfalso; omega, fun _ => ⟨v, hv, e⟩⟩
  · have := code_lt G (cv m hm)
    exact ⟨by omega, fun _ => ⟨m, _, cv m hm, e⟩, fun _ => by exfalso; omega⟩

/-- What is needed of the room: it is never too small, and right except at the demands of `X`. -/
structure Fair (Z : Setup) (ws : List Word) (R : Nat → Nat) (X : Nat) : Prop where
  low : ∀ m u, m :: u ∈ Z.words → serving m u ws ≤ R (Z.code (m :: u))
  exact_ : ∀ m u, m :: u ∈ Z.words → ¬ X.testBit (Z.code (m :: u)) = true → serving m u ws = R (Z.code (m :: u))
  own : ∀ v ∈ ws, R (Z.size + Z.code v) = 1
  three : ∀ b, R b ≤ 3

variable {ws gone : List Word} (S : Lacks ws gone Z.xs) {R : Nat → Nat} {X : Nat} (F : Fair Z ws R X)

include G hl S

theorem count_serving {m : Nat} {u : Word} (hd : m :: u ∈ Z.words) {l : List Word} (h : ∀ v ∈ l, v ∈ ws) :
    count Z (Z.code (m :: u)) l = serving m u l :=
  congrArg _ (List.filter_congr fun v hv => Bool.eq_iff_iff.mpr ((ask_bit G hd fun _ hm =>
    ask_of G hl (S.nodup v (h v hv)) (S.over v (h v hv)) hm).trans decide_eq_true_iff.symm))

include F in
/-- **No bit has more words than there is room for.** -/
theorem most {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws) {b : Nat} {v : Word} (hv : v ∈ H) (h : (mask Z v).testBit b = true) :
    count Z b H ≤ R b := by
  have cv {v : Word} (h : v ∈ ws) (m : Nat) (hm : m ∈ Z.xs) := ask_of G hl (S.nodup v h) (S.over v h) hm
  obtain ⟨_, low, high⟩ := mask_lt G (Pairs.in_words G S hl (hs v hv)) (cv (hs v hv)) h
  by_cases c : b < Z.size
  · obtain ⟨m, u, hd, rfl⟩ := low c
    rw [count_serving G hl S hd hs]
    refine Nat.le_trans ?_ (F.low m u hd)
    exact length_le_of_nodup (hn.sublist List.filter_sublist) fun x hx =>
      List.mem_filter.mpr ⟨hs x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩
  · obtain ⟨w, hw, rfl⟩ := high c
    have own {x : Word} (hx : x ∈ ws) := own_bit G (Pairs.in_words G S hl hx) hw (cv hx)
    obtain rfl := (own (hs v hv)).mp h
    refine Nat.le_trans ?_ (Nat.le_of_eq (F.own v (hs v hv)).symm)
    exact length_le_of_nodup (xs := [v]) (hn.sublist List.filter_sublist) fun x hx =>
      List.mem_singleton.mpr ((own (hs x (List.mem_filter.mp hx).1)).mp (List.mem_filter.mp hx).2)

include F

/-- **A new word of the table is never refused**, and the numbers stay right. -/
theorem add {f s r : Nat} {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws)
    (hb : ∀ b < Z.size + Z.size, (f.testBit b = true ↔ R b ≤ count Z b H) ∧
      (s.testBit b = true ↔ R b ≤ count Z b H + 1) ∧ (r.testBit b = true ↔ R b ≤ count Z b H + 2))
    {v : Word} (hv : v ∈ ws) (new : v ∉ H) : Nat.beq (Nat.land f (mask Z v)) 0 = true ∧
      ∀ b < Z.size + Z.size, ((Nat.lor f (Nat.land (mask Z v) s)).testBit b = true ↔ R b ≤ count Z b (v :: H)) ∧
        ((Nat.lor s (Nat.land (mask Z v) r)).testBit b = true ↔ R b ≤ count Z b (v :: H) + 1) ∧
        ((Nat.lor r (mask Z v)).testBit b = true ↔ R b ≤ count Z b (v :: H) + 2) := by
  have hn' : (v :: H).Nodup := List.nodup_cons.mpr ⟨new, hn⟩
  have hs' : ∀ x ∈ v :: H, x ∈ ws := List.forall_mem_cons.mpr ⟨hv, hs⟩
  have lt {b : Nat} (h : (mask Z v).testBit b = true) := (mask_lt G (Pairs.in_words G S hl hv)
    (fun m hm => ask_of G hl (S.nodup v hv) (S.over v hv) hm) h).1
  have le {b : Nat} (h : (mask Z v).testBit b = true) : count Z b H + 1 ≤ R b := by
    have := most G hl S F hn' hs' List.mem_cons_self h
    rw [count_cons, ite_eq_left h] at this
    omega
  refine ⟨land_zero.mpr fun b h₁ h₂ => ?_, fun b hb' => ?_⟩
  · have := (hb b (lt h₂)).1.mp h₁
    have := le h₂
    omega
  · obtain ⟨h₁, h₂, h₃⟩ := hb b hb'
    rw [lor_bit, lor_bit, lor_bit, land_bit, land_bit, h₁, h₂, h₃, count_cons]
    cases e : (mask Z v).testBit b with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, Nat.zero_add]
      exact ⟨⟨fun h => h.elim id fun h => (Bool.false_ne_true h.1).elim, .inl⟩,
        ⟨fun h => h.elim id fun h => (Bool.false_ne_true h.1).elim, .inl⟩, ⟨fun h => h.elim id fun h => (Bool.false_ne_true h).elim, .inl⟩⟩
    | true =>
      have := le e
      have := F.three b
      rw [ite_eq_left rfl]
      refine ⟨⟨fun h => ?_, fun h => .inr ⟨rfl, ?_⟩⟩, ⟨fun h => ?_, fun h => .inr ⟨rfl, ?_⟩⟩, ⟨fun _ => ?_, fun _ => .inr rfl⟩⟩
      · exact h.elim (fun h => by omega) fun h => by have h := h.2; omega
      · omega
      · exact h.elim (fun h => by omega) fun h => by have h := h.2; omega
      · omega
      · omega

/-- **More words of the table**, some of them perhaps known. -/
theorem load_sound {i : Nat} {t : Stack} : ∀ {vs : List Word} {f s r : Nat}, (∀ v ∈ vs, v ∈ ws) → Fits Z ws R f s r →
    (load (vs.map (mask Z)) f s r i t).Has (Fits Z ws R) i
  | [], _, _, _, _, h => .inl ⟨rfl, h⟩
  | v :: vs, f, s, r, hv, h => by
    obtain ⟨H, hn, hs, hb⟩ := h
    have hv' : ∀ v ∈ vs, v ∈ ws := fun x hx => hv x (.tail _ hx)
    show (when% (Nat.beq (Nat.land f (mask Z v)) 0) (load (vs.map (mask Z)) _ _ _ i t) (load (vs.map (mask Z)) f s r i t) : Stack).Has _ i
    by_cases new : v ∈ H
    · have hv := hv v (.head _)
      have mv := Pairs.in_words G S hl hv
      have own := (own_bit G mv mv fun m hm => ask_of G hl (S.nodup v hv) (S.over v hv) hm).mpr rfl
      cases c : Nat.beq (Nat.land f (mask Z v)) 0 with
      | false => exact load_sound hv' ⟨H, hn, hs, hb⟩
      | true =>
        refine (land_zero.mp c _ ((hb _ (mask_lt G mv (fun m hm => ask_of G hl (S.nodup v hv) (S.over v hv) hm) own).1).1.mpr ?_) own).elim
        rw [F.own v hv]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨new, own⟩)
    · obtain ⟨free, fits⟩ := add G hl S F hn hs hb (hv v (.head _)) new
      rw [free]
      exact load_sound hv' ⟨v :: H, List.nodup_cons.mpr ⟨new, hn⟩, List.forall_mem_cons.mpr ⟨hv v (.head _), hs⟩, fits⟩

variable {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

omit S hl F in
include at_ in
theorem word_code {v : Word} (hv : v ∈ Z.words) : word (Z.code v) = v :=
  code_inj G (List.mem_of_getElem? (at_ _ (code_lt G hv))) hv (Learn.code_at G (at_ _ (code_lt G hv)))

include at_

/-- **A step loses no table.** -/
theorem step_sound {f s r c i : Nat} (h : Fits Z ws R f s r) (free : Nat.beq (Nat.land (Nat.lor f X) (bit c)) 0 = true) (t : Stack) :
    (branch f s r i (row Z word c) t).Has (Fits Z ws R) i := by
  obtain ⟨H, hn, hs, hb⟩ := h
  have no {b : Nat} (h : (Nat.lor f X).testBit b = true) : b ≠ c := fun e => land_zero.mp free b h (bit_iff.mpr e)
  have same_ : (branch f s r i [0] t).Has (Fits Z ws R) i := by
    have z : Nat.land f 0 = 0 := Nat.and_zero f
    refine branch_new (e := 0) (by rw [z]; rfl) ?_ List.mem_cons_self
    rw [show Nat.lor f (Nat.land 0 s) = f from (congrArg (Nat.lor f) (Nat.zero_and s)).trans (Nat.or_zero f),
      show Nat.lor s (Nat.land 0 r) = s from (congrArg (Nat.lor s) (Nat.zero_and r)).trans (Nat.or_zero s),
      show Nat.lor r 0 = r from Nat.or_zero r]
    exact ⟨H, hn, hs, hb⟩
  unfold row
  cases lt : Nat.blt c Z.size with
  | false => exact same_
  | true =>
    have lt := Nat.blt_eq.mp lt
    have hd := List.mem_of_getElem? (at_ c lt)
    have hc := Learn.code_at G (at_ c lt)
    generalize word c = d at hd hc
    match d with
    | [] => exact same_
    | m :: u =>
      show (branch f s r i ((u :: ins m u).map _) t).Has _ i
      obtain ⟨n, o, _⟩ := G.only _ hd
      obtain ⟨hmu, hu⟩ := List.nodup_cons.mp n
      have less : count Z c H < R c := by
        refine Nat.lt_of_not_le fun le => ?_
        exact no (lor_bit.mpr (.inl ((hb c (by omega)).1.mpr le))) rfl
      rw [← hc, count_serving G hl S hd hs, ← F.exact_ m u hd fun h => no (lor_bit.mpr (.inr h)) hc] at less
      have ex : ∃ v ∈ ws, without m v = u ∧ v ∉ H := by
        have key : ∀ {l : List Word}, l.Nodup → (∀ v ∈ l, v ∈ ws ∧ without m v = u) → serving m u H < l.length →
            ∃ v ∈ ws, without m v = u ∧ v ∉ H := fun {l} hn hm lt => by
          cases e : l.all fun v => decide (v ∈ H) with
          | true =>
            exfalso
            have := length_le_of_nodup (xs := H.filter fun v => decide (without m v = u)) hn fun v hv => List.mem_filter.mpr
              ⟨of_decide_eq_true (List.all_eq_true.mp e v hv), decide_eq_true (hm v hv).2⟩
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt this)
          | false =>
            obtain ⟨v, hv, e⟩ := some_not e
            exact ⟨v, (hm v hv).1, (hm v hv).2, fun h => e (decide_eq_true h)⟩
        exact key (S.distinct.sublist (List.filter_sublist (p := fun v => decide (without m v = u))))
          (fun v hv => ⟨(List.mem_filter.mp hv).1, of_decide_eq_true (List.mem_filter.mp hv).2⟩) less
      obtain ⟨v, hv, e, new⟩ := ex
      obtain ⟨free, fits⟩ := add G hl S F hn hs hb hv new
      refine branch_new free ⟨v :: H, List.nodup_cons.mpr ⟨new, hn⟩, List.forall_mem_cons.mpr ⟨hv, hs⟩, fits⟩ (List.mem_map.mpr ⟨v, ?_, ?_⟩)
      · rw [ins_eq]; exact e ▸ mem_inserts (S.nodup v hv)
      · show forced (fun n => mask Z (word n)) (code Z v) = _
        rw [forced_eq, code_eq, word_code G at_ (Pairs.in_words G S hl hv)]

/-- **The search loses no table**, whatever the certificate is, if the lessons that it may use are right. -/
theorem walk_sound {rows : Nat → List Nat} (hr : ∀ n, rows n = row Z word n) {stop : Nat → Nat} {ok : Nat → Nat → Bool} {known : Nat → Nat}
    {i : Nat} (hX : stop i = X)
    (hk : ∀ n f s r, ok i n = true → Nat.land f (known n) = known n → ¬ Fits Z ws R f s r) : ∀ {cs : List Nat} {st : Stack},
    walk rows stop ok known cs st = true → ¬ st.Has (Fits Z ws R) i
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons f s r j t, h => by
    replace h : (when% (Nat.beq (Nat.land c 1) 0)
        (when% (Nat.beq (Nat.land (Nat.lor f (stop j)) (bit (Nat.shiftRight c 1))) 0)
          (walk rows stop ok known cs (branch f s r j (rows (Nat.shiftRight c 1)) t)) false)
        (when% (Nat.beq (Nat.land f (known (Nat.shiftRight c 1))) (known (Nat.shiftRight c 1)))
          (when% (ok j (Nat.shiftRight c 1)) (walk rows stop ok known cs t) false) false) : Bool) = true := h
    generalize Nat.shiftRight c 1 = n at h
    cases c₁ : Nat.beq (Nat.land c 1) 0 with
    | true =>
      rw [c₁] at h
      cases free : Nat.beq (Nat.land (Nat.lor f (stop j)) (bit n)) 0 with
      | false => rw [free] at h; cases h
      | true =>
        rw [free] at h
        rintro (⟨rfl, hs⟩ | hs)
        · rw [hX] at free
          refine walk_sound hr hX hk h ?_
          rw [hr]
          exact step_sound G hl S F at_ hs free t
        · exact walk_sound hr hX hk h (branch_old hs)
    | false =>
      rw [c₁] at h
      cases c₂ : Nat.beq (Nat.land f (known n)) (known n) with
      | false => rw [c₂] at h; cases h
      | true =>
        rw [c₂] at h
        cases c₃ : ok j n with
        | false => rw [c₃] at h; cases h
        | true =>
          rw [c₃] at h
          rintro (⟨rfl, hs⟩ | hs)
          · exact hk n f s r c₃ (Nat.eq_of_beq_eq_true c₂) hs
          · exact walk_sound hr hX hk h hs

end

/-! ## Lessons -/

namespace Course
variable {C : Course} (G : C.Z.Good) (hl : C.Z.xs.length ≤ C.Z.long) (at_ : ∀ n < C.Z.size, C.Z.words[n]? = some (C.word n))

/-- What is needed of the other names: under each of them the table is one that lacks `p` and another list. -/
def Turns (C : Course) : Prop := ∀ t < 12, ∀ q : Word, q.Nodup → (∀ x ∈ q, x ∈ C.Z.xs) → ∀ ws, Lacks ws [C.p, q] C.Z.xs →
  ∃ ws', Lacks ws' [C.p, C.turn (C.undo t) q] C.Z.xs ∧ C.turn (C.undo t) q ∈ C.Z.words ∧ ∀ v ∈ C.Z.words, C.turn t v ∈ C.Z.words ∧ (C.turn t v ∈ ws → v ∈ ws')

/-- The tables are right. -/
structure Right (C : Course) : Prop where
  mask_ : ∀ n < C.Z.size, C.mask_ n = mask C.Z (C.word n)
  rows : ∀ n, C.rows n = row C.Z C.word n
  image : ∀ t < 12, ∀ n < C.Z.size, C.image t n = code C.Z (C.turn t (C.word n))
  undo : ∀ t < 12, C.undo t < 12
  sets : ∀ i, C.sets i = together (C.lists i)

/-- The room of a bit, if the lists change the bits of `c`. -/
noncomputable def room (C : Course) (c b : Nat) : Nat :=
  if b < C.Z.size then 1 + (if (mask C.Z C.p).testBit b = true then 1 else 0) + (if c.testBit b = true then 1 else 0)
  else 1 - ((if (mask C.Z C.p).testBit b = true then 1 else 0) + if c.testBit b = true then 1 else 0)

theorem in_lists {i q : Nat} (h : q ∈ C.lists i) : q < C.Z.size := of_keep h
theorem in_words {i w : Nat} (h : w ∈ C.words i) : w < C.Z.size := of_keep h

/-- A lesson with one list only. -/
theorem lone_iff {i : Nat} (h : C.lone i = true) : ∃ q, C.lists i = [q] := by
  have h := Nat.eq_of_beq_eq_true h
  rw [forced_eq] at h
  match C.lists i, h with
  | [q], _ => exact ⟨q, rfl⟩

theorem served_bit (A : C.Right) {i b : Nat} : (C.served i).testBit b = true ↔ ∃ q ∈ C.lists i, (mask C.Z (C.word q)).testBit b = true := by
  unfold served
  rw [union_bit, forced_eq]
  exact exists_congr fun q => and_congr_right fun hq => by rw [forced_eq, A.mask_ q (in_lists hq)]

include at_

theorem word_in {n : Nat} (h : n < C.Z.size) : C.word n ∈ C.Z.words := List.mem_of_getElem? (at_ n h)

include G hl

/-- **The room is right** for a table without `p` and one of the lists. -/
theorem fair (A : C.Right) {i q : Nat} (hq : q ∈ C.lists i) (hp : C.p.Nodup) (op : ∀ x ∈ C.p, x ∈ C.Z.xs) {ws : List Word}
    (S : Lacks ws [C.p, C.word q] C.Z.xs) : Fair C.Z ws (C.room (C.change i)) (C.stop i) := by
  have mq := word_in at_ (in_lists hq)
  obtain ⟨nq, oq, _⟩ := G.only _ mq
  have mp := word_of G hl hp op
  have cp : ∀ m ∈ C.Z.xs, m :: without m C.p ∈ C.Z.words := fun m hm => ask_of G hl hp op hm
  have cq : ∀ m ∈ C.Z.xs, m :: without m (C.word q) ∈ C.Z.words := fun m hm => ask_of G hl nq oq hm
  -- the lists change at least what this one does
  have more {b : Nat} (hb : b < C.Z.size) (h : (mask C.Z (C.word q)).testBit b = true) : (C.change i).testBit b = true := by
    have h := (served_bit A).mpr ⟨q, hq, h⟩
    unfold change
    cases C.lone i with
    | true => exact h
    | false => exact land_bit.mpr ⟨h, ones_bit.trans (decide_eq_true hb)⟩
  -- and nothing else outside of `stop`
  have less {b : Nat} (hs : ¬ (C.stop i).testBit b = true) (h : (C.change i).testBit b = true) : (mask C.Z (C.word q)).testBit b = true := by
    unfold change at h
    unfold stop at hs
    cases e : C.lone i with
    | true =>
      rw [e] at h
      obtain ⟨q', e'⟩ := lone_iff e
      obtain ⟨x, hx, h⟩ := (served_bit A).mp h
      rw [e'] at hx hq
      rwa [List.mem_singleton.mp hq, ← List.mem_singleton.mp hx]
    | false => rw [e] at h hs; exact (hs h).elim
  have sum {m : Nat} {u : Word} (hd : m :: u ∈ C.Z.words) : serving m u ws = 1 +
      (if (mask C.Z C.p).testBit (C.Z.code (m :: u)) = true then 1 else 0) +
      (if (mask C.Z (C.word q)).testBit (C.Z.code (m :: u)) = true then 1 else 0) := by
    obtain ⟨n, o, _⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp n
    rw [S.quota m (o m List.mem_cons_self) u hu fun x hx => ⟨o x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩]
    have a := ask_bit G hd cp
    have b := ask_bit G hd cq
    unfold serving
    rw [List.filter_cons, List.filter_cons]
    by_cases x : without m C.p = u <;> by_cases y : without m (C.word q) = u <;>
      simp only [a, b, x, y, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, List.filter_nil, List.length_cons, List.length_nil]
  refine ⟨fun m u hd => ?_, fun m u hd hX => ?_, fun v hv => ?_, fun b => ?_⟩
  · rw [sum hd]
    unfold room
    rw [ite_eq_left (code_lt G hd)]
    refine Nat.add_le_add_left ?_ _
    cases e : (mask C.Z (C.word q)).testBit (C.Z.code (m :: u)) with
    | false => rw [ite_eq_right Bool.false_ne_true]; exact Nat.zero_le _
    | true => rw [ite_eq_left (more (code_lt G hd) e)]; exact Nat.le_refl _
  · rw [sum hd]
    unfold room
    rw [ite_eq_left (code_lt G hd)]
    refine congrArg _ ?_
    cases e : (mask C.Z (C.word q)).testBit (C.Z.code (m :: u)) with
    | true => rw [ite_eq_left (more (code_lt G hd) e)]; rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right]
      intro h
      rw [less hX h] at e; cases e
  · have mv := Pairs.in_words G S hl hv
    have a : ¬ (mask C.Z C.p).testBit (C.Z.size + C.Z.code v) = true := fun h =>
      S.absent _ (.head _) ((own_bit G mp mv cp).mp h ▸ hv)
    have b : ¬ (C.change i).testBit (C.Z.size + C.Z.code v) = true := fun h => by
      refine S.absent _ (.tail _ (.head _)) ((own_bit G mq mv cq).mp (less (fun h' => ?_) h) ▸ hv)
      unfold stop at h'
      cases e : C.lone i with
      | true => rw [e] at h'; exact Bool.false_ne_true ((Nat.zero_testBit _).symm.trans h')
      | false =>
        rw [e] at h'
        exact absurd (of_decide_eq_true (ones_bit.symm.trans (land_bit.mp h').2)) (Nat.not_lt_of_le (Nat.le_add_right _ _))
    unfold room
    rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _)), ite_eq_right a, ite_eq_right b]
  · unfold room
    by_cases c : b < C.Z.size
    · rw [ite_eq_left c]
      cases (mask C.Z C.p).testBit b <;> cases (C.change i).testBit b <;> decide
    · rw [ite_eq_right c]
      exact Nat.le_trans (Nat.sub_le _ _) (by decide)

omit hl G at_ in
/-- **The state before the first word.** -/
theorem empty_fits {c : Nat} {ws : List Word} : Fits C.Z ws (C.room c)
    (Nat.xor (Nat.lor (mask C.Z C.p) c) (Nat.land (Nat.lor (mask C.Z C.p) c) (ones C.Z.size)))
    (Nat.xor (ones (Nat.add C.Z.size C.Z.size)) (Nat.land (Nat.lor (mask C.Z C.p) c) (ones C.Z.size)))
    (Nat.xor (ones (Nat.add C.Z.size C.Z.size)) (Nat.land (Nat.land (mask C.Z C.p) c) (ones C.Z.size))) := by
  refine ⟨[], List.nodup_nil, List.forall_mem_nil _, fun b hb => ?_⟩
  have x (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
  have o (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
  have n (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
  have all : (ones (Nat.add C.Z.size C.Z.size)).testBit b = true := ones_bit.trans (decide_eq_true hb)
  have l₀ : count C.Z b [] = 0 := rfl
  unfold room
  rw [x, x, x, n, n, n, o, all, ones_bit, l₀]
  by_cases k : b < C.Z.size
  · rw [decide_eq_true k, ite_eq_left k]
    cases (mask C.Z C.p).testBit b <;> cases c.testBit b <;> decide
  · rw [decide_eq_false k, ite_eq_right k]
    cases (mask C.Z C.p).testBit b <;> cases c.testBit b <;> decide

omit hl in
theorem code_at_ {n : Nat} (h : n < C.Z.size) : C.Z.code (C.word n) = n := Learn.code_at G (at_ n h)

/-- **One lesson**, if those before it hold. -/
theorem told_one (T : C.Turns) (A : C.Right) (hp : C.p.Nodup) (op : ∀ x ∈ C.p, x ∈ C.Z.xs) (e₀ : C.word 0 = []) {i : Nat} (old : ∀ j < i, C.Told j)
    {cs : List Nat} {st : Stack} (h : walk (forced C.rows) (forced C.stop) (fun i => forced (C.ok i)) (forced C.known) cs st = true)
    (hs : ∀ {P : Nat → Nat → Nat → Prop}, (∀ t, (C.begin_ (forced C.mask_ (code C.Z C.p)) (forced C.change i) i t).Has P i) → st.Has P i) : C.Told i := by
  intro q hq ws S hw
  have mq := word_in at_ (in_lists hq)
  obtain ⟨nq, oq, _⟩ := G.only _ mq
  have mp := word_of G hl hp op
  have F := fair G hl at_ A hq hp op S
  refine walk_sound G hl S F at_ (fun n => forced_eq.trans (A.rows n)) (i := i) forced_eq (fun n f s r hok hf => ?_) h (hs fun t => ?_)
  · rw [forced_eq] at hok hf
    rintro ⟨H, _, sub, hb⟩
    unfold ok at hok
    obtain ⟨lt, hok⟩ := Bool.and_eq_true_iff.mp hok
    obtain ⟨apart, all⟩ := Bool.and_eq_true_iff.mp hok
    rw [forced_eq, forced_eq] at apart
    rw [forced_eq] at all
    have mem := of_every (by rwa [forced_eq] at all) hq
    rw [A.sets] at mem
    unfold together at mem
    obtain ⟨_, mem, e⟩ := union_bit.mp mem
    rw [bit_iff, A.image _ (A.undo (Nat.mod n 12) (Nat.mod_lt _ (by decide))) _ (in_lists hq)] at e
    rw [← e] at mem
    obtain ⟨ws', S', mb, back⟩ := T (Nat.mod n 12) (Nat.mod_lt _ (by decide)) _ nq oq ws S
    refine old _ (Nat.blt_eq.mp lt) _ mem ws' ?_ fun w hw' => ?_
    · rw [code_eq, word_code G at_ mb]; exact S'
    · have mw := word_in at_ (in_words hw')
      obtain ⟨mt, back⟩ := back _ mw
      refine back ?_
      have kb : (C.known n).testBit (C.Z.size + C.Z.code (C.turn (Nat.mod n 12) (C.word w))) = true :=
        union_bit.mpr ⟨w, by rw [forced_eq]; exact hw', bit_iff.mpr (by rw [A.image (Nat.mod n 12) (Nat.mod_lt _ (by decide)) _ (in_words hw'), code_eq]; rfl)⟩
      have fb : f.testBit (C.Z.size + C.Z.code (C.turn (Nat.mod n 12) (C.word w))) = true := by
        rw [← hf] at kb; exact (land_bit.mp kb).1
      have ns : ¬ (C.shut i).testBit (C.Z.size + C.Z.code (C.turn (Nat.mod n 12) (C.word w))) = true := land_zero.mp apart _ kb
      generalize C.turn (Nat.mod n 12) (C.word w) = v at mt fb ns
      have room_ : C.room (C.change i) (C.Z.size + C.Z.code v) = 1 := by
        unfold room
        rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _))]
        have a : ¬ (mask C.Z C.p).testBit (C.Z.size + C.Z.code v) = true := fun h => ns <| lor_bit.mpr <| .inl <| bit_iff.mpr <| by
          rw [(own_bit G mp mt fun m hm => ask_of G hl hp op hm).mp h, code_eq]; rfl
        have b : ¬ (C.change i).testBit (C.Z.size + C.Z.code v) = true := fun h => by
          unfold change at h
          cases e : C.lone i with
          | false =>
            rw [e] at h
            exact absurd (of_decide_eq_true (ones_bit.symm.trans (land_bit.mp h).2)) (Nat.not_lt_of_le (Nat.le_add_right _ _))
          | true =>
            rw [e] at h
            obtain ⟨q', e'⟩ := lone_iff e
            obtain ⟨x, hx, h⟩ := (served_bit A).mp h
            have mx := word_in at_ (in_lists hx)
            rw [e'] at hx
            refine ns (lor_bit.mpr (.inr ?_))
            rw [e, forced_eq, e']
            refine bit_iff.mpr ?_
            show _ = C.Z.size + q'
            rw [← code_at_ G at_ (n := q') (in_lists (e' ▸ List.mem_singleton_self q')), ← List.mem_singleton.mp hx, (own_bit G mx mt fun m hm => ask_of G hl (G.only _ mx).1 (G.only _ mx).2.1 hm).mp h]
        rw [ite_eq_right a, ite_eq_right b]
      have big : C.Z.size + C.Z.code v < C.Z.size + C.Z.size := Nat.add_lt_add_left (code_lt G mt) _
      have := (hb _ big).1.mp fb
      rw [room_] at this
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos this
      obtain ⟨hx, h⟩ := List.mem_filter.mp hx
      have wx := sub x hx
      rwa [← (own_bit G (Pairs.in_words G S hl wx) mt fun m hm => ask_of G hl (S.nodup x wx) (S.over x wx) hm).mp h]
  · rw [forced_eq, forced_eq, code_eq, A.mask_ _ (code_lt G mp), word_code G at_ mp]
    unfold begin_
    have pos : 0 < C.Z.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (in_lists hq)
    have e : (0 :: forced C.words i).map (forced C.mask_) = ((0 :: C.words i).map C.word).map (mask C.Z) := by
      rw [List.map_map, forced_eq]
      exact List.map_congr_left fun w hw => by
        rw [forced_eq]
        exact A.mask_ w ((List.mem_cons.mp hw).elim (fun e => e ▸ pos) in_words)
    rw [e]
    refine load_sound G hl S F (fun v hv => ?_) empty_fits
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hv
    rcases List.mem_cons.mp hw' with rfl | hw'
    · rw [e₀]; exact S.empty
    · exact hw w hw'

omit G hl at_ in
theorem load_old {P : Nat → Nat → Nat → Prop} {i j : Nat} {t : Stack} (h : t.Has P i) : ∀ {es : List Nat} {f s r : Nat},
    (load es f s r j t).Has P i
  | [], _, _, _ => .inr h
  | e :: es, f, s, r => by
    show Stack.Has P i (when% (Nat.beq (Nat.land f e) 0) (load es _ _ _ j t) (load es f s r j t))
    cases Nat.beq (Nat.land f e) 0 with
    | true => exact load_old h
    | false => exact load_old h

omit G hl at_ in
theorem starts_has {P : Nat → Nat → Nat → Prop} {a i : Nat} (h : ∀ t, (C.begin_ a (forced C.change i) i t).Has P i) : ∀ {k j : Nat}, j ≤ i →
    i < j + k → (C.starts a k j).Has P i
  | 0, j, h₁, h₂ => by exfalso; omega
  | k + 1, j, h₁, h₂ => by
    show (C.begin_ a (forced C.change j) j (C.starts a k (Nat.succ j))).Has P i
    by_cases e : j = i
    · subst e; exact h _
    · unfold begin_
      exact load_old (starts_has h (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h₁ e)) (by rw [Nat.succ_add]; exact h₂))

/-- **Some lessons in a row**, if those before them hold. -/
theorem teach_sound (T : C.Turns) (A : C.Right) (hp : C.p.Nodup) (op : ∀ x ∈ C.p, x ∈ C.Z.xs) (e₀ : C.word 0 = []) {i k : Nat} {cs : List Nat}
    (old : ∀ j < i, C.Told j) (h : C.teach i k cs = true) : ∀ j < i + k, C.Told j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    by_cases c : j < i
    · exact old j c
    · exact told_one G hl at_ T A hp op e₀ (fun l hl => ih l hl (Nat.lt_trans hl hj)) h fun hb => starts_has hb (Nat.le_of_not_lt c) hj

end Course

end Cleap.Trace.Obs.FieldsEnv.Open.Shared
