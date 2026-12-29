import Cleap.Bridge.REP150Learn

/-!
# Cleap.Bridge.REP151BOpen: a search with several open absent lists (step REP151B)

doc/trace/REP151B.md; doc/DESIGN.md D24, D33, Q22. A table lacks some lists `gs`, and each of them is open: a state of the search has a
set of candidates for each. A list that is known is a set with one candidate. So one checker serves all numbers of lists, known or open.

A state has two numbers and the sets:

* `s`: the known words, and the demands that they serve;
* `f`: the demands with two known words or more;
* `os`: for each absent list the lists that it can still be.

A demand has one word more than there are absent lists that serve it. So if a new word is the second one at a demand, one of the lists
serves it, and if it is the third or a later one, two do. **`need`** draws the conclusion if just enough of the sets have a list that does.

**`walk`** is the search. A certificate is a list of demands. At a demand with one known word at most, either one of its words is new, or
it has a known one and no absent list serves it. Nothing relies on the certificate.

**`refuted_sound`**: if the search ends, no table that lacks one list of each set has all the given words. `refuted₁` is the same search with
one tree of words in place of three trees (`refuted₁_eq`). For seven fields the kernel needs a third less memory for it.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Several

open Absent (Word)
open Reuse (Setup Tree inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)
open Learn (code_at)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The search -/

/-- The states still to be refuted. -/
inductive Stack where
  /-- None. -/
  | nil : Stack
  /-- One more. -/
  | cons : Nat → Nat → List Nat → Stack → Stack

/-- One number without the bits of another. -/
noncomputable def off (a b : Nat) : Nat := Nat.xor a (Nat.land a b)

/-- How many of the sets have a list in `S`. -/
noncomputable def hits (S : Nat) (os : List Nat) : Nat :=
  List.rec 0 (fun o _ n => when% (Nat.beq (Nat.land o S) 0) n (Nat.succ n)) os

/-- Only the lists in `S`, for the sets that have one. -/
noncomputable def part (S : Nat) (os : List Nat) : List Nat :=
  List.rec [] (fun o _ l => (fun o' => when% (Nat.beq o' 0) (o :: l) (o' :: l)) (Nat.land o S)) os

/-- What is left if `n` of the lists are in `S`, or more. -/
noncomputable def need (n S : Nat) (os : List Nat) : Option (List Nat) :=
  (fun h => when% (Nat.blt h n) none (when% (Nat.beq h n) (some (part S os)) (some os))) (hits S os)

/-- The sets without the lists in `S`, unless one of them gets empty. -/
noncomputable def offs (S : Nat) (os : List Nat) : Option (List Nat) :=
  List.rec (some []) (fun o _ r => Option.rec none (fun l => (fun o' => when% (Nat.beq o' 0) none (some (o' :: l))) (off o S)) r) os

/-- What is left if a new word serves these demands. -/
noncomputable def clash (s f : Nat) (asks : List (Nat × Nat)) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun os => some os) (fun a _ next os =>
    when% (Nat.beq (Nat.land s a.1) 0) (next os)
      (Option.rec none (fun os => next os) (need (when% (Nat.beq (Nat.land f a.1) 0) 1 2) a.2 os))) asks

/-- What is left if the word is new. A known word isn't. -/
noncomputable def left (size s f : Nat) (os : List Nat) (e : Entry) : Option (List Nat) :=
  Option.rec none (fun os => when% (Nat.beq (Nat.land s e.mask) 0) (some os)
    (when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own size)) 0) (clash s f e.asks os) none)) (offs e.own os)

/-- One state for each word. -/
noncomputable def branch (size s f : Nat) (os : List Nat) (es : List Entry) (st : Stack) : Stack :=
  List.rec st (fun e _ st => Option.rec st (fun os => .cons (Nat.lor s e.mask) (Nat.lor f (Nat.land s e.mask)) os st)
    (left size s f os e)) es

/-- The state in which no absent list serves the demand. -/
noncomputable def rest (s f : Nat) (os : List Nat) (r : Row) (st : Stack) : Stack :=
  when% (Nat.beq (Nat.land s r.one) 0) st (Option.rec st (fun os => .cons s f os st) (offs r.set os))

/-- **The search.** It ends well if no state is left. -/
noncomputable def walk (size : Nat) (rows : Nat → Option Row) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => Stack.rec true (fun _ _ _ _ _ => false) st)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun s f os t _ =>
      Option.rec (motive := fun _ => Bool) false (fun r =>
        when% (Nat.beq r.one 0) false (when% (Nat.beq (Nat.land f r.one) 0)
          (next (branch size s f os r.words (rest s f os r t))) false)) (rows c)) st) cs

/-- Goes on with the state that has some more words, given by their numbers. -/
noncomputable def load (size : Nat) (es : Nat → Option Entry) (go : Nat → Nat → List Nat → Bool) (ws : List Nat) : Nat → Nat → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → Bool) go (fun w _ next s f os =>
    Option.rec (motive := fun _ => Bool) false (fun e => when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own size)) 0)
      (Option.rec (motive := fun _ => Bool) true (fun os => next (Nat.lor s e.mask) (Nat.lor f (Nat.land s e.mask)) os)
        (left size s f os e)) (next s f os)) (es w)) ws

/-- **Whether the certificate refutes that a table has the words `ws` and lacks one list of each set.** -/
noncomputable def refuted (Z : Setup) (k : Nat) (os ws cs : List Nat) : Bool :=
  load Z.size (get (entries Z k)) (fun s f os => walk Z.size (get (rows Z k)) cs (.cons s f os .nil)) ws 0 0 os

/-! ## The sets -/

/-- Each set has its list. -/
def Each (Z : Setup) : List Nat → List Word → Prop
  | [], [] => True
  | o :: os, g :: gs => o.testBit (Z.code g) = true ∧ Each Z os gs
  | _, _ => False

theorem off_bit {a b i : Nat} : (off a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i = false := by
  show (a ^^^ (a &&& b)).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

/-- Whether a bit is there, as the program asks. -/
theorem land_one {a n : Nat} : Nat.beq (Nat.land a (bit n)) 0 = !a.testBit n := by
  cases e : a.testBit n with
  | false => exact land_zero.mpr fun b h₁ h₂ => by rw [bit_iff.mp h₂, e] at h₁; cases h₁
  | true => exact ne_zero (land_bit.mpr ⟨e, bit_iff.mpr rfl⟩)

theorem serving_cons {m : Nat} {u g : Word} {gs : List Word} :
    serving m u (g :: gs) = (if without m g = u then 1 else 0) + serving m u gs := by
  unfold serving
  by_cases e : without m g = u
  · rw [List.filter_cons, ite_eq_left (decide_eq_true e), ite_eq_left e, List.length_cons, Nat.add_comm]
  · rw [List.filter_cons, ite_eq_right (by rw [decide_eq_false e]; exact Bool.false_ne_true), ite_eq_right e, Nat.zero_add]

theorem offs_sound {Z : Setup} {S : Nat} : ∀ {os : List Nat} {gs : List Word}, Each Z os gs → (∀ g ∈ gs, S.testBit (Z.code g) = false) →
    ∃ os', offs S os = some os' ∧ Each Z os' gs
  | [], [], _, _ => ⟨[], rfl, trivial⟩
  | o :: os, g :: gs, ⟨h, hs⟩, hg => by
    obtain ⟨os', e, h'⟩ := offs_sound hs fun g h => hg g (List.mem_cons_of_mem _ h)
    have b : (off o S).testBit (Z.code g) = true := off_bit.mpr ⟨h, hg g List.mem_cons_self⟩
    refine ⟨off o S :: os', ?_, b, h'⟩
    show (Option.rec none (fun l => when% (Nat.beq (off o S) 0) none (some (off o S :: l))) (offs S os) : Option (List Nat)) = _
    rw [e]
    show (when% (Nat.beq (off o S) 0) none (some (off o S :: os')) : Option (List Nat)) = _
    rw [ne_zero b]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

section
variable {Z : Setup} {m : Nat} {u : Word}

theorem hits_cons {S o : Nat} {os : List Nat} : hits S (o :: os) = (when% (Nat.beq (Nat.land o S) 0) (hits S os) (Nat.succ (hits S os)) : Nat) :=
  rfl

/-- A list that serves the demand is in its set. -/
theorem hit {o : Nat} {g : Word} (hg : g.Nodup) (h : o.testBit (Z.code g) = true) (e : without m g = u) :
    (Nat.land o (set Z (m :: u))).testBit (Z.code g) = true :=
  land_bit.mpr ⟨h, set_bit.mpr ⟨g, e ▸ mem_inserts hg, rfl⟩⟩

theorem serving_hits : ∀ {os : List Nat} {gs : List Word}, Each Z os gs → (∀ g ∈ gs, g.Nodup) →
    serving m u gs ≤ hits (set Z (m :: u)) os
  | [], [], _, _ => Nat.le_refl _
  | o :: os, g :: gs, ⟨h, hs⟩, hg => by
    have ih := serving_hits hs fun g h => hg g (List.mem_cons_of_mem _ h)
    rw [serving_cons, hits_cons]
    by_cases e : without m g = u
    · rw [ite_eq_left e, ne_zero (hit (hg g List.mem_cons_self) h e)]
      show _ ≤ hits (set Z (m :: u)) os + 1
      omega
    · rw [ite_eq_right e]
      cases Nat.beq (Nat.land o (set Z (m :: u))) 0 with
      | true => show _ ≤ hits (set Z (m :: u)) os; omega
      | false => show _ ≤ hits (set Z (m :: u)) os + 1; omega
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- If not more of the sets have such a list than there are lists that serve the demand, each of them is one. -/
theorem part_sound : ∀ {os : List Nat} {gs : List Word}, Each Z os gs → (∀ g ∈ gs, g.Nodup) →
    hits (set Z (m :: u)) os ≤ serving m u gs → Each Z (part (set Z (m :: u)) os) gs
  | [], [], _, _, _ => trivial
  | o :: os, g :: gs, ⟨h, hs⟩, hg, le => by
    have hg' := fun g h => hg g (List.mem_cons_of_mem _ h)
    have lo := serving_hits (m := m) (u := u) hs hg'
    rw [serving_cons, hits_cons] at le
    show Each Z (when% (Nat.beq (Nat.land o (set Z (m :: u))) 0) (o :: part (set Z (m :: u)) os)
      (Nat.land o (set Z (m :: u)) :: part (set Z (m :: u)) os)) (g :: gs)
    by_cases e : without m g = u
    · have b := hit (hg g List.mem_cons_self) h e
      rw [ite_eq_left e, ne_zero b] at le
      replace le : hits (set Z (m :: u)) os + 1 ≤ 1 + serving m u gs := le
      rw [ne_zero b]
      exact ⟨b, part_sound hs hg' (by omega)⟩
    · rw [ite_eq_right e] at le
      cases c : Nat.beq (Nat.land o (set Z (m :: u))) 0 with
      | true =>
        rw [c] at le
        replace le : hits (set Z (m :: u)) os ≤ 0 + serving m u gs := le
        exact ⟨h, part_sound hs hg' (by omega)⟩
      | false =>
        rw [c] at le
        replace le : hits (set Z (m :: u)) os + 1 ≤ 0 + serving m u gs := le
        exact False.elim (by omega)
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem need_sound {n : Nat} {os : List Nat} {gs : List Word} (h : Each Z os gs) (hg : ∀ g ∈ gs, g.Nodup) (hn : n ≤ serving m u gs) :
    ∃ os', need n (set Z (m :: u)) os = some os' ∧ Each Z os' gs := by
  have le := serving_hits (m := m) (u := u) h hg
  have a : Nat.blt (hits (set Z (m :: u)) os) n = false := by
    cases e : Nat.blt (hits (set Z (m :: u)) os) n with
    | false => rfl
    | true => have := Nat.blt_eq.mp e; omega
  unfold need
  dsimp only
  rw [a]
  cases e : Nat.beq (hits (set Z (m :: u)) os) n with
  | true => exact ⟨_, rfl, part_sound h hg (by rw [Nat.eq_of_beq_eq_true e]; exact hn)⟩
  | false => exact ⟨_, rfl, h⟩

end

/-! ## Nothing is lost -/

/-- One of the states says something true. -/
def Stack.Has (P : Nat → Nat → List Nat → Prop) : Stack → Prop
  | .nil => False
  | .cons s f os st => P s f os ∨ Has P st

/-- What a state says: the words `H` are in the table, and each list is in its set. -/
structure Holds (Z : Setup) (ws gs : List Word) (H : Word → Prop) (s f : Nat) (os : List Nat) : Prop where
  /-- The words are in the table. -/
  sub : ∀ v, H v → v ∈ ws
  /-- A demand has its bit exactly if one of them serves it. -/
  served : ∀ m u, m :: u ∈ Z.words → (s.testBit (Z.code (m :: u)) = true ↔ ∃ v, H v ∧ without m v = u)
  /-- It has its bit in `f` exactly if two of them serve it. -/
  twice : ∀ m u, m :: u ∈ Z.words → (f.testBit (Z.code (m :: u)) = true ↔
    ∃ v w, H v ∧ H w ∧ v ≠ w ∧ without m v = u ∧ without m w = u)
  /-- A word has its bit exactly if it is one of them. -/
  known : ∀ v ∈ Z.words, (s.testBit (Z.size + Z.code v) = true ↔ H v)
  /-- Each list is in its set. -/
  open_ : Each Z os gs

/-- What a state says, for some words. -/
def Fits (Z : Setup) (ws gs : List Word) (s f : Nat) (os : List Nat) : Prop := ∃ H, Holds Z ws gs H s f os

section
variable {Z : Setup} (G : Z.Good) {ws gs : List Word} (S : Lacks ws gs Z.xs) (hl : Z.xs.length ≤ Z.long)
  (hg : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs)

include S in
/-- Different words that serve a demand: one of the lists serves it for each but the first. -/
theorem quota {m : Nat} (hm : m ∈ Z.xs) {v : Word} (hv : v ∈ ws) {xs : List Word} (hn : (v :: xs).Nodup)
    (hx : ∀ x ∈ xs, x ∈ ws ∧ without m x = without m v) : xs.length ≤ serving m (without m v) gs := by
  have le := S.most hn (List.forall_mem_cons.mpr ⟨hv, fun x h => (hx x h).1⟩) hm (without_nodup (S.nodup v hv)) (without_over (S.over v hv))
  have all : serving m (without m v) (v :: xs) = (v :: xs).length := by
    unfold serving
    rw [List.filter_eq_self.mpr fun x h => decide_eq_true ?_]
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact (hx x h).2
  rw [all, List.length_cons] at le
  omega

include G S hl hg

theorem clash_sound {H : Word → Prop} {s f : Nat} {os₀ : List Nat} (h : Holds Z ws gs H s f os₀) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} : ∀ {l : List Nat}, (∀ m ∈ l, m ∈ Z.xs) → ∀ {os : List Nat}, Each Z os gs →
      ∃ os', clash s f (l.map fun m => (bit (code Z (m :: drop m v)), pick Z (set Z) (sets Z k) (m :: drop m v))) os = some os' ∧ Each Z os' gs
  | [], _, os, ho => ⟨os, rfl, ho⟩
  | m :: l, hm, os, ho => by
    have sub := fun m h => hm m (List.mem_cons_of_mem _ h)
    have hm := hm m List.mem_cons_self
    have mv := ask_of G hl (S.nodup v hv) (S.over v hv) hm
    have ih {os : List Nat} := clash_sound h hv new (k := k) sub (os := os)
    show ∃ os', (when% (Nat.beq (Nat.land s (bit (code Z (m :: drop m v)))) 0) (clash s f _ os)
      (Option.rec none (fun os => clash s f _ os) (need (when% (Nat.beq (Nat.land f (bit (code Z (m :: drop m v)))) 0) 1 2)
        (pick Z (set Z) (sets Z k) (m :: drop m v)) os)) : Option (List Nat)) = some os' ∧ _
    rw [drop_eq, code_eq, show sets Z k = Tree.build k (Z.words.map (set Z)) from rfl, pick_eq G mv, land_one, land_one]
    cases a : s.testBit (Z.code (m :: without m v)) with
    | false => exact ih ho
    | true =>
      have enough : (when% (!f.testBit (Z.code (m :: without m v))) 1 2 : Nat) ≤ serving m (without m v) gs := by
        cases b : f.testBit (Z.code (m :: without m v)) with
        | false =>
          obtain ⟨x, hx, e⟩ := (h.served m _ mv).mp a
          exact quota S hm hv (xs := [x]) (List.nodup_cons.mpr ⟨fun i => new (List.mem_singleton.mp i ▸ hx), List.pairwise_singleton _ _⟩)
            fun y hy => List.mem_singleton.mp hy ▸ ⟨h.sub x hx, e⟩
        | true =>
          obtain ⟨x, y, hx, hy, ne, e, e'⟩ := (h.twice m _ mv).mp b
          refine quota S hm hv (xs := [x, y]) (List.nodup_cons.mpr ⟨fun i => ?_, List.nodup_cons.mpr
            ⟨fun i => ne (List.mem_singleton.mp i), List.pairwise_singleton _ _⟩⟩) (List.forall_mem_cons.mpr ⟨⟨h.sub x hx, e⟩,
              List.forall_mem_cons.mpr ⟨⟨h.sub y hy, e'⟩, List.forall_mem_nil _⟩⟩)
          rcases List.mem_cons.mp i with i | i
          · exact new (i ▸ hx)
          · exact new (List.mem_singleton.mp i ▸ hy)
      obtain ⟨os', e, ho'⟩ := need_sound ho (fun g h => (hg g h).1) enough
      show ∃ os', (Option.rec none (fun os => clash s f _ os) (need _ (set Z (m :: without m v)) os) : Option (List Nat)) = some os' ∧ _
      rw [e]
      exact ih ho'

/-- **A new word of the table leaves each list in its set.** -/
theorem left_sound {H : Word → Prop} {s f : Nat} {os : List Nat} (h : Holds Z ws gs H s f os) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} : ∃ os', left Z.size s f os (entry Z k v) = some os' ∧ Each Z os' gs := by
  have mv := Pairs.in_words G S hl hv
  obtain ⟨os₁, e₁, h₁⟩ := offs_sound (S := (entry Z k v).own) h.open_ fun g h' => by
    cases e : (entry Z k v).own.testBit (Z.code g) with
    | false => rfl
    | true =>
      obtain ⟨n, o⟩ := hg g h'
      exact (S.absent g h' (code_inj G (word_of G hl n o) mv ((bit_iff.mp e).trans code_eq) ▸ hv)).elim
  unfold left
  rw [e₁]
  have own : Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0 = true := land_zero.mpr fun b a c =>
    new ((h.known v mv).mp (by have e := shift_own.mp c; rw [code_eq] at e; exact e ▸ a))
  show ∃ os', (when% (Nat.beq (Nat.land s (entry Z k v).mask) 0) (some os₁) (when% (Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0)
    (clash s f (entry Z k v).asks os₁) none) : Option (List Nat)) = some os' ∧ _
  rw [own]
  cases Nat.beq (Nat.land s (entry Z k v).mask) 0 with
  | true => exact ⟨_, rfl, h₁⟩
  | false => exact clash_sound G S hl hg h hv new (fun _ h => h) h₁

omit hg in
theorem Holds.add {H : Word → Prop} {s f : Nat} {os os' : List Nat} (h : Holds Z ws gs H s f os) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    (ho : Each Z os' gs) {k : Nat} : Fits Z ws gs (Nat.lor s (entry Z k v).mask) (Nat.lor f (Nat.land s (entry Z k v).mask)) os' := by
  have mv := Pairs.in_words G S hl hv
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
  refine ⟨fun x => H x ∨ x = v, fun x hx => hx.elim (h.sub x) (· ▸ hv), fun m u hd => ?_, fun m u hd => ?_, fun x hx => ?_, ho⟩
  · rw [lor_bit, h.served m u hd, ask hd]
    constructor
    · rintro (⟨x, hx, e⟩ | e)
      · exact ⟨x, .inl hx, e⟩
      · exact ⟨v, .inr rfl, e⟩
    · rintro ⟨x, hx | rfl, e⟩
      · exact .inl ⟨x, hx, e⟩
      · exact .inr e
  · rw [lor_bit, land_bit, h.twice m u hd, ask hd, h.served m u hd]
    constructor
    · rintro (⟨x, y, hx, hy, r⟩ | ⟨⟨x, hx, e'⟩, e⟩)
      · exact ⟨x, y, .inl hx, .inl hy, r⟩
      · exact ⟨x, v, .inl hx, .inr rfl, fun c => new (c ▸ hx), e', e⟩
    · rintro ⟨x, y, hx | rfl, hy | rfl, ne, e, e'⟩
      · exact .inl ⟨x, y, hx, hy, ne, e, e'⟩
      · exact .inr ⟨⟨x, hx, e⟩, e'⟩
      · exact .inr ⟨⟨y, hy, e'⟩, e⟩
      · exact (ne rfl).elim
  · rw [lor_bit, h.known x hx, mask_bit]
    refine or_congr Iff.rfl ⟨?_, fun e => .inl (by rw [e])⟩
    rintro (e | ⟨m', hm', e⟩)
    · exact code_inj G hx mv (Nat.add_left_cancel e)
    · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G (ask_of G hl (S.nodup v hv) (S.over v hv) hm'))).elim

omit G S hl hg in
/-- The state before the first word. -/
theorem start {os : List Nat} (ho : Each Z os gs) : Fits Z ws gs 0 0 os := by
  have z {b : Nat} : ¬ (0 : Nat).testBit b = true := fun h => by rw [Nat.zero_testBit] at h; cases h
  exact ⟨fun _ => False, nofun, fun m u _ => ⟨fun h => (z h).elim, fun ⟨_, h, _⟩ => h.elim⟩,
    fun m u _ => ⟨fun h => (z h).elim, fun ⟨_, _, h, _⟩ => h.elim⟩, fun v _ => ⟨fun h => (z h).elim, False.elim⟩, ho⟩

/-! ### The steps -/

omit G S hl hg in
theorem branch_old {P : Nat → Nat → List Nat → Prop} {size s f : Nat} {os : List Nat} {st : Stack} (h : Stack.Has P st) :
    ∀ {es : List Entry}, Stack.Has P (branch size s f os es st)
  | [] => h
  | e :: es => by
    show Stack.Has P (Option.rec (branch size s f os es st) (fun os' => .cons (Nat.lor s e.mask) (Nat.lor f (Nat.land s e.mask)) os'
      (branch size s f os es st)) (left size s f os e))
    cases left size s f os e with
    | none => exact branch_old h
    | some _ => exact .inr (branch_old h)

omit G S hl hg in
theorem rest_old {P : Nat → Nat → List Nat → Prop} {s f : Nat} {os : List Nat} {r : Row} {st : Stack} (h : Stack.Has P st) :
    Stack.Has P (rest s f os r st) := by
  unfold rest
  cases Nat.beq (Nat.land s r.one) 0 with
  | true => exact h
  | false =>
    show Stack.Has P (Option.rec st (fun os => .cons s f os st) (offs r.set os))
    cases offs r.set os with
    | none => exact h
    | some _ => exact .inr h

theorem branch_new {H : Word → Prop} {s f : Nat} {os : List Nat} (h : Holds Z ws gs H s f os) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} {st : Stack} : ∀ {es : List Entry}, entry Z k v ∈ es → Stack.Has (Fits Z ws gs) (branch Z.size s f os es st)
  | e :: es, he => by
    show Stack.Has _ (Option.rec (branch Z.size s f os es st) (fun os' => .cons (Nat.lor s e.mask) (Nat.lor f (Nat.land s e.mask)) os'
      (branch Z.size s f os es st)) (left Z.size s f os e))
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨os', e, ho⟩ := left_sound G S hl hg h hv new (k := k)
      rw [e]
      exact .inl (h.add G S hl hv new ho)
    · cases left Z.size s f os e with
      | none => exact branch_new h hv new he
      | some _ => exact .inr (branch_new h hv new he)

omit hg in
/-- A demand that an absent list serves has a word that isn't known, if it hasn't two known words. -/
theorem another {H : Word → Prop} {s f : Nat} {os : List Nat} (h : Holds Z ws gs H s f os) {m : Nat} {u : Word} (hd : m :: u ∈ Z.words)
    (free : f.testBit (Z.code (m :: u)) = false) {g : Word} (hg : g ∈ gs) (e : without m g = u) : ∃ v ∈ ws, without m v = u ∧ ¬ H v := by
  obtain ⟨hn, hin, _⟩ := G.only _ hd
  obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
  have two : 2 ≤ serving m u ws := by
    rw [S.quota m (hin m List.mem_cons_self) u hu fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩]
    have : 0 < serving m u gs := List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, decide_eq_true e⟩)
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
    have bits {v : Word} (hv : v ∈ ws) := h.known v (Pairs.in_words G S hl hv)
    cases c : s.testBit (Z.size + Z.code x) with
    | false => exact ⟨x, hx.1, hx.2, fun h' => by rw [(bits hx.1).mpr h'] at c; cases c⟩
    | true =>
      cases c' : s.testBit (Z.size + Z.code y) with
      | false => exact ⟨y, hy.1, hy.2, fun h' => by rw [(bits hy.1).mpr h'] at c'; cases c'⟩
      | true =>
        have := (h.twice m u hd).mpr ⟨x, y, (bits hx.1).mp c, (bits hy.1).mp c',
          fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self), hx.2, hy.2⟩
        rw [free] at this; cases this

/-- **A step at a demand** loses no table. -/
theorem step_sound {H : Word → Prop} {s f : Nat} {os : List Nat} (h : Holds Z ws gs H s f os) {k n : Nat} {r : Row}
    (hr : (rows Z k).get n = some r) (real : Nat.beq r.one 0 = false) (free : Nat.beq (Nat.land f r.one) 0 = true) (t : Stack) :
    Stack.Has (Fits Z ws gs) (branch Z.size s f os r.words (rest s f os r t)) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Tree.of_get hr)
  match d, hd with
  | [], _ => cases real
  | m :: u, hd =>
    obtain ⟨hn, hin, _⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
    have hm : m ∈ Z.xs := hin m List.mem_cons_self
    have hs : ∀ x ∈ u, x ∈ Z.xs ∧ x ≠ m := fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
    rw [row_eq G hl hd] at free ⊢
    have free : f.testBit (Z.code (m :: u)) = false := by
      cases c : f.testBit (Z.code (m :: u)) with
      | false => rfl
      | true => exact (land_zero.mp free _ c (bit_iff.mpr rfl)).elim
    have he {v : Word} (hv : v ∈ ws) (e : without m v = u) : entry Z k v ∈ (u :: inserts m u).map (entry Z k) :=
      List.mem_map_of_mem (e ▸ mem_inserts (S.nodup v hv))
    by_cases some_ : ∃ g ∈ gs, without m g = u
    · obtain ⟨g, hg', e⟩ := some_
      obtain ⟨v, hv, e, new⟩ := another G S hl h hd free hg' e
      exact branch_new G S hl hg h hv new (he hv e)
    · cases c : s.testBit (Z.code (m :: u)) with
      | false =>
        obtain ⟨v, hv, rfl⟩ := S.each hm hu hs
        exact branch_new G S hl hg h hv (fun c' => by rw [(h.served m _ hd).mpr ⟨v, c', rfl⟩] at c; cases c) (he hv rfl)
      | true =>
        refine branch_old ?_
        obtain ⟨os', e, ho⟩ := offs_sound (S := set Z (m :: u)) h.open_ fun g h' => by
          cases b : (set Z (m :: u)).testBit (Z.code g) with
          | false => rfl
          | true =>
            obtain ⟨w, hw, e⟩ := set_bit.mp b
            have e := code_inj G (word_of G hl (hg g h').1 (hg g h').2) (word_of G hl (of_inserts hmu hu hw).1 fun x hx =>
              ((of_inserts hmu hu hw).2 x hx).elim (· ▸ hm) fun h => (hs x h).1) e
            exact (some_ ⟨g, h', e ▸ without_inserts hmu hw⟩).elim
        show Stack.Has _ (when% (Nat.beq (Nat.land s (bit (Z.code (m :: u)))) 0) t
          (Option.rec t (fun os => .cons s f os t) (offs (set Z (m :: u)) os)))
        rw [land_one, c, e]
        exact .inl ⟨H, h.sub, h.served, h.twice, h.known, ho⟩

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {k : Nat} : ∀ {cs : List Nat} {st : Stack}, walk Z.size (get (rows Z k)) cs st = true → ¬ Stack.Has (Fits Z ws gs) st
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons s f os t, h => by
    have ih {st : Stack} := walk_sound (k := k) (cs := cs) (st := st)
    replace h : (Option.rec (motive := fun _ => Bool) false (fun r => when% (Nat.beq r.one 0) false (when% (Nat.beq (Nat.land f r.one) 0)
      (walk Z.size (get (rows Z k)) cs (branch Z.size s f os r.words (rest s f os r t))) false)) (get (rows Z k) c) : Bool) = true := h
    rw [get_eq] at h
    intro hs
    cases e : (rows Z k).get c with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      replace h : (when% (Nat.beq r.one 0) false (when% (Nat.beq (Nat.land f r.one) 0) _ false) : Bool) = true := h
      cases c₁ : Nat.beq r.one 0 with
      | true => rw [c₁] at h; cases h
      | false =>
        cases c₂ : Nat.beq (Nat.land f r.one) 0 with
        | false => rw [c₁, c₂] at h; cases h
        | true =>
          rw [c₁, c₂] at h
          rcases hs with ⟨H, hs⟩ | hs
          · exact ih h (step_sound G S hl hg hs e c₁ c₂ t)
          · exact ih h (branch_old (rest_old hs))

theorem load_sound {k : Nat} {go : Nat → Nat → List Nat → Bool} (hgo : ∀ s f os, go s f os = true → ¬ Fits Z ws gs s f os) :
    ∀ {l : List Nat} {s f : Nat} {os : List Nat}, (∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws) →
      load Z.size (get (entries Z k)) go l s f os = true → ¬ Fits Z ws gs s f os
  | [], s, f, os, _, h => hgo s f os h
  | n :: l, s, f, os, hw, h => by
    have ih {s f : Nat} {os : List Nat} := load_sound (k := k) hgo (l := l) (s := s) (f := f) (os := os) fun v hv h =>
      hw v hv (List.mem_cons_of_mem _ h)
    replace h : (Option.rec (motive := fun _ => Bool) false (fun e =>
      when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own Z.size)) 0) (Option.rec (motive := fun _ => Bool) true
        (fun os => load Z.size (get (entries Z k)) go l (Nat.lor s e.mask) (Nat.lor f (Nat.land s e.mask)) os) (left Z.size s f os e))
        (load Z.size (get (entries Z k)) go l s f os)) (get (entries Z k) n) : Bool) = true := h
    rw [get_eq] at h
    cases e : (entries Z k).get n with
    | none => rw [e] at h; cases h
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
        have hw := hw v hv List.mem_cons_self
        obtain ⟨os', e, ho⟩ := left_sound G S hl hg F hw new (k := k)
        rw [e] at h
        exact ih h (F.add G S hl hw new ho)

/-- **If the search ends, the table hasn't all of the words.** -/
theorem refuted_sound {k : Nat} {os l cs : List Nat} (h : refuted Z k os l cs = true) (ho : Each Z os gs) :
    ¬ ∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws := fun hw =>
  load_sound G S hl hg (fun _ _ _ h F => walk_sound G S hl hg (st := .cons _ _ _ .nil) h (.inl F)) hw h (start ho)

end

/-! ## With one tree

The entries, the rows and the sets are in three trees. For many words it is quicker to look up only the words, in one tree. The kernel keeps
the entry of a word that it has worked out, if it meets the same word again. -/

section
variable (Z : Setup) (t : Tree Word)

/-- The word itself, but always the same copy. -/
noncomputable def copy (w : Word) : Word := Option.rec w (fun x => x) (get t (code Z w))

/-- The entry of a word. -/
noncomputable def entry₁ (w : Word) : Entry where
  own := bit (code Z w)
  mask := Nat.lor (bit (Nat.add Z.size (code Z w)))
    (List.rec 0 (fun m _ s => Nat.lor (bit (code Z (m :: drop m w))) s) Z.xs)
  asks := Z.xs.map fun m => (bit (code Z (m :: drop m w)), set Z (copy Z t (m :: drop m w)))

/-- The row of a demand. -/
noncomputable def row₁ (d : Word) : Row :=
  List.rec ⟨0, 0, [⟨0, 0, []⟩]⟩ (fun m u _ => ⟨bit (code Z (m :: u)), set Z (copy Z t (m :: u)),
    (u :: ins m u).map fun v => entry₁ Z t (copy Z t v)⟩) d

/-- A value for the word with a number. -/
noncomputable def value {β : Type} (f : Word → β) (n : Nat) : Option β := Option.rec none (fun w => some (f w)) (get t n)

/-- **`refuted`, with one tree.** -/
noncomputable def refuted₁ (os ws cs : List Nat) : Bool :=
  load Z.size (value t (entry₁ Z t)) (fun s f os => walk Z.size (value t (row₁ Z t)) cs (.cons s f os .nil)) ws 0 0 os

end

theorem half_map {α β : Type} {f : α → β} : ∀ {l : List α} {b : Bool}, Tree.half b (l.map f) = (Tree.half b l).map f
  | [], _ => rfl
  | x :: l, true => congrArg (f x :: ·) (half_map (l := l) (b := false))
  | _ :: l, false => half_map (l := l) (b := true)

theorem get_map {β : Type} {f : Word → β} : ∀ {k : Nat} {l : List Word} {n : Nat},
    get (Tree.build k (l.map f)) n = value (Tree.build k l) f n
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | k + 1, x :: l, n => by
    show (when% (Nat.beq n 0) (some (f x)) (when% (Nat.beq (Nat.land n 1) 1) (get (Tree.build k (Tree.half true (l.map f))) (Nat.shiftRight n 1))
        (get (Tree.build k (Tree.half false (l.map f))) (Nat.pred (Nat.shiftRight n 1)))) : Option β) =
      Option.rec none (fun w => some (f w)) (when% (Nat.beq n 0) (some x) (when% (Nat.beq (Nat.land n 1) 1)
        (get (Tree.build k (Tree.half true l)) (Nat.shiftRight n 1)) (get (Tree.build k (Tree.half false l)) (Nat.pred (Nat.shiftRight n 1)))) :
          Option Word)
    rw [half_map, half_map, get_map, get_map]
    cases Nat.beq n 0 <;> cases Nat.beq (Nat.land n 1) 1 <;> rfl

theorem pick_copy {Z : Setup} {k : Nat} {β : Type} {f : Word → β} {w : Word} :
    pick Z f (Tree.build k (Z.words.map f)) w = f (copy Z (Tree.build k Z.words) w) := by
  unfold pick copy
  rw [get_map]
  unfold value
  cases get (Tree.build k Z.words) (code Z w) <;> rfl

theorem entry₁_eq {Z : Setup} {k : Nat} : entry₁ Z (Tree.build k Z.words) = entry Z k := funext fun w => by
  unfold entry₁ entry sets
  congr 1
  exact List.map_congr_left fun m _ => congrArg (Prod.mk _) pick_copy.symm

theorem row₁_eq {Z : Setup} {k : Nat} : row₁ Z (Tree.build k Z.words) = row Z k := funext fun d => match d with
  | [] => rfl
  | m :: u => by
    show Row.mk _ _ _ = Row.mk _ _ _
    unfold sets entries
    rw [pick_copy, entry₁_eq]
    exact congrArg (Row.mk _ _) (List.map_congr_left fun v _ => pick_copy.symm)

theorem refuted₁_eq {Z : Setup} {k : Nat} {os ws cs : List Nat} : refuted₁ Z (Tree.build k Z.words) os ws cs = refuted Z k os ws cs := by
  unfold refuted₁ refuted entries rows
  rw [entry₁_eq, row₁_eq, show value (Tree.build k Z.words) (entry Z k) = get (Tree.build k (Z.words.map (entry Z k))) from funext fun _ =>
    get_map.symm, show value (Tree.build k Z.words) (row Z k) = get (Tree.build k (Z.words.map (row Z k))) from funext fun _ => get_map.symm]

end Cleap.Trace.Obs.FieldsEnv.Open.Several
