import Cleap.Bridge.REP150Learn

/-!
# Cleap.Bridge.REP151Open: a search with one known absent list and one open one (step REP151)

doc/TASK-LEAN-AFTER-1314.md; doc/DESIGN.md D24, D33, Q22. A table lacks a given word `p` and one other list `q`. The list `q` is open,
as in step REP128: a state of the search has the words that are known to be in the table, and the set of the lists that `q` can
still be. So one search serves many lists `q`.

A demand has one word, or two if `p` or `q` serves it. A state has three numbers:

* `s`: the known words, and the demands that they serve;
* `f`: words that can't be new, and the demands that already have two known words;
* `o`: the lists that `q` can still be.

**`walk`** is the search. A certificate is a list of demands. At a demand without a word, or with one if `p` serves it, one of its words
is new. At another demand with one word, either `q` doesn't serve it, or there is another word. Nothing relies on the certificate.

**`refuted_sound`**: if the search ends, no table that lacks `p` and one of the lists has all the given words.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Pair

open Absent (Word)
open Reuse (Setup Tree inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)
open Learn (ownBit ownBit_iff both_bit shut apart one_quota code_at)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The search -/

/-- The states still to be refuted. -/
inductive Stack where
  /-- None. -/
  | nil : Stack
  /-- One more. -/
  | cons : Nat → Nat → Nat → Stack → Stack

/-- One number without the bits of another. -/
noncomputable def off (a b : Nat) : Nat := Nat.xor a (Nat.land a b)

/-- The lists that are left if the word is new. `both` are the demands that `p` serves. -/
noncomputable def left₂ (both s f o : Nat) (e : Entry) : Nat :=
  when% (Nat.beq (Nat.land f e.mask) 0) (left (off s both) o e) 0

/-- The blocked bits with a new word. -/
noncomputable def full (size s f : Nat) (e : Entry) : Nat :=
  Nat.lor f (Nat.lor (Nat.land e.mask s) (Nat.shiftLeft e.own size))

/-- One state for each word. -/
noncomputable def branch (size both s f o : Nat) (es : List Entry) (st : Stack) : Stack :=
  List.rec st (fun e _ st => (fun r => when% (Nat.beq r 0) st (.cons (Nat.lor s e.mask) (full size s f e) r st))
    (left₂ both s f o e)) es

/-- **The search.** It ends well if no state is left. -/
noncomputable def walk (size both : Nat) (rows : Tree Row) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => Stack.rec true (fun _ _ _ _ _ => false) st)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun s f o t _ =>
      Option.rec (motive := fun _ => Bool) false (fun r =>
        when% (Nat.beq (Nat.land f r.one) 0)
          (when% (Nat.beq (Nat.land (off s both) r.one) 0)
            (next (branch size both s f o r.words t))
            (next (branch size both s f (Nat.land o r.set) r.words
              ((fun n => when% (Nat.beq n 0) t (.cons s f n t)) (off o r.set)))))
          false) (get rows c)) st) cs

/-- Goes on with the state that has some more words, given by their numbers. -/
noncomputable def load (size both : Nat) (es : Tree Entry) (go : Nat → Nat → Nat → Bool) (ws : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool) go (fun w _ next s f o =>
    Option.rec (motive := fun _ => Bool) (next s f o) (fun e => when% (Nat.beq (Nat.land f (Nat.shiftLeft e.own size)) 0)
      (next (Nat.lor s e.mask) (full size s f e) (left₂ both s f o e)) (next s f o)) (get es w)) ws

/-- **Whether the certificate refutes that a table has the words `ws` and lacks `p` and one of the lists `o`.** -/
noncomputable def refuted (Z : Setup) (k : Nat) (p : Word) (o : Nat) (ws cs : List Nat) : Bool :=
  load Z.size (Learn.both Z [p]) (entries Z k)
    (fun s f o => walk Z.size (Learn.both Z [p]) (rows Z k) cs (.cons s f o .nil)) ws 0 (shut Z [p]) o

/-! ## Nothing is lost -/

/-- One of the states says something true. -/
def Stack.Has (P : Nat → Nat → Nat → Prop) : Stack → Prop
  | .nil => False
  | .cons s f o st => P s f o ∨ Has P st

theorem off_bit {a b i : Nat} : (off a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i = false := by
  show (a ^^^ (a &&& b)).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

section
variable {Z : Setup} (G : Z.Good) {ws : List Word} {p q : Word} (S : Lacks ws [p, q] Z.xs) (hl : Z.xs.length ≤ Z.long)
  (ha : apart Z.xs [p, q] = true)

/-- What a state says: the words `H` are in the table, and `q` is one of the lists left. -/
structure Holds (Z : Setup) (ws : List Word) (p q : Word) (H : Word → Prop) (s f o : Nat) : Prop where
  /-- The words are in the table. -/
  sub : ∀ v, H v → v ∈ ws
  /-- A demand has its bit exactly if one of them serves it. -/
  served : ∀ m u, m :: u ∈ Z.words → (s.testBit (Z.code (m :: u)) = true ↔ ∃ v, H v ∧ without m v = u)
  /-- It has its bit in `f` exactly if two of them serve it. -/
  twice : ∀ m u, m :: u ∈ Z.words → (f.testBit (Z.code (m :: u)) = true ↔
    ∃ v w, H v ∧ H w ∧ v ≠ w ∧ without m v = u ∧ without m w = u)
  /-- A word has its bit in `f` exactly if it isn't new. -/
  shut : ∀ v ∈ Z.words, (f.testBit (Z.size + Z.code v) = true ↔ H v ∨ v = p)
  /-- The list is left. -/
  open_ : o.testBit (Z.code q) = true

/-- What a state says, for some words. -/
def Fits (Z : Setup) (ws : List Word) (p q : Word) (s f o : Nat) : Prop := ∃ H, Holds Z ws p q H s f o

include ha in
theorem clean_of {g : Word} (hg : g ∈ [p, q]) : g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).1 g hg)

include ha in
theorem apart_one : apart Z.xs [p] = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun g hg => List.mem_singleton.mp hg ▸
    decide_eq_true (clean_of ha (.head _)), List.all_eq_true.mpr fun m _ => decide_eq_true (List.pairwise_singleton _ _)⟩

include G S hl ha

theorem clash_sound {H : Word → Prop} {s f o : Nat} (h : Holds Z ws p q H s f o) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} : ∀ {l : List Nat}, (∀ m ∈ l, m ∈ Z.xs) → ∀ {o : Nat}, o.testBit (Z.code q) = true →
      (clash (off s (Learn.both Z [p])) (l.map fun m => (bit (code Z (m :: drop m v)), pick Z (set Z) (sets Z k) (m :: drop m v)))
        o).testBit (Z.code q) = true
  | [], _, _, ho => ho
  | m :: l, hm, o, ho => by
    have sub := fun m h => hm m (List.mem_cons_of_mem _ h)
    have hm := hm m List.mem_cons_self
    have mv := ask_of G hl (S.nodup v hv) (S.over v hv) hm
    show (when% (Nat.beq (Nat.land (off s (Learn.both Z [p])) (bit (code Z (m :: drop m v)))) 0) (clash _ _ o)
      (when% (Nat.beq (Nat.land o (pick Z (set Z) (sets Z k) (m :: drop m v))) 0) 0 (clash _ _ (Nat.land o _))) : Nat).testBit
        _ = true
    rw [drop_eq, code_eq, show sets Z k = Tree.build k (Z.words.map (set Z)) from rfl, pick_eq G mv]
    cases c : Nat.beq (Nat.land (off s (Learn.both Z [p])) (bit (Z.code (m :: without m v)))) 0 with
    | true => exact clash_sound h hv new sub ho
    | false =>
      have hs : (off s (Learn.both Z [p])).testBit (Z.code (m :: without m v)) = true := by
        cases e : (off s (Learn.both Z [p])).testBit (Z.code (m :: without m v)) with
        | true => rfl
        | false => rw [land_zero.mpr fun b h₁ h₂ => by rw [bit_iff.mp h₂, e] at h₁; cases h₁] at c; cases c
      obtain ⟨hs, hp⟩ := off_bit.mp hs
      obtain ⟨g, hg, e⟩ := (h.served m _ mv).mp hs
      have np : without m p ≠ without m v := fun e' => by
        rw [(both_bit G hl (apart_one ha) mv).mpr ⟨p, List.mem_singleton_self _, e'⟩] at hp; cases hp
      have serves : without m q = without m v := Decidable.byContradiction fun ne =>
        new (S.once hm (h.sub g hg) hv e (fun g' hg' => by
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact fun e' => np (e'.trans e)
          · exact List.mem_singleton.mp hg' ▸ fun e' => ne (e'.trans e)) ▸ hg)
      have hq := (clean_of ha (.tail _ (.head _))).1
      have ho' : (Nat.land o (set Z (m :: without m v))).testBit (Z.code q) = true :=
        land_bit.mpr ⟨ho, set_bit.mpr ⟨q, serves ▸ mem_inserts hq, rfl⟩⟩
      show (when% (Nat.beq (Nat.land o (set Z (m :: without m v))) 0) 0 _ : Nat).testBit _ = true
      rw [ne_zero ho']
      refine clash_sound h hv new sub ?_
      show (Nat.land o (pick Z (set Z) (Tree.build k (Z.words.map (set Z))) (m :: drop m v))).testBit _ = true
      rw [drop_eq, pick_eq G mv]
      exact ho'

/-- **A new word of the table leaves the absent list.** -/
theorem left_sound {H : Word → Prop} {s f o o' : Nat} (h : Holds Z ws p q H s f o) (ho : o'.testBit (Z.code q) = true)
    {v : Word} (hv : v ∈ ws) (new : ¬ H v) {k : Nat} : (left₂ (Learn.both Z [p]) s f o' (entry Z k v)).testBit (Z.code q) = true := by
  have mv := Pairs.in_words G S hl hv
  obtain ⟨hq, oq⟩ := clean_of ha (.tail _ (.head _))
  have free : Nat.beq (Nat.land f (entry Z k v).mask) 0 = true := land_zero.mpr fun b h₁ h₂ => by
    rcases mask_bit.mp h₂ with rfl | ⟨m, hm, rfl⟩
    · rcases (h.shut v mv).mp h₁ with h | rfl
      · exact new h
      · exact S.absent v (.head _) hv
    · obtain ⟨x, y, hx, hy, ne, e, e'⟩ := (h.twice m _ (ask_of G hl (S.nodup v hv) (S.over v hv) hm)).mp h₁
      have le := S.most (G := [x, y, v]) (List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h | h
          · exact ne h
          · exact new (List.mem_singleton.mp h ▸ hx), List.nodup_cons.mpr
          ⟨fun h => new (List.mem_singleton.mp h ▸ hy), List.pairwise_singleton _ _⟩⟩) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h.sub _ hx
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h.sub _ hy
          · exact List.mem_singleton.mp hz ▸ hv) hm (without_nodup (S.nodup v hv)) (without_over (S.over v hv))
      have three : serving m (without m v) [x, y, v] = 3 := by
        unfold serving
        rw [List.filter_cons, List.filter_cons, List.filter_cons, ite_eq_left (decide_eq_true e),
          ite_eq_left (decide_eq_true e'), ite_eq_left (decide_eq_true rfl)]
        rfl
      have := one_quota hm ha (u := without m v)
      omega
  have ho : (Nat.xor o' (Nat.land o' (entry Z k v).own)).testBit (Z.code q) = true := by
    refine xor_land ho ?_
    cases e : (entry Z k v).own.testBit (Z.code q) with
    | false => rfl
    | true =>
      have e := (bit_iff.mp e).trans code_eq
      exact (S.absent q (.tail _ (.head _)) (code_inj G (word_of G hl hq oq) mv e ▸ hv)).elim
  show (when% (Nat.beq (Nat.land f (entry Z k v).mask) 0) _ 0 : Nat).testBit _ = true
  rw [free]
  show (when% (Nat.beq (Nat.land (off s (Learn.both Z [p])) (entry Z k v).mask) 0) _ (clash (off s (Learn.both Z [p])) (entry Z k v).asks _)
    : Nat).testBit _ = true
  cases Nat.beq (Nat.land (off s (Learn.both Z [p])) (entry Z k v).mask) 0 with
  | true => exact ho
  | false => exact clash_sound G S hl ha h hv new (fun _ h => h) ho

omit ha in
theorem Holds.add {H : Word → Prop} {s f o o' : Nat} (h : Holds Z ws p q H s f o) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    (ho : o'.testBit (Z.code q) = true) {k : Nat} :
    Fits Z ws p q (Nat.lor s (entry Z k v).mask) (full Z.size s f (entry Z k v)) o' := by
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
  have own {b : Nat} : (Nat.shiftLeft (entry Z k v).own Z.size).testBit b = true ↔ b = Z.size + Z.code v := by
    refine shift_own.trans ?_
    rw [code_eq]
  have f_bit {b : Nat} : (full Z.size s f (entry Z k v)).testBit b = true ↔ f.testBit b = true ∨
      ((entry Z k v).mask.testBit b = true ∧ s.testBit b = true) ∨ b = Z.size + Z.code v := by
    refine lor_bit.trans (or_congr Iff.rfl (lor_bit.trans (or_congr land_bit own)))
  refine ⟨fun x => H x ∨ x = v, fun x hx => hx.elim (h.sub x) (· ▸ hv), fun m u hd => ?_, fun m u hd => ?_, fun x hx => ?_, ho⟩
  · rw [lor_bit, h.served m u hd, ask hd]
    constructor
    · rintro (⟨x, hx, e⟩ | e)
      · exact ⟨x, .inl hx, e⟩
      · exact ⟨v, .inr rfl, e⟩
    · rintro ⟨x, hx | rfl, e⟩
      · exact .inl ⟨x, hx, e⟩
      · exact .inr e
  · rw [f_bit, h.twice m u hd, ask hd, h.served m u hd]
    constructor
    · rintro (⟨x, y, hx, hy, r⟩ | ⟨e, x, hx, e'⟩ | e)
      · exact ⟨x, y, .inl hx, .inl hy, r⟩
      · exact ⟨x, v, .inl hx, .inr rfl, fun c => new (c ▸ hx), e', e⟩
      · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
    · rintro ⟨x, y, hx | rfl, hy | rfl, ne, e, e'⟩
      · exact .inl ⟨x, y, hx, hy, ne, e, e'⟩
      · exact .inr (.inl ⟨e', x, hx, e⟩)
      · exact .inr (.inl ⟨e, y, hy, e'⟩)
      · exact (ne rfl).elim
  · rw [f_bit, h.shut x hx]
    constructor
    · rintro ((h' | h') | ⟨a, b⟩ | e)
      · exact .inl (.inl h')
      · exact .inr h'
      · rcases mask_bit.mp a with e | ⟨m', hm', e⟩
        · exact .inl (.inr (code_inj G hx mv (Nat.add_left_cancel e)))
        · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)
            (e ▸ code_lt G (ask_of G hl (S.nodup v hv) (S.over v hv) hm'))).elim
      · exact .inl (.inr (code_inj G hx mv (Nat.add_left_cancel e)))
    · rintro ((h' | rfl) | h')
      · exact .inl (.inl h')
      · exact .inr (.inr rfl)
      · exact .inl (.inr h')

omit S in
/-- The state before the first word. -/
theorem start {o : Nat} (ho : o.testBit (Z.code q) = true) : Fits Z ws p q 0 (shut Z [p]) o := by
  have z {b : Nat} : ¬ (0 : Nat).testBit b = true := fun h => by rw [Nat.zero_testBit] at h; cases h
  obtain ⟨hp, op⟩ := clean_of ha (.head _)
  have sh {b : Nat} : (shut Z [p]).testBit b = true ↔ b = Z.size + Z.code p :=
    union_bit.trans ⟨fun ⟨g, hg, e⟩ => List.mem_singleton.mp hg ▸ ownBit_iff.mp e, fun e =>
      ⟨p, List.mem_singleton_self _, ownBit_iff.mpr e⟩⟩
  refine ⟨fun _ => False, nofun, fun m u _ => ⟨fun h => (z h).elim, fun ⟨_, h, _⟩ => h.elim⟩, fun m u hd => ⟨fun h => ?_,
    fun ⟨_, _, h, _⟩ => h.elim⟩, fun v hv => ?_, ho⟩
  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (sh.mp h ▸ code_lt G hd)).elim
  · rw [sh]
    exact ⟨fun e => .inr (code_inj G hv (word_of G hl hp op) (Nat.add_left_cancel e)), fun h =>
      h.elim False.elim fun e => by rw [e]⟩

/-! ### The steps -/

omit G S hl ha in
theorem has_push {P : Nat → Nat → Nat → Prop} {s f o : Nat} {st : Stack} (h : Stack.Has P st) :
    Stack.Has P (when% (Nat.beq o 0) st (.cons s f o st)) := by
  cases Nat.beq o 0 with
  | true => exact h
  | false => exact .inr h

omit G S hl ha in
theorem has_new {s f o b : Nat} {P : Nat → Nat → Nat → Prop} {st : Stack} (ho : o.testBit b = true) (h : P s f o) :
    Stack.Has P (when% (Nat.beq o 0) st (.cons s f o st)) := by
  rw [ne_zero ho]; exact .inl h

omit G S hl ha in
theorem branch_old {P : Nat → Nat → Nat → Prop} {size b s f o : Nat} {st : Stack} (h : Stack.Has P st) : ∀ {es : List Entry},
    Stack.Has P (branch size b s f o es st)
  | [] => h
  | _ :: _ => has_push (branch_old h)

theorem branch_new {H : Word → Prop} {s f o o' : Nat} (h : Holds Z ws p q H s f o) (ho : o'.testBit (Z.code q) = true) {v : Word}
    (hv : v ∈ ws) (new : ¬ H v) {k : Nat} {st : Stack} : ∀ {es : List Entry}, entry Z k v ∈ es →
      Stack.Has (Fits Z ws p q) (branch Z.size (Learn.both Z [p]) s f o' es st)
  | e :: es, he => by
    rcases List.mem_cons.mp he with rfl | he
    · have L := left_sound G S hl ha h ho hv new (k := k)
      exact has_new L (h.add G S hl hv new L)
    · exact has_push (branch_new h ho hv new he)

omit ha in
/-- A demand that `p` or `q` serves has a word that isn't known, if it hasn't two known words. -/
theorem another {H : Word → Prop} {s f o : Nat} (h : Holds Z ws p q H s f o) {m : Nat} {u : Word} (hd : m :: u ∈ Z.words)
    (free : f.testBit (Z.code (m :: u)) = false) {g : Word} (hg : g ∈ [p, q]) (e : without m g = u) :
    ∃ v ∈ ws, without m v = u ∧ ¬ H v := by
  obtain ⟨hn, hin, _⟩ := G.only _ hd
  obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
  have two : 2 ≤ serving m u ws := by
    rw [S.quota m (hin m List.mem_cons_self) u hu fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩]
    have : 0 < serving m u [p, q] := List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, decide_eq_true e⟩)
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
    have mx := Pairs.in_words G S hl hx.1
    have my := Pairs.in_words G S hl hy.1
    have known {v : Word} (hv : v ∈ ws) (mv : v ∈ Z.words) : f.testBit (Z.size + Z.code v) = true ↔ H v :=
      (h.shut v mv).trans ⟨fun h' => h'.resolve_right fun e => S.absent p (.head _) (e ▸ hv), .inl⟩
    cases c : f.testBit (Z.size + Z.code x) with
    | false => exact ⟨x, hx.1, hx.2, fun h' => by rw [(known hx.1 mx).mpr h'] at c; cases c⟩
    | true =>
      cases c' : f.testBit (Z.size + Z.code y) with
      | false => exact ⟨y, hy.1, hy.2, fun h' => by rw [(known hy.1 my).mpr h'] at c'; cases c'⟩
      | true =>
        have := (h.twice m u hd).mpr ⟨x, y, (known hx.1 mx).mp c, (known hy.1 my).mp c',
          fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self), hx.2, hy.2⟩
        rw [free] at this; cases this

/-- **A step at a demand** loses no table. -/
theorem step_sound {H : Word → Prop} {s f o : Nat} (h : Holds Z ws p q H s f o) {k n : Nat} {r : Row}
    (hr : (rows Z k).get n = some r) (free : Nat.beq (Nat.land f r.one) 0 = true) (t : Stack) :
    (Nat.beq (Nat.land (off s (Learn.both Z [p])) r.one) 0 = true →
      Stack.Has (Fits Z ws p q) (branch Z.size (Learn.both Z [p]) s f o r.words t)) ∧
    Stack.Has (Fits Z ws p q) (branch Z.size (Learn.both Z [p]) s f (Nat.land o r.set) r.words
      (when% (Nat.beq (off o r.set) 0) t (.cons s f (off o r.set) t))) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Tree.of_get hr)
  match d, hd with
  | [], _ =>
    have L : (left₂ (Learn.both Z [p]) s f o ⟨0, 0, []⟩).testBit (Z.code q) = true := by
      have ho : (Nat.xor o (Nat.land o 0)).testBit (Z.code q) = true := xor_land h.open_ (Nat.zero_testBit _)
      show (when% (Nat.beq (Nat.land f 0) 0) (when% (Nat.beq (Nat.land (off s (Learn.both Z [p])) 0) 0) _ _) 0 : Nat).testBit _ = true
      rw [show Nat.land f 0 = 0 from Nat.and_zero f]
      show (when% (Nat.beq (Nat.land (off s (Learn.both Z [p])) 0) 0) _ _ : Nat).testBit _ = true
      cases Nat.beq (Nat.land (off s (Learn.both Z [p])) 0) 0 <;> exact ho
    refine ⟨fun _ => has_new L ?_, branch_old (has_new (off_bit.mpr ⟨h.open_, Nat.zero_testBit _⟩) ⟨H, h.sub, h.served, h.twice, h.shut,
      off_bit.mpr ⟨h.open_, Nat.zero_testBit _⟩⟩)⟩
    have e₁ : Nat.lor s 0 = s := Nat.or_zero s
    have e₂ : full Z.size s f ⟨0, 0, []⟩ = f := by
      show f ||| ((0 &&& s) ||| (0 <<< Z.size)) = f
      rw [Nat.zero_and, Nat.zero_shiftLeft, Nat.or_zero, Nat.or_zero]
    show Fits Z ws p q (Nat.lor s 0) (full Z.size s f ⟨0, 0, []⟩) _
    rw [e₁, e₂]
    exact ⟨H, h.sub, h.served, h.twice, h.shut, L⟩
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
    refine ⟨fun c => ?_, ?_⟩
    · have c : (off s (Learn.both Z [p])).testBit (Z.code (m :: u)) = false := by
        cases c' : (off s (Learn.both Z [p])).testBit (Z.code (m :: u)) with
        | false => rfl
        | true => exact (land_zero.mp c _ c' (bit_iff.mpr rfl)).elim
      obtain ⟨v, hv, e, new⟩ : ∃ v ∈ ws, without m v = u ∧ ¬ H v := by
        cases c₁ : (Learn.both Z [p]).testBit (Z.code (m :: u)) with
        | true =>
          obtain ⟨g, hg, e⟩ := (both_bit G hl (apart_one ha) hd).mp c₁
          exact another G S hl h hd free (List.mem_singleton.mp hg ▸ .head _) e
        | false =>
          obtain ⟨v, hv, rfl⟩ := S.each hm hu hs
          refine ⟨v, hv, rfl, fun c' => ?_⟩
          rw [off_bit.mpr ⟨(h.served m _ hd).mpr ⟨v, c', rfl⟩, c₁⟩] at c; cases c
      exact branch_new G S hl ha h h.open_ hv new (he hv e)
    · cases c : (set Z (m :: u)).testBit (Z.code q) with
      | false =>
        have L := off_bit.mpr ⟨h.open_, c⟩
        exact branch_old (has_new L ⟨H, h.sub, h.served, h.twice, h.shut, L⟩)
      | true =>
        obtain ⟨w, hw, e⟩ := set_bit.mp c
        have mq := word_of G hl (clean_of ha (.tail _ (.head _))).1 (clean_of ha (.tail _ (.head _))).2
        have e : without m q = u := by
          obtain rfl := code_inj G mq (word_of G hl (of_inserts hmu hu hw).1 fun x hx =>
            ((of_inserts hmu hu hw).2 x hx).elim (· ▸ hm) fun h => (hs x h).1) e
          exact without_inserts hmu hw
        obtain ⟨v, hv, e, new⟩ := another G S hl h hd free (.tail _ (.head _)) e
        exact branch_new G S hl ha h (land_bit.mpr ⟨h.open_, c⟩) hv new (he hv e)

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {k : Nat} : ∀ {cs : List Nat} {st : Stack}, walk Z.size (Learn.both Z [p]) (rows Z k) cs st = true →
    ¬ Stack.Has (Fits Z ws p q) st
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons s f o t, h => by
    have ih {st : Stack} := walk_sound (k := k) (cs := cs) (st := st)
    replace h : (Option.rec (motive := fun _ => Bool) false (fun r =>
        when% (Nat.beq (Nat.land f r.one) 0)
          (when% (Nat.beq (Nat.land (off s (Learn.both Z [p])) r.one) 0)
            (walk Z.size (Learn.both Z [p]) (rows Z k) cs (branch Z.size (Learn.both Z [p]) s f o r.words t))
            (walk Z.size (Learn.both Z [p]) (rows Z k) cs (branch Z.size (Learn.both Z [p]) s f (Nat.land o r.set) r.words
              (when% (Nat.beq (off o r.set) 0) t (.cons s f (off o r.set) t)))))
          false) (get (rows Z k) c) : Bool) = true := h
    rw [get_eq] at h
    intro hs
    cases e : (rows Z k).get c with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      replace h : (when% (Nat.beq (Nat.land f r.one) 0) _ false : Bool) = true := h
      cases c₁ : Nat.beq (Nat.land f r.one) 0 with
      | false => rw [c₁] at h; cases h
      | true =>
        rw [c₁] at h
        replace h : (when% (Nat.beq (Nat.land (off s (Learn.both Z [p])) r.one) 0) _ _ : Bool) = true := h
        cases c₂ : Nat.beq (Nat.land (off s (Learn.both Z [p])) r.one) 0 with
        | true =>
          rw [c₂] at h
          rcases hs with ⟨H, hs⟩ | hs
          · exact ih h ((step_sound G S hl ha hs e c₁ t).1 c₂)
          · exact ih h (branch_old hs)
        | false =>
          rw [c₂] at h
          rcases hs with ⟨H, hs⟩ | hs
          · exact ih h (step_sound G S hl ha hs e c₁ t).2
          · exact ih h (branch_old (has_push hs))

theorem load_sound {k : Nat} {go : Nat → Nat → Nat → Bool} (hg : ∀ s f o, go s f o = true → ¬ Fits Z ws p q s f o) :
    ∀ {l : List Nat} {s f o : Nat}, (∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws) →
      load Z.size (Learn.both Z [p]) (entries Z k) go l s f o = true → ¬ Fits Z ws p q s f o
  | [], s, f, o, _, h => hg s f o h
  | n :: l, s, f, o, hw, h => by
    have ih {s f o : Nat} := load_sound (k := k) hg (l := l) (s := s) (f := f) (o := o) fun v hv h =>
      hw v hv (List.mem_cons_of_mem _ h)
    replace h : (Option.rec (motive := fun _ => Bool) (load Z.size (Learn.both Z [p]) (entries Z k) go l s f o) (fun e =>
      when% (Nat.beq (Nat.land f (Nat.shiftLeft e.own Z.size)) 0)
        (load Z.size (Learn.both Z [p]) (entries Z k) go l (Nat.lor s e.mask) (full Z.size s f e) (left₂ (Learn.both Z [p]) s f o e))
        (load Z.size (Learn.both Z [p]) (entries Z k) go l s f o)) (get (entries Z k) n) : Bool) = true := h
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
      replace h : (when% (Nat.beq (Nat.land f (Nat.shiftLeft (entry Z k v).own Z.size)) 0) _ _ : Bool) = true := h
      cases c : Nat.beq (Nat.land f (Nat.shiftLeft (entry Z k v).own Z.size)) 0 with
      | false => rw [c] at h; exact ih h
      | true =>
        rw [c] at h
        rintro ⟨H, F⟩
        have new : ¬ H v := fun hv' => land_zero.mp c _ ((F.shut v hv).mpr (.inl hv')) (shift_own.mpr (by rw [code_eq]))
        have hw := hw v hv List.mem_cons_self
        exact ih h (F.add G S hl hw new (left_sound G S hl ha F F.open_ hw new))

/-- **If the search ends, the table hasn't all of the words.** -/
theorem refuted_sound {k o : Nat} {l cs : List Nat} (h : refuted Z k p o l cs = true) (ho : o.testBit (Z.code q) = true) :
    ¬ ∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws := fun hw =>
  load_sound G S hl ha (fun _ _ _ h F => walk_sound G S hl ha (st := .cons _ _ _ .nil) h (.inl F)) hw h (start G hl ha ho)

end

end Cleap.Trace.Obs.FieldsEnv.Open.Pair
