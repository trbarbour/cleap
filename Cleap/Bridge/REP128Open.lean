import Cleap.Bridge.REP121Order

/-!
# Cleap.Bridge.REP128Open: a search that leaves the absent list open (step REP128)

doc/TASK-LEAN-AFTER-1201.md; doc/DESIGN.md D24, D33, Q22. A table lacks one list `q`, and `q` is its only surplus. Step
REP110 refutes one `q` at a time. Here `q` is open: a state has the words that are known to be in the table, and the set of
all lists that `q` can still be. So one refutation serves many lists.

A *demand* is a field `m` and a list `u` without it. A word *serves* it if it is `u` once `m` is taken out. Two words of the
table serve the same demand only if `q` serves it too. So a new word that meets a known one at a demand leaves only the
lists `q` that serve it. A state without a list is refuted.

* **`walk`**: the search. A certificate says at which demand to go on, and how. Nothing relies on it.
  - *Branch*: one state for each word that can serve the demand.
  - *Narrow*: the same state, with the lists `q` that one of these words leaves.
  - *Twice*: a demand that `q` serves has two words. So a list `q` that serves it stays only if two words leave it.
  - *Known*: some words of the state are already refuted.
* `load`: the state with some given words.
* **`walk_sound`**: a table is never lost. **`refuted_sound`**: if the search ends, no list `q` of the start is possible.

The kernel runs these programs. So they use the recursors, which cost it less than what the compiler makes of a recursive
definition. `place_eq`, `drop_eq`, `ins_eq` and `get_eq` say that some are programs of step REP72.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open

open Absent (Word)
open Reuse (Setup Tree inserts rank one_bit lor_bit land_zero code_inj code_lt mem_inserts)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## Words and their numbers -/

/-- How many letters of the list are smaller than `x`. -/
noncomputable def fewer (x : Nat) (seen : List Nat) : Nat :=
  List.rec 0 (fun y _ n => when% (Nat.blt y x) (Nat.succ n) n) seen

/-- The number of a word, as in step REP72. -/
noncomputable def place (ks : List Nat) : List Nat → Word → Nat :=
  List.rec (motive := fun _ => List Nat → Word → Nat) (fun _ _ => 0) (fun k _ next seen w =>
    List.rec 0 (fun x w _ => Nat.succ (Nat.add (Nat.mul (Nat.sub x (fewer x seen)) k) (next (x :: seen) w))) w) ks

/-- The word without `m`. -/
noncomputable def drop (m : Nat) (w : Word) : Word := List.rec [] (fun x _ v => when% (Nat.beq x m) v (x :: v)) w

/-- The words that become `u` if `m` is taken out, except `u` itself. -/
noncomputable def ins (m : Nat) (u : Word) : List Word :=
  List.rec [[m]] (fun x u vs => (m :: x :: u) :: List.rec [] (fun v _ l => (x :: v) :: l) vs) u

/-- The value for a number in a tree of step REP72. -/
noncomputable def get {β : Type} (t : Tree β) : Nat → Option β :=
  Tree.rec (motive := fun _ => Nat → Option β) (fun _ => none) (fun x _ _ odd even n => when% (Nat.beq n 0) (some x)
    (when% (Nat.beq (Nat.land n 1) 1) (odd (Nat.shiftRight n 1)) (even (Nat.pred (Nat.shiftRight n 1))))) t

theorem fewer_eq {x : Nat} : ∀ {l : List Nat}, fewer x l = Reuse.below x l
  | [] => rfl
  | y :: l => by
    show (when% (Nat.blt y x) (Nat.succ (fewer x l)) (fewer x l) : Nat) =
      bif Nat.blt y x then Nat.succ (Reuse.below x l) else Reuse.below x l
    rw [fewer_eq]; cases Nat.blt y x <;> rfl

theorem place_eq : ∀ {ks seen : List Nat} {w : Word}, place ks seen w = rank ks seen w
  | [], _, _ => by unfold rank; rfl
  | _ :: _, _, [] => rfl
  | k :: ks, seen, x :: w => by
    show Nat.succ (Nat.add (Nat.mul (Nat.sub x (fewer x seen)) k) (place ks (x :: seen) w)) = _
    rw [fewer_eq, place_eq]; rfl

theorem drop_eq {m : Nat} : ∀ {w : Word}, drop m w = without m w
  | [] => rfl
  | x :: w => by
    show (when% (Nat.beq x m) (drop m w) (x :: drop m w) : Word) = _
    rw [drop_eq]
    cases e : Nat.beq x m with
    | true => rw [Nat.eq_of_beq_eq_true e, without_same]
    | false => rw [without_other fun h => by rw [h, Nat.beq_refl] at e; cases e]

theorem ins_eq {m : Nat} : ∀ {u : Word}, ins m u = inserts m u
  | [] => rfl
  | x :: u => by
    have e : ∀ {l : List Word}, (List.rec [] (fun v _ l => (x :: v) :: l) l : List Word) = l.map (x :: ·) := fun {l} => by
      induction l with
      | nil => rfl
      | cons _ _ ih => exact congrArg _ ih
    show (m :: x :: u) :: _ = _
    rw [e]
    exact congrArg (fun l => (m :: x :: u) :: List.map (x :: ·) l) ins_eq

theorem get_eq {β : Type} : ∀ {t : Tree β} {n : Nat}, get t n = t.get n
  | .leaf, _ => rfl
  | .node x l r, n => by
    show (when% (Nat.beq n 0) (some x) (when% (Nat.beq (Nat.land n 1) 1) (get l (Nat.shiftRight n 1))
      (get r (Nat.pred (Nat.shiftRight n 1)))) : Option β) = bif Nat.beq n 0 then _ else bif _ then _ else _
    rw [get_eq, get_eq]
    cases Nat.beq n 0 <;> cases Nat.beq (Nat.land n 1) 1 <;> rfl

/-! ## The tables of the program -/

/-- The number with one bit. -/
def bit (n : Nat) : Nat := Nat.shiftLeft 1 n

/-- What is known about a word. -/
structure Entry where
  /-- Its bit in a set of lists. -/
  own : Nat
  /-- Its bits in a state: a bit for the word, above those of all demands, and one for each demand that it serves. -/
  mask : Nat
  /-- For each of its demands the bit, and the set of the words that serve it. -/
  asks : List (Nat × Nat)

/-- What is known about a demand. -/
structure Row where
  /-- Its bit in a state. -/
  one : Nat
  /-- The set of the words that serve it. -/
  set : Nat
  /-- These words. -/
  words : List Entry

section
variable (Z : Setup) (k : Nat)

/-- The number of a word. -/
noncomputable def code (w : Word) : Nat := place Z.ks [] w

/-- A value for each word, looked up in a tree. The kernel works each out once. -/
noncomputable def pick {β : Type} (f : Word → β) (t : Tree β) (w : Word) : β :=
  Option.rec (f w) (fun x => x) (get t (code Z w))

/-- The set of the words that serve a demand. -/
noncomputable def set (d : Word) : Nat :=
  List.rec 0 (fun m u _ => List.rec 0 (fun w _ s => Nat.lor (bit (code Z w)) s) (u :: ins m u)) d

/-- These sets. -/
noncomputable def sets : Tree Nat := Tree.build k (Z.words.map (set Z))

/-- The entry of a word. -/
noncomputable def entry (w : Word) : Entry where
  own := bit (code Z w)
  mask := Nat.lor (bit (Nat.add Z.size (code Z w)))
    (List.rec 0 (fun m _ s => Nat.lor (bit (code Z (m :: drop m w))) s) Z.xs)
  asks := Z.xs.map fun m => (bit (code Z (m :: drop m w)), pick Z (set Z) (sets Z k) (m :: drop m w))

/-- The entries. -/
noncomputable def entries : Tree Entry := Tree.build k (Z.words.map (entry Z k))

/-- The row of a demand. That of the empty word, which is no demand, changes nothing. -/
noncomputable def row (d : Word) : Row :=
  List.rec ⟨0, 0, [⟨0, 0, []⟩]⟩ (fun m u _ => ⟨bit (code Z (m :: u)), pick Z (set Z) (sets Z k) (m :: u),
    (u :: ins m u).map (pick Z (entry Z k) (entries Z k))⟩) d

/-- The rows. -/
noncomputable def rows : Tree Row := Tree.build k (Z.words.map (row Z k))

end

/-! ## The search -/

/-- The lists that are left if a known word serves one of the demands. -/
noncomputable def clash (s : Nat) (asks : List (Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun q => q) (fun a _ next q => when% (Nat.beq (Nat.land s a.1) 0) (next q)
    ((fun q => when% (Nat.beq q 0) 0 (next q)) (Nat.land q a.2))) asks

/-- The lists of `q` that are left if the word is added to the state `s`. -/
noncomputable def left (s q : Nat) (e : Entry) : Nat :=
  (fun q => when% (Nat.beq (Nat.land s e.mask) 0) q (clash s e.asks q)) (Nat.xor q (Nat.land q e.own))

/-- The states still to be refuted: for each the known words, and the lists that are left. -/
inductive Stack where
  /-- None. -/
  | nil : Stack
  /-- One more. -/
  | cons : Nat → Nat → Stack → Stack

/-- One state for each word. -/
noncomputable def branch (s q : Nat) (es : List Entry) (st : Stack) : Stack :=
  List.rec st (fun e _ st => (fun r => when% (Nat.beq r 0) st (.cons (Nat.lor s e.mask) r st)) (left s q e)) es

/-- The lists that one of the words leaves. -/
noncomputable def narrow (s q : Nat) (es : List Entry) : Nat := List.rec 0 (fun e _ r => Nat.lor (left s q e) r) es

/-- The lists that a word leaves. One that is known already leaves all. -/
noncomputable def keeps (size s q : Nat) (e : Entry) : Nat :=
  when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own size)) 0) (left s q e) q

/-- The lists that one of the words leaves, and those that two of them leave. -/
noncomputable def twice (size s q : Nat) (es : List Entry) : Nat × Nat :=
  List.rec (0, 0) (fun e _ r => (fun n => (Nat.lor n r.1, Nat.lor (Nat.land n r.1) r.2)) (keeps size s q e)) es

/-- **The search.** Two bits of each number of the certificate are the kind of the step, and the others its demand or the
number of a known set. The search ends well if no state is left. -/
noncomputable def walk (size : Nat) (rows : Tree Row) (known : Tree Nat) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => Stack.rec true (fun _ _ _ _ => false) st)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun s q t _ =>
      when% (Nat.beq (Nat.land c 3) 3)
        (Option.rec (motive := fun _ => Bool) false (fun b => when% (Nat.beq (Nat.land s b) b) (next t) false)
          (get known (Nat.shiftRight c 2)))
        (Option.rec (motive := fun _ => Bool) false (fun r =>
          when% (Nat.beq (Nat.land c 3) 2)
            (next ((fun n => when% (Nat.beq n 0) t (.cons s n t))
              ((fun a => Nat.lor (Nat.xor q a) (twice size s a r.words).2) (Nat.land q r.set))))
            (when% (Nat.beq (Nat.land s r.one) 0)
              (when% (Nat.beq (Nat.land c 3) 0) (next (branch s q r.words t))
                (next ((fun n => when% (Nat.beq n 0) t (.cons s n t)) (narrow s q r.words)))) false))
          (get rows (Nat.shiftRight c 2)))) st) cs

/-- Goes on with the state that has some more words, given by their numbers. -/
noncomputable def load (size : Nat) (es : Tree Entry) (go : Nat → Nat → Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) go (fun w _ next s q =>
    Option.rec (motive := fun _ => Bool) (next s q) (fun e => when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own size)) 0)
      (next (Nat.lor s e.mask) (left s q e)) (next s q)) (get es w)) ws

/-- **Whether the certificate refutes each of some sets of words, for all lists of the set `q`.** The words are the common
ones `sure` and those of one of the `starts`. The search begins with the last of these. -/
noncomputable def refuted (Z : Setup) (k : Nat) (known : Tree Nat) (q : Nat) (sure : List Nat) (starts : List (List Nat))
    (cs : List Nat) : Bool :=
  (fun begin => begin (fun s o => List.rec (motive := fun _ => Stack → Bool) (walk Z.size (rows Z k) known cs)
    (fun ws _ next st => load Z.size (entries Z k) (fun s o => next (.cons s o st)) ws s o) starts .nil))
    fun go => load Z.size (entries Z k) go sure 0 q

/-- The bits of some words, given by their numbers. -/
noncomputable def owns (size : Nat) (ws : List Nat) : Nat := List.rec 0 (fun w _ s => Nat.lor (bit (Nat.add size w)) s) ws

/-! ## Nothing is lost -/

theorem without_inserts {m : Nat} : ∀ {u : Word}, m ∉ u → ∀ {v}, v ∈ u :: inserts m u → without m v = u := by
  have one {u : Word} (h : m ∉ u) : without m (m :: u) = u := by rw [without_same, without_self h]
  intro u
  induction u with
  | nil =>
    intro h v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · rw [List.mem_singleton.mp hv]; exact one h
  | cons x u ih =>
    intro h v hv
    have hu : m ∉ u := fun h' => h (List.mem_cons_of_mem _ h')
    have hx : x ≠ m := fun e => h (e ▸ List.mem_cons_self)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact without_self h
    · unfold inserts at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact one h
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        rw [without_other hx, ih hu (List.mem_cons_of_mem _ hw)]

theorem perm_of {m : Nat} : ∀ {u v : Word}, v ∈ inserts m u → v.Perm (m :: u)
  | [], v, h => List.mem_singleton.mp h ▸ List.Perm.refl _
  | x :: u, v, h => by
    unfold inserts at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .refl _
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact ((perm_of hw).cons x).trans (.swap m x u)

theorem of_inserts {m : Nat} {u : Word} (hm : m ∉ u) (hu : u.Nodup) {v : Word} (hv : v ∈ u :: inserts m u) :
    v.Nodup ∧ ∀ x ∈ v, x = m ∨ x ∈ u := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨hu, fun x hx => .inr hx⟩
  · have p := perm_of hv
    exact ⟨p.nodup_iff.mpr (List.nodup_cons.mpr ⟨hm, hu⟩), fun x hx => List.mem_cons.mp (p.mem_iff.mp hx)⟩

theorem bit_iff {n b : Nat} : (bit n).testBit b = true ↔ b = n := one_bit

/-- A union over a list. -/
theorem union_bit {β : Type} {f : β → Nat} {b : Nat} : ∀ {l : List β},
    (List.rec 0 (fun x _ s => Nat.lor (f x) s) l : Nat).testBit b = true ↔ ∃ x ∈ l, (f x).testBit b = true
  | [] => ⟨fun h => (by rw [show (List.rec 0 (fun x _ s => Nat.lor (f x) s) ([] : List β) : Nat) = 0 from rfl,
      Nat.zero_testBit] at h; cases h), fun ⟨_, h, _⟩ => nomatch h⟩
  | x :: l => by
    refine lor_bit.trans ⟨fun h => ?_, fun ⟨y, hy, h⟩ => ?_⟩
    · rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, h⟩ := union_bit.mp h
        exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl h
      · exact .inr (union_bit.mpr ⟨y, hy, h⟩)

theorem ne_zero {n b : Nat} (h : n.testBit b = true) : Nat.beq n 0 = false := by
  cases e : Nat.beq n 0 with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e, Nat.zero_testBit] at h; cases h

theorem xor_land {n a b : Nat} (h : n.testBit b = true) (ha : a.testBit b = false) :
    (Nat.xor n (Nat.land n a)).testBit b = true := by
  show (n ^^^ (n &&& a)).testBit b = true
  rw [Nat.testBit_xor, Nat.testBit_and, h, ha]; rfl

theorem shift_own {c n b : Nat} : (Nat.shiftLeft (bit c) n).testBit b = true ↔ b = n + c := by
  have e : Nat.shiftLeft (bit c) n = bit (n + c) := by
    show (1 <<< c) <<< n = 1 <<< (n + c)
    rw [← Nat.shiftLeft_add, Nat.add_comm]
  rw [e]; exact bit_iff

section
variable {Z : Setup} (G : Z.Good)

theorem code_eq {w : Word} : code Z w = Z.code w := place_eq

include G in
/-- What is looked up is the value of the word. -/
theorem pick_eq {β : Type} {f : Word → β} {k : Nat} {w : Word} (hw : w ∈ Z.words) :
    pick Z f (Tree.build k (Z.words.map f)) w = f w := by
  unfold pick
  rw [get_eq, code_eq]
  cases e : (Tree.build k (Z.words.map f)).get (Z.code w) with
  | none => rfl
  | some x =>
    have h := Tree.get_at e
    rw [List.getElem?_map] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have : (Z.words.map Z.code)[Z.code w]? = some (Z.code v) := by rw [List.getElem?_map, hv]; rfl
    rw [G.apart, List.getElem?_range (code_lt G hw)] at this
    exact congrArg f (code_inj G (List.mem_of_getElem? hv) hw (Option.some.inj this).symm)

theorem set_bit {m : Nat} {u : Word} {b : Nat} :
    (set Z (m :: u)).testBit b = true ↔ ∃ w ∈ u :: inserts m u, b = Z.code w := by
  show (List.rec 0 (fun w _ s => Nat.lor (bit (code Z w)) s) (u :: ins m u) : Nat).testBit b = true ↔ _
  refine (union_bit (f := fun w => bit (code Z w)) (l := u :: ins m u)).trans ?_
  rw [ins_eq]
  exact exists_congr fun w => and_congr Iff.rfl (by rw [bit_iff, code_eq])

theorem mask_bit {k : Nat} {w : Word} {b : Nat} : (entry Z k w).mask.testBit b = true ↔
    b = Z.size + Z.code w ∨ ∃ m ∈ Z.xs, b = Z.code (m :: without m w) := by
  refine lor_bit.trans (or_congr ?_ ?_)
  · rw [bit_iff, code_eq]; exact Iff.rfl
  · rw [union_bit]
    exact exists_congr fun m => and_congr Iff.rfl (by rw [bit_iff, code_eq, drop_eq])

variable {ws : List Word} {q : Word} (S : Lacks ws [q] Z.xs) (hl : Z.xs.length ≤ Z.long)
  (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ Z.xs)

/-- What a state says: the words `H` are in the table, the state has their bits, and `q` is one of the lists left. -/
structure Holds (Z : Setup) (ws : List Word) (q : Word) (H : Word → Prop) (s o : Nat) : Prop where
  /-- The words are in the table. -/
  sub : ∀ v, H v → v ∈ ws
  /-- A demand has its bit exactly if one of them serves it. -/
  served : ∀ m u, m :: u ∈ Z.words → (s.testBit (Z.code (m :: u)) = true ↔ ∃ v, H v ∧ without m v = u)
  /-- A word has its bit exactly if it is one of them. -/
  known : ∀ v ∈ Z.words, (s.testBit (Z.size + Z.code v) = true ↔ H v)
  /-- The list is left. -/
  open_ : o.testBit (Z.code q) = true

/-- What a state says, for some words. -/
def Fits (Z : Setup) (ws : List Word) (q : Word) (s o : Nat) : Prop := ∃ H, Holds Z ws q H s o

/-- One of the states says something true. -/
def Stack.Has (P : Nat → Nat → Prop) : Stack → Prop
  | .nil => False
  | .cons s o st => P s o ∨ Has P st

include G hl in
theorem word_of {v : Word} (hn : v.Nodup) (ho : ∀ x ∈ v, x ∈ Z.xs) : v ∈ Z.words :=
  G.all v hn ho (Nat.le_trans (length_le_of_nodup hn ho) hl)

include G hl in
theorem ask_of {v : Word} (hn : v.Nodup) (ho : ∀ x ∈ v, x ∈ Z.xs) {m : Nat} (hm : m ∈ Z.xs) : m :: without m v ∈ Z.words :=
  word_of G hl (List.nodup_cons.mpr ⟨fun h => (mem_without.mp h).2 rfl, without_nodup hn⟩) fun x hx =>
    (List.mem_cons.mp hx).elim (· ▸ hm) fun hx => ho x (mem_without.mp hx).1

include G S hl hq oq

omit oq in
theorem clash_sound {H : Word → Prop} {s o : Nat} (h : Holds Z ws q H s o) {v : Word} (hv : v ∈ ws) (new : ¬ H v) {k : Nat} :
    ∀ {l : List Nat}, (∀ m ∈ l, m ∈ Z.xs) → ∀ {o : Nat}, o.testBit (Z.code q) = true →
      (clash s (l.map fun m => (bit (code Z (m :: drop m v)), pick Z (set Z) (sets Z k) (m :: drop m v))) o).testBit
        (Z.code q) = true
  | [], _, _, ho => ho
  | m :: l, hm, o, ho => by
    have sub := fun m h => hm m (List.mem_cons_of_mem _ h)
    have hm := hm m List.mem_cons_self
    have mv := ask_of G hl (S.nodup v hv) (S.over v hv) hm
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
        new (S.once hm (h.sub g hg) hv e (fun g' hg' => List.mem_singleton.mp hg' ▸ fun e' => ne (e'.trans e)) ▸ hg)
      have ho' : (Nat.land o (set Z (m :: without m v))).testBit (Z.code q) = true :=
        Reuse.land_bit.mpr ⟨ho, set_bit.mpr ⟨q, serves ▸ mem_inserts hq, rfl⟩⟩
      show (when% (Nat.beq (Nat.land o (set Z (m :: without m v))) 0) 0 _ : Nat).testBit _ = true
      rw [ne_zero ho']
      refine clash_sound h hv new sub ?_
      show (Nat.land o (pick Z (set Z) (Tree.build k (Z.words.map (set Z))) (m :: drop m v))).testBit _ = true
      rw [drop_eq, pick_eq G mv]
      exact ho'

/-- **A new word of the table leaves the absent list.** -/
theorem left_sound {H : Word → Prop} {s o o' : Nat} (h : Holds Z ws q H s o) (ho : o'.testBit (Z.code q) = true)
    {v : Word} (hv : v ∈ ws) (new : ¬ H v) {k : Nat} : (left s o' (entry Z k v)).testBit (Z.code q) = true := by
  have ho : (Nat.xor o' (Nat.land o' (entry Z k v).own)).testBit (Z.code q) = true := by
    refine xor_land ho ?_
    cases e : (entry Z k v).own.testBit (Z.code q) with
    | false => rfl
    | true =>
      have e := (bit_iff.mp e).trans code_eq
      exact (S.absent q List.mem_cons_self
        (code_inj G (word_of G hl hq oq) (Pairs.in_words G S hl hv) e ▸ hv)).elim
  show (when% (Nat.beq (Nat.land s (entry Z k v).mask) 0) _ (clash s (entry Z k v).asks _) : Nat).testBit _ = true
  cases Nat.beq (Nat.land s (entry Z k v).mask) 0 with
  | true => exact ho
  | false => exact clash_sound G S hl hq h hv new (fun _ h => h) ho

omit hq oq in
theorem Holds.add {H : Word → Prop} {s o o' : Nat} (h : Holds Z ws q H s o) {v : Word} (hv : v ∈ ws)
    (ho : o'.testBit (Z.code q) = true) {k : Nat} : Fits Z ws q (Nat.lor s (entry Z k v).mask) o' := by
  have mv := Pairs.in_words G S hl hv
  refine ⟨fun x => H x ∨ x = v, fun x hx => hx.elim (h.sub x) (· ▸ hv), fun m u hd => ?_, fun x hx => ?_, ho⟩
  · rw [lor_bit, h.served m u hd, mask_bit]
    constructor
    · rintro (⟨x, hx, e⟩ | e | ⟨m', hm', e⟩)
      · exact ⟨x, .inl hx, e⟩
      · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
      · obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (ask_of G hl (S.nodup v hv) (S.over v hv) hm') e)
        exact ⟨v, .inr rfl, rfl⟩
    · rintro ⟨x, hx | rfl, e⟩
      · exact .inl ⟨x, hx, e⟩
      · exact .inr (.inr ⟨m, (G.only _ hd).2.1 m List.mem_cons_self, by rw [e]⟩)
  · rw [lor_bit, h.known x hx, mask_bit]
    refine or_congr Iff.rfl ⟨fun e => ?_, fun e => .inl (by rw [e])⟩
    rcases e with e | ⟨m', hm', e⟩
    · exact code_inj G hx mv (Nat.add_left_cancel e)
    · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)
        (e ▸ code_lt G (ask_of G hl (S.nodup v hv) (S.over v hv) hm'))).elim

/-! ### The steps -/

omit G S hl hq oq in
theorem has_push {P : Nat → Nat → Prop} {s o : Nat} {st : Stack} (h : Stack.Has P st) :
    Stack.Has P (when% (Nat.beq o 0) st (.cons s o st)) := by
  cases Nat.beq o 0 with
  | true => exact h
  | false => exact .inr h

omit G S hl hq oq in
theorem has_new {s o b : Nat} {P : Nat → Nat → Prop} {st : Stack} (ho : o.testBit b = true) (h : P s o) :
    Stack.Has P (when% (Nat.beq o 0) st (.cons s o st)) := by
  rw [ne_zero ho]; exact .inl h

omit G S hl hq oq in
theorem branch_old {P : Nat → Nat → Prop} {s o : Nat} {st : Stack} (h : Stack.Has P st) : ∀ {es : List Entry},
    Stack.Has P (branch s o es st)
  | [] => h
  | _ :: _ => has_push (branch_old h)

theorem branch_new {H : Word → Prop} {s o : Nat} (h : Holds Z ws q H s o) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} {st : Stack} : ∀ {es : List Entry}, entry Z k v ∈ es → Stack.Has (Fits Z ws q) (branch s o es st)
  | e :: es, he => by
    rcases List.mem_cons.mp he with rfl | he
    · have L := left_sound G S hl hq oq h h.open_ hv new (k := k)
      exact has_new L (h.add G S hl hv L)
    · exact has_push (branch_new h hv new he)

theorem narrow_sound {H : Word → Prop} {s o : Nat} (h : Holds Z ws q H s o) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} {es : List Entry} (he : entry Z k v ∈ es) : (narrow s o es).testBit (Z.code q) = true :=
  union_bit.mpr ⟨_, he, left_sound G S hl hq oq h h.open_ hv new⟩

theorem keeps_sound {H : Word → Prop} {s o o' : Nat} (h : Holds Z ws q H s o) (ho : o'.testBit (Z.code q) = true)
    {v : Word} (hv : v ∈ ws) {k : Nat} : (keeps Z.size s o' (entry Z k v)).testBit (Z.code q) = true := by
  show (when% (Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0) _ _ : Nat).testBit _ = true
  cases c : Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0 with
  | false => exact ho
  | true =>
    refine left_sound G S hl hq oq h ho hv fun hv' => ?_
    refine land_zero.mp c _ ((h.known v (Pairs.in_words G S hl hv)).mpr hv') (shift_own.mpr ?_)
    rw [code_eq]

/-- **A list that two words of the table leave stays.** -/
theorem twice_sound {H : Word → Prop} {s o o' : Nat} (h : Holds Z ws q H s o) (ho : o'.testBit (Z.code q) = true) {k : Nat} :
    ∀ {l : List Word}, ((∃ v ∈ l, v ∈ ws) → (twice Z.size s o' (l.map (entry Z k))).1.testBit (Z.code q) = true) ∧
      ((∃ v ∈ l, ∃ w ∈ l, v ≠ w ∧ v ∈ ws ∧ w ∈ ws) →
        (twice Z.size s o' (l.map (entry Z k))).2.testBit (Z.code q) = true)
  | [] => ⟨fun ⟨_, h, _⟩ => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | x :: l => by
    have ih := twice_sound h ho (k := k) (l := l)
    have K {v : Word} (hv : v ∈ ws) := keeps_sound G S hl hq oq h ho hv (k := k)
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
theorem two_words {m : Nat} (hm : m ∈ Z.xs) {u : Word} (hu : u.Nodup) (ho : ∀ x ∈ u, x ∈ Z.xs ∧ x ≠ m) (e : without m q = u) :
    ∃ v ∈ u :: inserts m u, ∃ w ∈ u :: inserts m u, v ≠ w ∧ v ∈ ws ∧ w ∈ ws := by
  have two : serving m u ws = 2 := by
    rw [S.quota m hm u hu ho]
    unfold serving
    rw [List.filter_cons, ite_eq_left (decide_eq_true e)]; rfl
  unfold serving at two
  have hn := S.distinct.sublist (List.filter_sublist (p := fun v => decide (without m v = u)))
  have mem {v : Word} (h : v ∈ ws.filter fun v => decide (without m v = u)) : v ∈ u :: inserts m u ∧ v ∈ ws := by
    obtain ⟨hv, e⟩ := List.mem_filter.mp h
    exact ⟨of_decide_eq_true e ▸ mem_inserts (S.nodup v hv), hv⟩
  match f : ws.filter fun v => decide (without m v = u), two with
  | [v, w], _ =>
    rw [f] at hn mem
    have a := mem List.mem_cons_self
    have b := mem (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨v, a.1, w, b.1, fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self), a.2, b.2⟩

/-- What a known number says: its words can't all be in the table. -/
def Dead (Z : Setup) (ws : List Word) (b : Nat) : Prop :=
  (∀ v ∈ Z.words, b.testBit (Z.size + Z.code v) = true → v ∈ ws) → False

omit S hq oq in
theorem row_eq {k m : Nat} {u : Word} (hd : m :: u ∈ Z.words) :
    row Z k (m :: u) = ⟨bit (Z.code (m :: u)), set Z (m :: u), (u :: inserts m u).map (entry Z k)⟩ := by
  obtain ⟨hn, ho, _⟩ := G.only _ hd
  obtain ⟨hm, hu⟩ := List.nodup_cons.mp hn
  have each : ∀ v ∈ u :: inserts m u, v ∈ Z.words := fun v hv => by
    obtain ⟨h₁, h₂⟩ := of_inserts hm hu hv
    exact word_of G hl h₁ fun x hx => (h₂ x hx).elim (· ▸ ho m List.mem_cons_self) fun h => ho x (List.mem_cons_of_mem _ h)
  show Row.mk (bit (code Z (m :: u))) (pick Z (set Z) (Tree.build k (Z.words.map (set Z))) (m :: u))
    ((u :: ins m u).map (pick Z (entry Z k) (Tree.build k (Z.words.map (entry Z k))))) = _
  rw [code_eq, pick_eq G hd, ins_eq, List.map_congr_left fun v hv => pick_eq G (each v hv)]

/-- A step at a demand. -/
theorem step_sound {H : Word → Prop} {s o : Nat} (h : Holds Z ws q H s o) {k n : Nat} {r : Row}
    (hr : (rows Z k).get n = some r) :
    ((Nat.lor (Nat.xor o (Nat.land o r.set)) (twice Z.size s (Nat.land o r.set) r.words).2).testBit (Z.code q) = true) ∧
    (Nat.beq (Nat.land s r.one) 0 = true → (narrow s o r.words).testBit (Z.code q) = true ∧
      ∀ t, Stack.Has (Fits Z ws q) (branch s o r.words t)) := by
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
    show Fits Z ws q (Nat.lor s 0) _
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
        exact .inr ((twice_sound G S hl hq oq h (Reuse.land_bit.mpr ⟨h.open_, c⟩)).2 (two_words S hm hu hs e))
    · obtain ⟨v, hv, rfl⟩ := S.each hm hu hs
      have new : ¬ H v := fun c => land_zero.mp free _ ((h.served m _ hd).mpr ⟨v, c, rfl⟩) (bit_iff.mpr rfl)
      have he : entry Z k v ∈ (without m v :: inserts m (without m v)).map (entry Z k) :=
        List.mem_map_of_mem (mem_inserts (S.nodup v hv))
      exact ⟨narrow_sound G S hl hq oq h hv new he, fun t => branch_new G S hl hq oq h hv new he⟩

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {k : Nat} {known : Tree Nat} (hk : ∀ n b, known.get n = some b → Dead Z ws b) :
    ∀ {cs : List Nat} {st : Stack}, walk Z.size (rows Z k) known cs st = true → ¬ Stack.Has (Fits Z ws q) st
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

theorem load_sound {k : Nat} {go : Nat → Nat → Bool} (hg : ∀ s o, go s o = true → ¬ Fits Z ws q s o) :
    ∀ {l : List Nat} {s o : Nat}, (∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws) → load Z.size (entries Z k) go l s o = true →
      ¬ Fits Z ws q s o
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
        rintro ⟨H, F⟩
        have mw := hw v hv List.mem_cons_self
        have new : ¬ H v := fun hv' => land_zero.mp c _ ((F.known v hv).mpr hv') (shift_own.mpr (by rw [code_eq]))
        exact ih h (F.add G S hl mw (left_sound G S hl hq oq F F.open_ mw new))

omit G S hl hq oq in
/-- With any words, the program goes on with some state. -/
theorem load_ends {n : Nat} {es : Tree Entry} {go : Nat → Nat → Bool} : ∀ {l : List Nat} {s o : Nat},
    load n es go l s o = true → ∃ s o, go s o = true
  | [], s, o, h => ⟨s, o, h⟩
  | w :: l, s, o, h => by
    have ih {s o : Nat} := load_ends (n := n) (es := es) (go := go) (l := l) (s := s) (o := o)
    replace h : (Option.rec (motive := fun _ => Bool) (load n es go l s o) (fun e =>
      when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own n)) 0)
        (load n es go l (Nat.lor s e.mask) (left s o e)) (load n es go l s o)) (get es w) : Bool) = true := h
    cases e : get es w with
    | none => rw [e] at h; exact ih h
    | some x =>
      rw [e] at h
      replace h : (when% (Nat.beq (Nat.land s (Nat.shiftLeft x.own n)) 0) _ _ : Bool) = true := h
      cases c : Nat.beq (Nat.land s (Nat.shiftLeft x.own n)) 0 <;> (rw [c] at h; exact ih h)

theorem starts_sound {k : Nat} {known : Tree Nat} (hk : ∀ n b, known.get n = some b → Dead Z ws b) {cs : List Nat}
    {s o : Nat} (F : Fits Z ws q s o) : ∀ {starts : List (List Nat)} {st : Stack},
    (List.rec (motive := fun _ => Stack → Bool) (walk Z.size (rows Z k) known cs) (fun l _ next st =>
      load Z.size (entries Z k) (fun s o => next (.cons s o st)) l s o) starts st : Bool) = true →
    ¬ Stack.Has (Fits Z ws q) st ∧ ∀ l ∈ starts, ¬ ∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws
  | [], _, h => ⟨walk_sound G S hl hq oq hk h, nofun⟩
  | l :: starts, st, h => by
    have ih {s o : Nat} := starts_sound (k := k) (cs := cs) hk F (starts := starts) (st := .cons s o st)
    obtain ⟨s', o', h'⟩ := load_ends h
    refine ⟨fun hs => (ih h').1 (.inr hs), fun l' hl' hw => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact load_sound G S hl hq oq (fun _ _ h F => (ih h).1 (.inl F)) hw h F
    · exact (ih h').2 l' hl' hw

omit G S hl hq oq in
/-- **No table that lacks a list of the set `o` has the words `sure` and all of one of the starts.** -/
theorem refuted_sound (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {k o : Nat} {known : Tree Nat} {sure : List Nat}
    {starts : List (List Nat)} {cs : List Nat} (h : refuted Z k known o sure starts cs = true) {ws : List Word} {q : Word}
    (S : Lacks ws [q] Z.xs) (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ Z.xs) (ho : o.testBit (Z.code q) = true)
    (hk : ∀ n b, known.get n = some b → Dead Z ws b) (hs : ∀ v ∈ Z.words, Z.code v ∈ sure → v ∈ ws) :
    ∀ l ∈ starts, ¬ ∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws := fun l hl' hw =>
  load_sound G S hl hq oq (fun _ _ h F => (starts_sound G S hl hq oq hk F h).2 l hl' hw) hs h
    ⟨fun _ => False, nofun, fun m u _ => ⟨fun h => (by rw [Nat.zero_testBit] at h; cases h), fun ⟨_, h, _⟩ => h.elim⟩,
      fun v _ => ⟨fun h => (by rw [Nat.zero_testBit] at h; cases h), False.elim⟩, ho⟩

omit G S hl hq oq in
/-- So the bits of these words are a known set. -/
theorem dead_of {l : List Nat} {ws : List Word} (h : ¬ ∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws) : Dead Z ws (owns Z.size l) :=
  fun hb => h fun v hv hl => hb v hv (union_bit (f := fun w => bit (Nat.add Z.size w)) |>.mpr ⟨_, hl, bit_iff.mpr rfl⟩)

end

end Cleap.Trace.Obs.FieldsEnv.Open
