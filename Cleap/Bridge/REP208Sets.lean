import Cleap.Bridge.REP192Full

/-!
# Cleap.Bridge.REP208Sets: a search for two absent lists that are known up to a set (step REP208)

doc/trace/REP208.md; results in doc/reports/REPORT-REP208.md. A table lacks a list of `P` and one of `Q`, and it has some given words. Step
REP192's search (`Full`) needs both lists, and here there can be 120 or 720 orders for each.

* A state has some words of the table, as three numbers with a bit for each demand: whether one, two or three of these words serve it.
  So the same words do for all lists.
* A demand takes one word, and one more for each absent list that serves it. `reached` tells where a state has that many, if the lists
  serve the demands of `a` and of `b`. With the demands that *some* list of each set serves, such a demand is full: it takes no other word.
  With those that *all* lists of a set serve, a demand that isn't reached has another word.
* **`Plan`**: how to go on. `go` searches with the sets as they are, and `left` and `right` cut a set in two.

**`ends_sound`**: if a plan ends well, there is no such table for any two lists of the sets.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Sets

open Absent (Word)
open Reuse (Setup lor_bit land_bit land_zero mem_inserts code_lt code_inj)
open Several (forced forced_eq)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The search -/

/-- The bits of some of the numbers, and those of all of them. -/
noncomputable def some_ (l : List Nat) : Nat := List.rec 0 (fun x _ s => Nat.lor x s) l
noncomputable def all_ (top : Nat) (l : List Nat) : Nat := List.rec top (fun x _ s => Nat.land x s) l

/-- The demands that one word serves enough, or two, or three. And the words that are absent. -/
structure Sides where
  one : Nat
  two : Nat
  three : Nat
  shut : Nat

/-- The sides, if the lists serve the demands `a` and `b`. -/
noncomputable def sides (top a b shut : Nat) : Sides := ⟨Nat.xor top (Nat.lor a b), Nat.xor a b, Nat.land a b, shut⟩

/-- Where the words of a state are enough. -/
noncomputable def reached (s : Sides) (x y z : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land x s.one) (Nat.land y s.two)) (Nat.lor (Nat.land z s.three) s.shut)

/-- Where the words of a state are too many. Only a demand that both sets serve can have too many without a sign here. -/
noncomputable def past (s : Sides) (x y z : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land y s.one) (Nat.land z s.two)) (Nat.land x s.shut)

/-- One state for each mask of a word that can be new. -/
noncomputable def branch (x y z : Nat) (es : List Nat) (t : Full.Stack) (full : Nat) : Full.Stack :=
  List.rec t (fun e _ t => when% (Nat.beq (Nat.land full e) 0)
    (.cons (Nat.lor x e) (Nat.lor y (Nat.land x e)) (Nat.lor z (Nat.land y e)) t) t) es

/-- **The search.** It ends well if no state is left. -/
noncomputable def walk (rows : Nat → List Nat) (up low : Sides) (cs : List Nat) : Full.Stack → Bool :=
  List.rec (motive := fun _ => Full.Stack → Bool) (fun st => Full.Stack.rec true (fun _ _ _ _ _ => false) st)
    (fun c _ next st => Full.Stack.rec (motive := fun _ => Bool) false (fun x y z t _ =>
      when% (Nat.beq (Nat.land (reached low x y z) (bit c)) 0) (next (forced (branch x y z (rows c) t) (reached up x y z))) false) st) cs

/-- How to go on: with the demands of a certificate, or with the first `n` lists of a set and then with the others. -/
inductive Plan where
  | go : List Nat → Plan
  | left : Nat → Plan → Plan → Plan
  | right : Nat → Plan → Plan → Plan

/-- Whether a plan ends well, for the masks of the lists of both sets. -/
noncomputable def Plan.ends (Z : Setup) (rows : Nat → List Nat) (x y z : Nat) : Plan → List Nat → List Nat → Bool
  | .go cs, ps, qs => (fun top low =>
      (fun a b => (fun up => when% (Nat.beq (Nat.land (past up x y z) top) 0)
          (walk rows up (sides top (Nat.land a low) (Nat.land b low) 0) cs (.cons x y z .nil)) true)
        (sides top (Nat.land (some_ ps) low) (Nat.land (some_ qs) low) (Nat.xor (Nat.lor a b) (Nat.land (Nat.lor a b) low))))
        (all_ top ps) (all_ top qs))
      (Full.ones (Nat.add Z.size Z.size)) (Full.ones Z.size)
  | .left n a b, ps, qs => a.ends Z rows x y z (ps.take n) qs && b.ends Z rows x y z (ps.drop n) qs
  | .right n a b, ps, qs => a.ends Z rows x y z ps (qs.take n) && b.ends Z rows x y z ps (qs.drop n)

/-- The state with the words of some numbers, each once. -/
noncomputable def start (Z : Setup) (masks : Nat → Nat) (ns : List Nat) (next : Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Bool :=
  List.rec next (fun n _ go x y z => when% (Nat.beq (Nat.land x (bit (Nat.add Z.size n))) 0)
    ((fun e => go (Nat.lor x e) (Nat.lor y (Nat.land x e)) (Nat.lor z (Nat.land y e))) (masks n)) (go x y z)) ns

/-- First the numbers of the list, then the rest: so the kernel works them out only once. -/
noncomputable def gather (l : List Nat) : (List Nat → Bool) → Bool :=
  List.rec (fun k => k []) (fun x _ go k => go fun t => forced (fun x => k (x :: t)) x) l

theorem gather_eq : ∀ {l : List Nat} {k : List Nat → Bool}, gather l k = k l
  | [], _ => rfl
  | x :: l, k => by
    show gather l (fun t => forced (fun x => k (x :: t)) x) = _
    rw [gather_eq, forced_eq]

/-! ## Bits -/

theorem some_bit {l : List Nat} {i : Nat} : (some_ l).testBit i = true ↔ ∃ x ∈ l, x.testBit i = true := union_bit (f := id)

theorem all_bit {top i : Nat} : ∀ {l : List Nat}, (all_ top l).testBit i = true → ∀ x ∈ l, x.testBit i = true
  | [], _ => List.forall_mem_nil _
  | y :: l, h => by
    have h := land_bit.mp (show (Nat.land y (all_ top l)).testBit i = true from h)
    exact List.forall_mem_cons.mpr ⟨h.1, all_bit h.2⟩

/-- How many of two bits are set. -/
def count (p q : Bool) : Nat := p.toNat + q.toNat

theorem reached_bit {top a b shut x y z i : Nat} (ht : top.testBit i = true) : (reached (sides top a b shut) x y z).testBit i = true ↔
    (match count (a.testBit i) (b.testBit i) with | 0 => x.testBit i | 1 => y.testBit i | _ => z.testBit i) = true ∨ shut.testBit i = true := by
  have e₁ (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
  have e₂ (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
  have e₃ (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
  unfold reached sides
  rw [e₂, e₂, e₂, e₃, e₃, e₃, e₁, e₁, e₂, e₃, ht]
  cases a.testBit i <;> cases b.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases shut.testBit i <;> decide

theorem past_bit {top a b shut x y z i : Nat} (ht : top.testBit i = true) : (past (sides top a b shut) x y z).testBit i = true ↔
    (match count (a.testBit i) (b.testBit i) with | 0 => y.testBit i | 1 => z.testBit i | _ => false) = true ∨
      (x.testBit i = true ∧ shut.testBit i = true) := by
  have e₁ (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
  have e₂ (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
  have e₃ (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
  unfold past sides
  rw [e₂, e₂, e₃, e₃, e₃, e₁, e₁, e₂, ht]
  cases a.testBit i <;> cases b.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases shut.testBit i <;> decide

/-! ## The search loses no table -/

/-- What a state says: it has some words of the table, and its numbers count them. -/
def Fits (Z : Setup) (ws : List Word) (x y z : Nat) : Prop :=
  ∃ H : List Word, H.Nodup ∧ (∀ v ∈ H, v ∈ ws) ∧ ∀ b < Z.size + Z.size, (x.testBit b = true ↔ 1 ≤ Full.load Z b H) ∧
    (y.testBit b = true ↔ 2 ≤ Full.load Z b H) ∧ (z.testBit b = true ↔ 3 ≤ Full.load Z b H)

theorem branch_old {P : Nat → Nat → Nat → Prop} {x y z full : Nat} {t : Full.Stack} (h : t.Has P) : ∀ {es : List Nat}, (branch x y z es t full).Has P
  | [] => h
  | e :: es => by
    show Full.Stack.Has P (when% (Nat.beq (Nat.land full e) 0) (.cons _ _ _ (branch x y z es t full)) (branch x y z es t full))
    cases Nat.beq (Nat.land full e) 0 with
    | true => exact .inr (branch_old h)
    | false => exact branch_old h

theorem branch_new {P : Nat → Nat → Nat → Prop} {x y z full e : Nat} {t : Full.Stack} (free : Nat.beq (Nat.land full e) 0 = true)
    (h : P (Nat.lor x e) (Nat.lor y (Nat.land x e)) (Nat.lor z (Nat.land y e))) : ∀ {es : List Nat}, e ∈ es → (branch x y z es t full).Has P
  | e' :: es, he => by
    show Full.Stack.Has P (when% (Nat.beq (Nat.land full e') 0) (.cons _ _ _ (branch x y z es t full)) (branch x y z es t full))
    rcases List.mem_cons.mp he with rfl | he
    · rw [free]; exact .inl h
    · cases Nat.beq (Nat.land full e') 0 with
      | true => exact .inr (branch_new free h he)
      | false => exact branch_new free h he

/-- One more word. -/
theorem more {Z : Setup} {ws : List Word} {x y z : Nat} {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws)
    (hb : ∀ b < Z.size + Z.size, (x.testBit b = true ↔ 1 ≤ Full.load Z b H) ∧ (y.testBit b = true ↔ 2 ≤ Full.load Z b H) ∧
      (z.testBit b = true ↔ 3 ≤ Full.load Z b H)) {v : Word} (hv : v ∈ ws) (new : v ∉ H) :
    Fits Z ws (Nat.lor x (Full.mask Z v)) (Nat.lor y (Nat.land x (Full.mask Z v))) (Nat.lor z (Nat.land y (Full.mask Z v))) := by
  refine ⟨v :: H, List.nodup_cons.mpr ⟨new, hn⟩, List.forall_mem_cons.mpr ⟨hv, hs⟩, fun b hb' => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hb b hb'
  rw [lor_bit, lor_bit, lor_bit, land_bit, land_bit, h₁, h₂, h₃, Full.load_cons]
  cases e : (Full.mask Z v).testBit b with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, Nat.zero_add]
    exact ⟨⟨fun h => h.elim id fun h => (Bool.false_ne_true h).elim, .inl⟩, ⟨fun h => h.elim id fun h => (Bool.false_ne_true h.2).elim, .inl⟩,
      ⟨fun h => h.elim id fun h => (Bool.false_ne_true h.2).elim, .inl⟩⟩
  | true =>
    rw [ite_eq_left rfl]
    refine ⟨⟨fun _ => by omega, fun _ => .inr rfl⟩, ⟨fun h => ?_, fun h => .inr ⟨by omega, rfl⟩⟩, ⟨fun h => ?_, fun h => .inr ⟨by omega, rfl⟩⟩⟩
    · exact h.elim (fun h => by omega) fun h => by have h := h.1; omega
    · exact h.elim (fun h => by omega) fun h => by have h := h.1; omega

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {ws : List Word} {p q : Word} (S : Lacks ws [p, q] Z.xs)
  (hg : ∀ g ∈ [p, q], g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

theorem load_two {b : Nat} : Full.load Z b [p, q] = count ((Full.mask Z p).testBit b) ((Full.mask Z q).testBit b) := by
  have e : Full.load Z b [p, q] = (if (Full.mask Z p).testBit b = true then 1 else 0) + ((if (Full.mask Z q).testBit b = true then 1 else 0) + 0) := by
    rw [Full.load_cons, Full.load_cons]; rfl
  rw [e]
  cases (Full.mask Z p).testBit b <;> cases (Full.mask Z q).testBit b <;> rfl

/-- What the sides must say of the two lists, if a full demand has no room. -/
structure Above (Z : Setup) (p q : Word) (a₀ b₀ shut₀ : Nat) : Prop where
  a : ∀ i < Z.size, (Full.mask Z p).testBit i = true → a₀.testBit i = true
  b : ∀ i < Z.size, (Full.mask Z q).testBit i = true → b₀.testBit i = true
  low : ∀ i, a₀.testBit i = true ∨ b₀.testBit i = true → i < Z.size
  shut : ∀ i, shut₀.testBit i = true → ¬ i < Z.size ∧ ((Full.mask Z p).testBit i = true ∨ (Full.mask Z q).testBit i = true)

/-- And if a demand that isn't reached has another word. -/
structure Below (Z : Setup) (p q : Word) (a b : Nat) : Prop where
  a : ∀ i < Z.size, a.testBit i = true → (Full.mask Z p).testBit i = true
  b : ∀ i < Z.size, b.testBit i = true → (Full.mask Z q).testBit i = true

include G hl hg S

/-- **A new word of the table is never refused.** -/
theorem free {x y z a b shut : Nat} (U : Above Z p q a b shut) {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws)
    (hb : ∀ b < Z.size + Z.size, (x.testBit b = true ↔ 1 ≤ Full.load Z b H) ∧ (y.testBit b = true ↔ 2 ≤ Full.load Z b H) ∧
      (z.testBit b = true ↔ 3 ≤ Full.load Z b H)) {v : Word} (hv : v ∈ ws) (new : v ∉ H) :
    Nat.beq (Nat.land (reached (sides (Full.ones (Nat.add Z.size Z.size)) a b shut) x y z) (Full.mask Z v)) 0 = true := by
  refine land_zero.mpr fun i h₁ h₂ => ?_
  have lt := (Full.mask_lt G (Pairs.in_words G S hl hv) (fun m hm => ask_of G hl (S.nodup v hv) (S.over v hv) hm) h₂).1
  have le := Full.most G hl S hg (List.nodup_cons.mpr ⟨new, hn⟩) (List.forall_mem_cons.mpr ⟨hv, hs⟩) List.mem_cons_self h₂
  rw [Full.load_cons, ite_eq_left h₂] at le
  unfold Full.room at le
  rw [load_two] at le
  obtain ⟨e₁, e₂, e₃⟩ := hb i lt
  have h := (reached_bit (Full.ones_bit.trans (decide_eq_true lt))).mp h₁
  by_cases c : i < Z.size
  · rw [ite_eq_left c] at le
    rcases h with h | h
    · have ua := U.a i c
      have ub := U.b i c
      revert h ua ub le
      cases (Full.mask Z p).testBit i <;> cases (Full.mask Z q).testBit i <;> cases a.testBit i <;> cases b.testBit i <;> intro le h ua ub <;>
        first
        | exact absurd (ua rfl) Bool.false_ne_true
        | exact absurd (ub rfl) Bool.false_ne_true
        | (have h := e₁.mp h; have le : 1 + _ ≤ 1 + 0 := le; omega)
        | (have h := e₂.mp h; have le : 1 + _ ≤ 1 + 0 := le; omega)
        | (have h := e₂.mp h; have le : 1 + _ ≤ 1 + 1 := le; omega)
        | (have h := e₃.mp h; have le : 1 + _ ≤ 1 + 0 := le; omega)
        | (have h := e₃.mp h; have le : 1 + _ ≤ 1 + 1 := le; omega)
        | (have h := e₃.mp h; have le : 1 + _ ≤ 1 + 2 := le; omega)
    · exact (U.shut i h).1 c
  · rw [ite_eq_right c] at le
    rcases h with h | h
    · have na : a.testBit i = false := Bool.eq_false_iff.mpr fun h => c (U.low i (.inl h))
      have nb : b.testBit i = false := Bool.eq_false_iff.mpr fun h => c (U.low i (.inr h))
      rw [na, nb] at h
      exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.add_le_add_left (e₁.mp h) 1) (Nat.le_trans le (Nat.sub_le ..)))
    · have : 1 ≤ count ((Full.mask Z p).testBit i) ((Full.mask Z q).testBit i) := by
        rcases (U.shut i h).2 with h | h <;> rw [h]
        · exact Nat.le_add_right ..
        · exact Nat.le_add_left ..
      exact Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_trans le (Nat.sub_le_sub_left this 1)))

/-- **A table never has too many words.** -/
theorem not_past {x y z a b shut : Nat} (U : Above Z p q a b shut) (h : Fits Z ws x y z) :
    Nat.beq (Nat.land (past (sides (Full.ones (Nat.add Z.size Z.size)) a b shut) x y z) (Full.ones (Nat.add Z.size Z.size))) 0 = true := by
  obtain ⟨H, hn, hs, hb⟩ := h
  refine land_zero.mpr fun i h₁ h₂ => ?_
  have lt : i < Z.size + Z.size := of_decide_eq_true (Full.ones_bit.symm.trans h₂)
  obtain ⟨e₁, e₂, e₃⟩ := hb i lt
  have le (h : 1 ≤ Full.load Z i H) : Full.load Z i H ≤ Full.room Z p q i := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos h
    obtain ⟨hv, b⟩ := List.mem_filter.mp hv
    exact Full.most G hl S hg hn hs hv b
  unfold Full.room at le
  rw [load_two] at le
  have h := (past_bit h₂).mp h₁
  by_cases c : i < Z.size
  · rw [ite_eq_left c] at le
    rcases h with h | h
    · have ua := U.a i c
      have ub := U.b i c
      revert h ua ub le
      cases (Full.mask Z p).testBit i <;> cases (Full.mask Z q).testBit i <;> cases a.testBit i <;> cases b.testBit i <;> intro le h ua ub <;>
        first
        | exact absurd (ua rfl) Bool.false_ne_true
        | exact absurd (ub rfl) Bool.false_ne_true
        | exact absurd h Bool.false_ne_true
        | (have h := e₂.mp h; have le : _ ≤ 1 + 0 := le (Nat.le_of_succ_le h); omega)
        | (have h := e₃.mp h; have le : _ ≤ 1 + 0 := le (Nat.le_trans (by decide) h); omega)
        | (have h := e₃.mp h; have le : _ ≤ 1 + 1 := le (Nat.le_trans (by decide) h); omega)
    · exact (U.shut i h.2).1 c
  · rw [ite_eq_right c] at le
    rcases h with h | h
    · have na : a.testBit i = false := Bool.eq_false_iff.mpr fun h => c (U.low i (.inl h))
      have nb : b.testBit i = false := Bool.eq_false_iff.mpr fun h => c (U.low i (.inr h))
      rw [na, nb] at h
      have h := e₂.mp h
      have := le (Nat.le_of_succ_le h)
      omega
    · have : 1 ≤ count ((Full.mask Z p).testBit i) ((Full.mask Z q).testBit i) := by
        rcases (U.shut i h.2).2 with h | h <;> rw [h]
        · exact Nat.le_add_right ..
        · exact Nat.le_add_left ..
      have h := e₁.mp h.1
      have := le h
      omega

include at_

/-- **A step loses no table.** -/
theorem step_sound {x y z a b shut a' b' c : Nat} (U : Above Z p q a b shut) (D : Below Z p q a' b') (h : Fits Z ws x y z)
    (open_ : Nat.beq (Nat.land (reached (sides (Full.ones (Nat.add Z.size Z.size)) a' b' 0) x y z) (bit c)) 0 = true) (t : Full.Stack) :
    (branch x y z (forced (Full.row Z word) c) t (reached (sides (Full.ones (Nat.add Z.size Z.size)) a b shut) x y z)).Has (Fits Z ws) := by
  obtain ⟨H, hn, hs, hb⟩ := h
  rw [forced_eq]
  have same_ : (branch x y z [0] t (reached (sides (Full.ones (Nat.add Z.size Z.size)) a b shut) x y z)).Has (Fits Z ws) := by
    refine branch_new (e := 0) (by rw [show Nat.land _ 0 = 0 from Nat.and_zero _]; rfl) ?_ List.mem_cons_self
    rw [show Nat.land x 0 = 0 from Nat.and_zero x, show Nat.land y 0 = 0 from Nat.and_zero y, show Nat.lor x 0 = x from Nat.or_zero x,
      show Nat.lor y 0 = y from Nat.or_zero y, show Nat.lor z 0 = z from Nat.or_zero z]
    exact ⟨H, hn, hs, hb⟩
  unfold Full.row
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
      show (branch x y z ((u :: ins m u).map _) t _).Has _
      obtain ⟨n, o, _⟩ := G.only _ hd
      obtain ⟨hmu, hu⟩ := List.nodup_cons.mp n
      have less : Full.load Z c H < Full.room Z p q c := by
        have no : ¬ (reached (sides (Full.ones (Nat.add Z.size Z.size)) a' b' 0) x y z).testBit c = true := fun h =>
          land_zero.mp open_ c h (bit_iff.mpr rfl)
        rw [reached_bit (Full.ones_bit.trans (decide_eq_true (show c < Nat.add Z.size Z.size from Nat.lt_add_right _ lt)))] at no
        have no := fun h => no (.inl h)
        obtain ⟨e₁, e₂, e₃⟩ := hb c (by omega)
        unfold Full.room
        rw [ite_eq_left lt, load_two]
        have da := D.a c lt
        have db := D.b c lt
        revert no da db
        cases (Full.mask Z p).testBit c <;> cases (Full.mask Z q).testBit c <;> cases a'.testBit c <;> cases b'.testBit c <;> intro no da db <;>
          first
          | exact absurd (da rfl) Bool.false_ne_true
          | exact absurd (db rfl) Bool.false_ne_true
          | exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun h => no (e₁.mpr h)) (by decide)
          | exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun h => no (e₁.mpr h)) (by decide)
          | exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun h => no (e₁.mpr h)) (by decide)
          | exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun h => no (e₂.mpr h)) (by decide)
          | exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun h => no (e₂.mpr h)) (by decide)
          | exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun h => no (e₃.mpr h)) (by decide)
      unfold Full.room at less
      rw [ite_eq_left lt, ← hc, Full.load_serving G hl S hg hd fun v h => .inl (hs v h), Full.load_serving G hl S hg hd fun v h => .inr h,
        ← S.quota m (o m List.mem_cons_self) u hu fun x hx => ⟨o x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩] at less
      have ex : ∃ v ∈ ws, without m v = u ∧ v ∉ H := by
        refine Decidable.byContradiction fun no => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le less ?_)
        refine length_le_of_nodup (S.distinct.sublist List.filter_sublist) fun v hv => ?_
        obtain ⟨hv, e⟩ := List.mem_filter.mp hv
        exact List.mem_filter.mpr ⟨Decidable.byContradiction fun new => no ⟨v, hv, of_decide_eq_true e, new⟩, e⟩
      obtain ⟨v, hv, e, new⟩ := ex
      refine branch_new (free G hl S hg U hn hs hb hv new) (more hn hs hb hv new) (List.mem_map.mpr ⟨v, ?_, ?_⟩)
      · rw [ins_eq]; exact e ▸ mem_inserts (S.nodup v hv)
      · show forced (fun n => Full.mask Z (word n)) (code Z v) = _
        rw [code_eq]; exact Full.kept G at_ (Pairs.in_words G S hl hv)

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {a b shut a' b' : Nat} (U : Above Z p q a b shut) (D : Below Z p q a' b') : ∀ {cs : List Nat} {st : Full.Stack},
    walk (forced (Full.row Z word)) (sides (Full.ones (Nat.add Z.size Z.size)) a b shut) (sides (Full.ones (Nat.add Z.size Z.size)) a' b' 0) cs st = true →
      ¬ st.Has (Fits Z ws)
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons x y z t, h => by
    replace h : (when% (Nat.beq (Nat.land (reached (sides (Full.ones (Nat.add Z.size Z.size)) a' b' 0) x y z) (bit c)) 0)
      (walk (forced (Full.row Z word)) _ _ cs (forced (branch x y z (forced (Full.row Z word) c) t) (reached _ x y z))) false : Bool) = true := h
    cases e : Nat.beq (Nat.land (reached (sides (Full.ones (Nat.add Z.size Z.size)) a' b' 0) x y z) (bit c)) 0 with
    | false => rw [e] at h; cases h
    | true =>
      rw [e, forced_eq] at h
      rintro (hs | hs)
      · exact walk_sound U D h (step_sound G hl S hg at_ U D hs e t)
      · exact walk_sound U D h (branch_old hs)

/-- **If a plan ends well, no state says something true**, for lists of both sets. -/
theorem ends_state {x y z : Nat} (F : Fits Z ws x y z) : ∀ {t : Plan} {ps qs : List Nat}, Full.mask Z p ∈ ps → Full.mask Z q ∈ qs →
    t.ends Z (forced (Full.row Z word)) x y z ps qs ≠ true
  | .go cs, ps, qs, hp, hq, h => by
    have low {i a : Nat} (h : (Nat.land a (Full.ones Z.size)).testBit i = true) : a.testBit i = true ∧ i < Z.size :=
      have h := land_bit.mp h; ⟨h.1, of_decide_eq_true (Full.ones_bit.symm.trans h.2)⟩
    have put {i a : Nat} (h : a.testBit i = true) (c : i < Z.size) : (Nat.land a (Full.ones Z.size)).testBit i = true :=
      land_bit.mpr ⟨h, Full.ones_bit.trans (decide_eq_true c)⟩
    have U : Above Z p q (Nat.land (some_ ps) (Full.ones Z.size)) (Nat.land (some_ qs) (Full.ones Z.size))
        (Nat.xor (Nat.lor (all_ (Full.ones (Nat.add Z.size Z.size)) ps) (all_ (Full.ones (Nat.add Z.size Z.size)) qs))
          (Nat.land (Nat.lor (all_ (Full.ones (Nat.add Z.size Z.size)) ps) (all_ (Full.ones (Nat.add Z.size Z.size)) qs)) (Full.ones Z.size))) := by
      refine ⟨fun i c h => put (some_bit.mpr ⟨_, hp, h⟩) c, fun i c h => put (some_bit.mpr ⟨_, hq, h⟩) c,
        fun i h => h.elim (fun h => (low h).2) fun h => (low h).2, fun i h => ?_⟩
      have h : (Nat.lor _ _ ^^^ Nat.land _ _).testBit i = true := h
      rw [Nat.testBit_xor] at h
      cases e : (Nat.land (Nat.lor (all_ (Full.ones (Nat.add Z.size Z.size)) ps) (all_ (Full.ones (Nat.add Z.size Z.size)) qs)) (Full.ones Z.size)).testBit i with
      | true =>
        rw [e, (low e).1] at h
        cases h
      | false =>
        rw [e, Bool.xor_false] at h
        exact ⟨fun c => Bool.false_ne_true (e.symm.trans (put h c)), (lor_bit.mp h).imp (fun h => all_bit h _ hp) fun h => all_bit h _ hq⟩
    have h : (when% (Nat.beq (Nat.land (past _ x y z) _) 0) (walk _ _ _ cs (.cons x y z .nil)) true : Bool) = true := h
    rw [not_past G hl S hg U F] at h
    exact walk_sound G hl S hg at_ U ⟨fun i _ h => all_bit (low h).1 _ hp, fun i _ h => all_bit (low h).1 _ hq⟩ h (.inl F)
  | .left n a b, ps, qs, hp, hq, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp ((List.take_append_drop n ps).symm ▸ hp) with hp | hp
    · exact ends_state F hp hq h₁
    · exact ends_state F hp hq h₂
  | .right n a b, ps, qs, hp, hq, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp ((List.take_append_drop n qs).symm ▸ hq) with hq | hq
    · exact ends_state F hp hq h₁
    · exact ends_state F hp hq h₂

omit S hl hg in
/-- The words of the start are words of the table. -/
theorem start_sound {next : Nat → Nat → Nat → Bool} (S : Lacks ws [p, q] Z.xs) (hl : Z.xs.length ≤ Z.long)
    (h : ∀ x y z, Fits Z ws x y z → next x y z ≠ true) : ∀ {ns : List Nat} {x y z : Nat}, (∀ n ∈ ns, n < Z.size ∧ word n ∈ ws) → Fits Z ws x y z →
      start Z (forced fun n => Full.mask Z (word n)) ns next x y z ≠ true
  | [], x, y, z, _, F => h x y z F
  | n :: ns, x, y, z, hn, F => by
    obtain ⟨⟨lt, hv⟩, hn⟩ := List.forall_mem_cons.mp hn
    show (when% (Nat.beq (Nat.land x (bit (Nat.add Z.size n))) 0) (start Z _ ns next _ _ _) (start Z _ ns next x y z) : Bool) ≠ true
    cases e : Nat.beq (Nat.land x (bit (Nat.add Z.size n))) 0 with
    | false => exact start_sound S hl h hn F
    | true =>
      obtain ⟨H, hd, hs, hb⟩ := F
      refine start_sound S hl h hn ?_
      rw [forced_eq]
      refine more hd hs hb hv fun m => ?_
      have b : (Full.mask Z (word n)).testBit (Z.size + n) = true := by
        refine mask_bit.mpr (.inl ?_)
        rw [Learn.code_at G (at_ n lt)]
      refine land_zero.mp e (Z.size + n) ((hb _ (by omega)).1.mpr ?_) (bit_iff.mpr rfl)
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨m, b⟩))

end

/-- **The whole check**, from the numbers of the words that the table has: no table lacks a list of `P` and one of `Q`. -/
noncomputable def refutes (Z : Setup) (word : Nat → Word) (P Q : List Word) (ns : List Nat) (t : Plan) : Bool :=
  gather (P.map (Full.mask Z)) fun ps => gather (Q.map (Full.mask Z)) fun qs =>
    start Z (forced fun n => Full.mask Z (word n)) ns (fun x y z => t.ends Z (forced (Full.row Z word)) x y z ps qs) 0 0 0

theorem refutes_sound {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))
    {P Q : List Word} (hP : ∀ p ∈ P, p.Nodup ∧ ∀ x ∈ p, x ∈ Z.xs) (hQ : ∀ q ∈ Q, q.Nodup ∧ ∀ x ∈ q, x ∈ Z.xs) {ns : List Nat} {t : Plan}
    (h : refutes Z word P Q ns t = true) {ws : List Word} {p q : Word} (hp : p ∈ P) (hq : q ∈ Q) (S : Lacks ws [p, q] Z.xs)
    (hn : ∀ n ∈ ns, n < Z.size ∧ word n ∈ ws) : False := by
  unfold refutes at h
  rw [gather_eq, gather_eq] at h
  exact start_sound G at_ S hl (fun _ _ _ F => ends_state G hl S (List.forall_mem_cons.mpr ⟨hP p hp, List.forall_mem_singleton.mpr (hQ q hq)⟩) at_ F
    (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)) hn
    ⟨[], .nil, List.forall_mem_nil _, fun b _ => by
      rw [Nat.zero_testBit]
      exact ⟨⟨nofun, fun h => absurd h (Nat.not_succ_le_zero _)⟩, ⟨nofun, fun h => absurd h (Nat.not_succ_le_zero _)⟩,
        ⟨nofun, fun h => absurd h (Nat.not_succ_le_zero _)⟩⟩⟩ h

end Cleap.Trace.Obs.FieldsEnv.Open.Sets
