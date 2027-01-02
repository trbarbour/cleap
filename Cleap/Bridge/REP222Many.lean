import Cleap.Bridge.REP203Full
import Cleap.Bridge.REP208Sets

/-!
# Cleap.Bridge.REP222Many: a search for any number of absent lists that are known up to a set (step REP222)

doc/trace/REP222.md; results in doc/reports/REPORT-REP222.md. Step REP208's search is for two absent lists, each from a set. This is the same
search for any number of them, as they are left without a field that three or four lists lack.

* A demand takes one word, and one more for each absent list that serves it. A state counts up to three words for each demand. So
  **`tell`** has the demands that one, two or three words serve enough, and says nothing where more lists may serve a demand.
* **`Above`** and **`Below`** are all that the search needs of such numbers. Nothing in the search itself depends on how many lists there are.
* **`Plan`**: search with the sets as they are, or cut a set in two.

**`refutes_sound`**: if a plan ends well, no table lacks a list of each set and has the given words.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many

open Absent (Word)
open Reuse (Setup lor_bit land_bit land_zero mem_inserts)
open Several (forced forced_eq)
open Full.Any (room)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The search -/

/-- The bits that at least one, two and three of the numbers have, for the rest of a computation. -/
noncomputable def tally {β : Type} (k : Nat → Nat → Nat → β) (ms : List Nat) : Nat → Nat → Nat → β :=
  List.rec k (fun m _ next o t h => next (Nat.lor o m) (Nat.lor t (Nat.land o m)) (Nat.lor h (Nat.land t m))) ms

/-- **Which demands one, two and three words serve enough**, if `o`, `t` and `h` have those that one, two and three lists serve. -/
noncomputable def tell (top shut o t h : Nat) : Sides := ⟨Nat.xor top o, Nat.xor o t, Nat.xor t h, shut⟩

/-- How to go on: with the demands of a certificate, or with the first `n` lists of a set and then with the others. -/
inductive Plan where
  | go : List Nat → Plan
  | cut : Nat → Nat → Plan → Plan → Plan

/-- One of the sets in another form. -/
def change (f : List Nat → List Nat) : Nat → List (List Nat) → List (List Nat)
  | _, [] => []
  | 0, s :: ss => f s :: ss
  | j + 1, s :: ss => s :: change f j ss

/-- Whether a plan ends well, for the masks of the lists of all sets. -/
noncomputable def Plan.ends (Z : Setup) (rows : Nat → List Nat) (x y z : Nat) : Plan → List (List Nat) → Bool
  | .go cs, ss => (fun top low => (fun sure =>
      tally (fun o t h => (fun up => when% (Nat.beq (Nat.land (past up x y z) top) 0)
          (tally (fun o t _ => walk rows up (tell top 0 o t 0) cs (.cons x y z .nil)) (sure.map (Nat.land low)) 0 0 0) true)
        (tell top (Nat.xor (some_ sure) (Nat.land (some_ sure) low)) o t h))
      (ss.map fun s => Nat.land low (some_ s)) 0 0 0) (ss.map (all_ top)))
      (Full.ones (Nat.add Z.size Z.size)) (Full.ones Z.size)
  | .cut j n a b, ss => a.ends Z rows x y z (change (List.take n) j ss) && b.ends Z rows x y z (change (List.drop n) j ss)

/-! ## What the numbers count -/

/-- How many of the numbers have the bit. -/
def many (i : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => many i ms + if m.testBit i = true then 1 else 0

theorem tally_sound {β : Type} {k : Nat → Nat → Nat → β} {P : β → Prop} : ∀ {ms : List Nat} {o t h : Nat} {n : Nat → Nat},
    (∀ b, (o.testBit b = true ↔ 1 ≤ n b) ∧ (t.testBit b = true ↔ 2 ≤ n b) ∧ (h.testBit b = true ↔ 3 ≤ n b)) → P (tally k ms o t h) →
    ∃ o t h, P (k o t h) ∧ ∀ b, (o.testBit b = true ↔ 1 ≤ n b + many b ms) ∧
      (t.testBit b = true ↔ 2 ≤ n b + many b ms) ∧ (h.testBit b = true ↔ 3 ≤ n b + many b ms)
  | [], o, t, h, _, c, e => ⟨o, t, h, e, c⟩
  | m :: ms, o, t, h, n, c, e => by
    have step : ∀ b, ((Nat.lor o m).testBit b = true ↔ 1 ≤ n b + if m.testBit b = true then 1 else 0) ∧
        ((Nat.lor t (Nat.land o m)).testBit b = true ↔ 2 ≤ n b + if m.testBit b = true then 1 else 0) ∧
        ((Nat.lor h (Nat.land t m)).testBit b = true ↔ 3 ≤ n b + if m.testBit b = true then 1 else 0) := fun b => by
      obtain ⟨c₁, c₂, c₃⟩ := c b
      rw [lor_bit, lor_bit, lor_bit, land_bit, land_bit, c₁, c₂, c₃]
      cases m.testBit b with
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        exact ⟨⟨fun h => h.elim id fun h => (Bool.false_ne_true h).elim, .inl⟩,
          ⟨fun h => h.elim id fun h => (Bool.false_ne_true h.2).elim, .inl⟩,
          ⟨fun h => h.elim id fun h => (Bool.false_ne_true h.2).elim, .inl⟩⟩
      | true =>
        rw [ite_eq_left rfl]
        exact ⟨⟨fun _ => by omega, fun _ => .inr rfl⟩,
          ⟨fun h => h.elim (fun h => by omega) fun h => by have h := h.1; omega, fun h => .inr ⟨by omega, rfl⟩⟩,
          ⟨fun h => h.elim (fun h => by omega) fun h => by have h := h.1; omega, fun h => .inr ⟨by omega, rfl⟩⟩⟩
    obtain ⟨o', t', h', e, c'⟩ := tally_sound step e
    refine ⟨o', t', h', e, fun b => ?_⟩
    have := c' b
    rw [show n b + many b (m :: ms) = (n b + if m.testBit b = true then 1 else 0) + many b ms by
      show n b + (many b ms + _) = _
      rw [Nat.add_comm (many b ms), Nat.add_assoc]]
    exact this

theorem tally_zero {β : Type} {k : Nat → Nat → Nat → β} {P : β → Prop} {ms : List Nat} (e : P (tally k ms 0 0 0)) :
    ∃ o t h, P (k o t h) ∧ ∀ b, (o.testBit b = true ↔ 1 ≤ many b ms) ∧ (t.testBit b = true ↔ 2 ≤ many b ms) ∧ (h.testBit b = true ↔ 3 ≤ many b ms) := by
  obtain ⟨o, t, h, e, c⟩ := tally_sound (n := fun _ => 0) (fun b => by
    rw [Nat.zero_testBit]
    exact ⟨⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩⟩) e
  exact ⟨o, t, h, e, fun b => by have := c b; rwa [Nat.zero_add] at this⟩

theorem xor_bit {a b i : Nat} : (Nat.xor a b).testBit i = true ↔ (a.testBit i = true ∧ b.testBit i = false) ∨ (a.testBit i = false ∧ b.testBit i = true) := by
  rw [show (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) from Nat.testBit_xor ..]
  cases a.testBit i <;> cases b.testBit i <;> decide

/-! ## The search loses no table -/

/-- **If a demand is full, it has no room**: what `s` must say of the absent lists for that. -/
structure Above (Z : Setup) (gone : List Word) (s : Sides) : Prop where
  one : ∀ i < Z.size + Z.size, s.one.testBit i = true → room Z gone i ≤ 1
  two : ∀ i < Z.size + Z.size, s.two.testBit i = true → room Z gone i ≤ 2
  three : ∀ i < Z.size + Z.size, s.three.testBit i = true → room Z gone i ≤ 3
  shut : ∀ i < Z.size + Z.size, s.shut.testBit i = true → room Z gone i = 0

/-- **If a demand isn't full, it has another word.** -/
def Below (Z : Setup) (gone : List Word) (s : Sides) : Prop := ∀ i < Z.size,
  (s.one.testBit i = true ∧ 1 ≤ room Z gone i) ∨ (s.two.testBit i = true ∧ 2 ≤ room Z gone i) ∨ (s.three.testBit i = true ∧ 3 ≤ room Z gone i)

/-- The three numbers of a state count the words `H`. -/
def Counts (Z : Setup) (H : List Word) (x y z : Nat) : Prop := ∀ b < Z.size + Z.size, (x.testBit b = true ↔ 1 ≤ Full.load Z b H) ∧
  (y.testBit b = true ↔ 2 ≤ Full.load Z b H) ∧ (z.testBit b = true ↔ 3 ≤ Full.load Z b H)

theorem reached_bit {s : Sides} {x y z i : Nat} : (reached s x y z).testBit i = true ↔ ((x.testBit i = true ∧ s.one.testBit i = true) ∨
    (y.testBit i = true ∧ s.two.testBit i = true)) ∨ (z.testBit i = true ∧ s.three.testBit i = true) ∨ s.shut.testBit i = true := by
  unfold reached
  rw [lor_bit, lor_bit, lor_bit, land_bit, land_bit, land_bit]

theorem past_bit {s : Sides} {x y z i : Nat} : (past s x y z).testBit i = true ↔ ((y.testBit i = true ∧ s.one.testBit i = true) ∨
    (z.testBit i = true ∧ s.two.testBit i = true)) ∨ (x.testBit i = true ∧ s.shut.testBit i = true) := by
  unfold past
  rw [lor_bit, lor_bit, land_bit, land_bit, land_bit]

theorem Above.full {Z : Setup} {gone H : List Word} {s : Sides} {x y z i : Nat} (U : Above Z gone s) (hb : Counts Z H x y z)
    (lt : i < Z.size + Z.size) (h : (reached s x y z).testBit i = true) : room Z gone i ≤ Full.load Z i H := by
  obtain ⟨e₁, e₂, e₃⟩ := hb i lt
  rcases reached_bit.mp h with (h | h) | h | h
  · exact Nat.le_trans (U.one i lt h.2) (e₁.mp h.1)
  · exact Nat.le_trans (U.two i lt h.2) (e₂.mp h.1)
  · exact Nat.le_trans (U.three i lt h.2) (e₃.mp h.1)
  · exact U.shut i lt h ▸ Nat.zero_le _

theorem Above.over {Z : Setup} {gone H : List Word} {s : Sides} {x y z i : Nat} (U : Above Z gone s) (hb : Counts Z H x y z)
    (lt : i < Z.size + Z.size) (h : (past s x y z).testBit i = true) : room Z gone i < Full.load Z i H := by
  obtain ⟨e₁, e₂, e₃⟩ := hb i lt
  rcases past_bit.mp h with (h | h) | h
  · exact Nat.lt_of_le_of_lt (U.one i lt h.2) (e₂.mp h.1)
  · exact Nat.lt_of_le_of_lt (U.two i lt h.2) (e₃.mp h.1)
  · exact U.shut i lt h.2 ▸ e₁.mp h.1

theorem Below.less {Z : Setup} {gone H : List Word} {s : Sides} {x y z i : Nat} (D : Below Z gone s) (hb : Counts Z H x y z)
    (lt : i < Z.size) (no : ¬ (reached s x y z).testBit i = true) : Full.load Z i H < room Z gone i := by
  obtain ⟨e₁, e₂, e₃⟩ := hb i (Nat.lt_add_right _ lt)
  have no := fun h => no (reached_bit.mpr h)
  rcases D i lt with h | h | h
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun k => no (.inl (.inl ⟨e₁.mpr k, h.1⟩))) h.2
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun k => no (.inl (.inr ⟨e₂.mpr k, h.1⟩))) h.2
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun k => no (.inr (.inl ⟨e₃.mpr k, h.1⟩))) h.2

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {ws : List Word} {gone : List Word} (S : Lacks ws gone Z.xs)
  (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

include G hl hg S

/-- **A new word of the table is never refused.** -/
theorem free {x y z : Nat} {s : Sides} (U : Above Z gone s) {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws) (hb : Counts Z H x y z)
    {v : Word} (hv : v ∈ ws) (new : v ∉ H) : Nat.beq (Nat.land (reached s x y z) (Full.mask Z v)) 0 = true := by
  refine land_zero.mpr fun i h₁ h₂ => ?_
  have lt := (Full.mask_lt G (Pairs.in_words G S hl hv) (fun m hm => ask_of G hl (S.nodup v hv) (S.over v hv) hm) h₂).1
  have le := Full.Any.most G hl S hg (List.nodup_cons.mpr ⟨new, hn⟩) (List.forall_mem_cons.mpr ⟨hv, hs⟩) List.mem_cons_self h₂
  rw [Full.load_cons, ite_eq_left h₂] at le
  have := U.full hb lt h₁
  omega

/-- **A table never has too many words.** -/
theorem not_past {x y z : Nat} {s : Sides} (U : Above Z gone s) (h : Fits Z ws x y z) :
    Nat.beq (Nat.land (past s x y z) (Full.ones (Nat.add Z.size Z.size))) 0 = true := by
  obtain ⟨H, hn, hs, hb⟩ := h
  refine land_zero.mpr fun i h₁ h₂ => ?_
  have h := U.over hb (of_decide_eq_true (Full.ones_bit.symm.trans h₂)) h₁
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  obtain ⟨hv, b⟩ := List.mem_filter.mp hv
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Full.Any.most G hl S hg hn hs hv b))

include at_

/-- **A step loses no table.** -/
theorem step_sound {x y z c : Nat} {up low : Sides} (U : Above Z gone up) (D : Below Z gone low) (h : Fits Z ws x y z)
    (open_ : Nat.beq (Nat.land (reached low x y z) (bit c)) 0 = true) (t : Full.Stack) :
    (branch x y z (forced (Full.row Z word) c) t (reached up x y z)).Has (Fits Z ws) := by
  obtain ⟨H, hn, hs, hb⟩ := h
  rw [forced_eq]
  have same_ : (branch x y z [0] t (reached up x y z)).Has (Fits Z ws) := by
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
      have less := D.less hb lt fun h => land_zero.mp open_ c h (bit_iff.mpr rfl)
      unfold room at less
      rw [ite_eq_left lt, ← hc, Full.Any.load_serving G hl S hg hd fun v h => .inl (hs v h), Full.Any.load_serving G hl S hg hd fun v h => .inr h,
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
theorem walk_sound {up low : Sides} (U : Above Z gone up) (D : Below Z gone low) : ∀ {cs : List Nat} {st : Full.Stack},
    walk (forced (Full.row Z word)) up low cs st = true → ¬ st.Has (Fits Z ws)
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons x y z t, h => by
    replace h : (when% (Nat.beq (Nat.land (reached low x y z) (bit c)) 0)
      (walk (forced (Full.row Z word)) _ _ cs (forced (branch x y z (forced (Full.row Z word) c) t) (reached _ x y z))) false : Bool) = true := h
    cases e : Nat.beq (Nat.land (reached low x y z) (bit c)) 0 with
    | false => rw [e] at h; cases h
    | true =>
      rw [e, forced_eq] at h
      rintro (hs | hs)
      · exact walk_sound U D h (step_sound G hl S hg at_ U D hs e t)
      · exact walk_sound U D h (branch_old hs)

end

/-! ## Lists from sets -/

/-- Each list is one of its set. -/
def From (Z : Setup) : List Word → List (List Nat) → Prop
  | [], [] => True
  | g :: gone, s :: ss => Full.mask Z g ∈ s ∧ From Z gone ss
  | _, _ => False

/-- Cutting a set in two loses no list. -/
theorem From.cut {Z : Setup} (n : Nat) : ∀ {j : Nat} {gone : List Word} {ss : List (List Nat)}, From Z gone ss →
    From Z gone (change (List.take n) j ss) ∨ From Z gone (change (List.drop n) j ss)
  | _, [], [], _ => by unfold change; exact .inl trivial
  | 0, _ :: _, s :: _, h => (List.mem_append.mp ((List.take_append_drop n s).symm ▸ h.1)).imp (⟨·, h.2⟩) (⟨·, h.2⟩)
  | j + 1, _ :: _, _ :: _, h => (From.cut n (j := j) h.2).imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem load_le {Z : Setup} {i low : Nat} (hi : low.testBit i = true) : ∀ {gone : List Word} {ss : List (List Nat)}, From Z gone ss →
    Full.load Z i gone ≤ many i (ss.map fun s => Nat.land low (some_ s))
  | [], [], _ => Nat.le_refl _
  | g :: gone, s :: ss, h => by
    rw [Full.load_cons, Nat.add_comm]
    refine Nat.add_le_add (load_le hi h.2) ?_
    by_cases c : (Full.mask Z g).testBit i = true
    · rw [ite_eq_left c, ite_eq_left (land_bit.mpr ⟨hi, some_bit.mpr ⟨_, h.1, c⟩⟩)]; exact Nat.le_refl _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem le_load {Z : Setup} {i low top : Nat} : ∀ {gone : List Word} {ss : List (List Nat)}, From Z gone ss →
    many i ((ss.map (all_ top)).map (Nat.land low)) ≤ Full.load Z i gone
  | [], [], _ => Nat.le_refl _
  | g :: gone, s :: ss, h => by
    rw [Full.load_cons, Nat.add_comm]
    refine Nat.add_le_add (le_load h.2) ?_
    by_cases c : (Nat.land low (all_ top s)).testBit i = true
    · rw [ite_eq_left c, ite_eq_left (all_bit (land_bit.mp c).2 _ h.1)]; exact Nat.le_refl _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem sure_bit {Z : Setup} {i top : Nat} : ∀ {gone : List Word} {ss : List (List Nat)}, From Z gone ss →
    (some_ (ss.map (all_ top))).testBit i = true → 1 ≤ Full.load Z i gone
  | [], [], _, h => by obtain ⟨_, h, _⟩ := some_bit.mp h; cases h
  | g :: gone, s :: ss, h, k => by
    rw [Full.load_cons]
    rcases lor_bit.mp (show (Nat.lor (all_ top s) (some_ (ss.map (all_ top)))).testBit i = true from k) with k | k
    · rw [ite_eq_left (all_bit k _ h.1)]; exact Nat.le_add_right ..
    · exact Nat.le_trans (sure_bit h.2 k) (Nat.le_add_left ..)
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {ws : List Word} {gone : List Word} (S : Lacks ws gone Z.xs)
  (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))
include G hl hg S at_

/-- **If a plan ends well, no state says something true**, for a list of each set. -/
theorem ends_state {x y z : Nat} (F : Fits Z ws x y z) : ∀ {t : Plan} {ss : List (List Nat)}, From Z gone ss →
    t.ends Z (forced (Full.row Z word)) x y z ss ≠ true
  | .go cs, ss, hf, h => by
    have lows {i : Nat} (c : i < Z.size) : (Full.ones Z.size).testBit i = true := Full.ones_bit.trans (decide_eq_true c)
    have tops {i : Nat} (c : i < Z.size + Z.size) : (Full.ones (Nat.add Z.size Z.size)).testBit i = true := Full.ones_bit.trans (decide_eq_true c)
    have out {i : Nat} (c : ¬ i < Z.size) : (Full.ones Z.size).testBit i = false := Full.ones_bit.trans (decide_eq_false c)
    have at_most {i : Nat} (c : ¬ i < Z.size) : room Z gone i ≤ 1 := by unfold room; rw [ite_eq_right c]; exact Nat.sub_le ..
    obtain ⟨o, t, k, h, c⟩ := tally_zero (P := fun b : Bool => b = true) h
    have U : Above Z gone (tell (Full.ones (Nat.add Z.size Z.size)) (Nat.xor (some_ (ss.map (all_ (Full.ones (Nat.add Z.size Z.size)))))
        (Nat.land (some_ (ss.map (all_ (Full.ones (Nat.add Z.size Z.size))))) (Full.ones Z.size))) o t k) := by
      have le {i n : Nat} (lt : i < Z.size) (h : ¬ n + 1 ≤ many i (ss.map fun s => Nat.land (Full.ones Z.size) (some_ s))) : room Z gone i ≤ 1 + n := by
        have := load_le (lows lt) hf
        unfold room; rw [ite_eq_left lt]; omega
      refine ⟨fun i lt h => ?_, fun i lt h => ?_, fun i lt h => ?_, fun i lt h => ?_⟩ <;> by_cases d : i < Z.size
      · rcases xor_bit.mp h with h | h
        · exact le d fun k => Bool.false_ne_true (h.2.symm.trans ((c i).1.mpr k))
        · exact (Bool.false_ne_true (h.1.symm.trans (tops lt))).elim
      · exact at_most d
      · rcases xor_bit.mp h with h | h
        · exact le d fun k => Bool.false_ne_true (h.2.symm.trans ((c i).2.1.mpr k))
        · have := (c i).2.1.mp h.2
          exact (Bool.false_ne_true (h.1.symm.trans ((c i).1.mpr (by omega)))).elim
      · exact Nat.le_trans (at_most d) (by decide)
      · rcases xor_bit.mp h with h | h
        · exact le d fun k => Bool.false_ne_true (h.2.symm.trans ((c i).2.2.mpr k))
        · have := (c i).2.2.mp h.2
          exact (Bool.false_ne_true (h.1.symm.trans ((c i).2.1.mpr (by omega)))).elim
      · exact Nat.le_trans (at_most d) (by decide)
      · rcases xor_bit.mp h with h | h
        · exact (Bool.false_ne_true (h.2.symm.trans (land_bit.mpr ⟨h.1, lows d⟩))).elim
        · exact (Bool.false_ne_true (h.1.symm.trans (land_bit.mp h.2).1)).elim
      · rcases xor_bit.mp h with h | h
        · have := sure_bit hf h.1
          unfold room; rw [ite_eq_right d]; omega
        · exact (Bool.false_ne_true ((out d).symm.trans (land_bit.mp h.2).2)).elim
    have h : (when% (Nat.beq (Nat.land (past _ x y z) _) 0) (tally _ _ 0 0 0) true : Bool) = true := h
    rw [not_past G hl S hg U F] at h
    obtain ⟨o, t, _, h, c⟩ := tally_zero (P := fun b : Bool => b = true) h
    refine walk_sound G hl S hg at_ U (fun i lt => ?_) h (.inl F)
    have le := le_load (i := i) (low := Full.ones Z.size) (top := Full.ones (Nat.add Z.size Z.size)) hf
    have e : room Z gone i = 1 + Full.load Z i gone := ite_eq_left lt
    obtain ⟨c₁, c₂, _⟩ := c i
    rw [e]
    cases ho : o.testBit i with
    | false => exact .inl ⟨xor_bit.mpr (.inl ⟨tops (Nat.lt_add_right _ lt), ho⟩), Nat.le_add_right ..⟩
    | true =>
      have := c₁.mp ho
      cases ht : t.testBit i with
      | false => exact .inr (.inl ⟨xor_bit.mpr (.inl ⟨ho, ht⟩), by omega⟩)
      | true => exact .inr (.inr ⟨xor_bit.mpr (.inl ⟨ht, Nat.zero_testBit i⟩), by have := c₂.mp ht; omega⟩)
  | .cut j n a b, ss, hf, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases hf.cut n (j := j) with hf | hf
    · exact ends_state F hf h₁
    · exact ends_state F hf h₂

end

/-! ## The whole check -/

/-- The masks of all sets, each worked out once. -/
noncomputable def sets (Z : Setup) (k : List (List Nat) → Bool) : List (List Word) → List (List Nat) → Bool
  | [], done => k done
  | P :: Ps, done => gather (P.map (Full.mask Z)) fun s => sets Z k Ps (done ++ [s])

theorem sets_eq {Z : Setup} {k : List (List Nat) → Bool} : ∀ {Ps : List (List Word)} {done : List (List Nat)},
    sets Z k Ps done = k (done ++ Ps.map fun P => P.map (Full.mask Z))
  | [], done => by rw [List.map_nil, List.append_nil]; rfl
  | P :: Ps, done => by
    show gather _ _ = _
    rw [gather_eq, sets_eq, List.append_assoc]; rfl

/-- **The whole check**, from the numbers of the words that the table has: no table lacks a list of each set of `Ps`. -/
noncomputable def refutes (Z : Setup) (word : Nat → Word) (Ps : List (List Word)) (ns : List Nat) (t : Plan) : Bool :=
  sets Z (fun ss => start Z (forced fun n => Full.mask Z (word n)) ns (fun x y z => t.ends Z (forced (Full.row Z word)) x y z ss) 0 0 0) Ps []

/-- One list of each set. -/
def Each : List Word → List (List Word) → Prop
  | [], [] => True
  | g :: gone, P :: Ps => g ∈ P ∧ Each gone Ps
  | _, _ => False

theorem Each.from {Z : Setup} : ∀ {gone : List Word} {Ps : List (List Word)}, Each gone Ps → From Z gone (Ps.map fun P => P.map (Full.mask Z))
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨List.mem_map_of_mem h.1, h.2.from⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Each.mem : ∀ {gone : List Word} {Ps : List (List Word)}, Each gone Ps → ∀ g ∈ gone, ∃ P ∈ Ps, g ∈ P
  | [], [], _, _, hg => nomatch hg
  | _ :: _, _ :: _, h, _, hg => (List.mem_cons.mp hg).elim (fun e => ⟨_, .head _, e ▸ h.1⟩) fun hg =>
    have ⟨P, hP, m⟩ := h.2.mem _ hg; ⟨P, .tail _ hP, m⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- The words of the start are words of the table: step REP208's `start_sound`, for any lists. -/
theorem starts {Z : Setup} (G : Z.Good) {ws : List Word} {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))
    {next : Nat → Nat → Nat → Bool} (h : ∀ x y z, Fits Z ws x y z → next x y z ≠ true) : ∀ {ns : List Nat} {x y z : Nat},
    (∀ n ∈ ns, n < Z.size ∧ word n ∈ ws) → Fits Z ws x y z → start Z (forced fun n => Full.mask Z (word n)) ns next x y z ≠ true
  | [], x, y, z, _, F => h x y z F
  | n :: ns, x, y, z, hn, F => by
    obtain ⟨⟨lt, hv⟩, hn⟩ := List.forall_mem_cons.mp hn
    show (when% (Nat.beq (Nat.land x (bit (Nat.add Z.size n))) 0) (start Z _ ns next _ _ _) (start Z _ ns next x y z) : Bool) ≠ true
    cases e : Nat.beq (Nat.land x (bit (Nat.add Z.size n))) 0 with
    | false => exact starts G at_ h hn F
    | true =>
      obtain ⟨H, hd, hs, hb⟩ := F
      refine starts G at_ h hn ?_
      rw [forced_eq]
      refine more hd hs hb hv fun m => ?_
      have b : (Full.mask Z (word n)).testBit (Z.size + n) = true := by
        refine mask_bit.mpr (.inl ?_)
        rw [Learn.code_at G (at_ n lt)]
      refine land_zero.mp e (Z.size + n) ((hb _ (by omega)).1.mpr ?_) (bit_iff.mpr rfl)
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨m, b⟩))

theorem refutes_sound {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))
    {Ps : List (List Word)} (hP : ∀ P ∈ Ps, ∀ p ∈ P, p.Nodup ∧ ∀ x ∈ p, x ∈ Z.xs) {ns : List Nat} {t : Plan}
    (h : refutes Z word Ps ns t = true) {ws gone : List Word} (each : Each gone Ps) (S : Lacks ws gone Z.xs)
    (hn : ∀ n ∈ ns, n < Z.size ∧ word n ∈ ws) : False := by
  unfold refutes at h
  rw [sets_eq] at h
  exact starts G at_ (fun _ _ _ F => ends_state G hl S (fun g hg => have ⟨P, hP', m⟩ := each.mem g hg; hP P hP' g m) at_ F each.from) hn
    ⟨[], .nil, List.forall_mem_nil _, fun b _ => by
      rw [Nat.zero_testBit]
      exact ⟨⟨nofun, fun h => absurd h (Nat.not_succ_le_zero _)⟩, ⟨nofun, fun h => absurd h (Nat.not_succ_le_zero _)⟩,
        ⟨nofun, fun h => absurd h (Nat.not_succ_le_zero _)⟩⟩⟩ h

end Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many
