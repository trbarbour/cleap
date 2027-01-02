import Cleap.Bridge.REP203Full
import Cleap.Bridge.REP191Pair

/-!
# Cleap.Bridge.REP217Known: the search of step REP203 from known words, and for words (step REP217)

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md. Step REP203's search starts with the empty word and ends when no state is left.
**`finds`** starts with any known words, and it may drop a state that passes a test on its first number. **`finds_sound`**: then the table
has one of the dropped states. Its two uses:

* `none`: no state is dropped. So no table that lacks just these lists has the known words (`none_sound`).
* `has T`: the states have all words of `T`. So each table with the known words has those of `T` as well (`has_sound`).

**`Lacks.leave`**: what is left of a table that lacks some lists, if we leave out a field. So words that are proved for one face are known
words for another.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Full.Known

open Absent (Word)
open Reuse (Setup lor_bit land_bit land_zero code_lt)
open Several (forced forced_eq)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The search -/

/-- The search of step REP192, but a step at a full demand drops the state if it passes the test. -/
noncomputable def walk (rows : Nat → List Nat) (done : Nat → Bool) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => Stack.rec true (fun _ _ _ _ _ => false) st)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun f s r t _ =>
      when% (Nat.beq (Nat.land f (bit c)) 0) (next (branch f s r (rows c) t)) (when% (done f) (next t) false)) st) cs

/-- Puts in the words with these numbers, each once. -/
noncomputable def give (masks : Nat → Nat) (next : Nat → Nat → Nat → Bool) (ns : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec next (fun n _ go f s r => (fun e => when% (Nat.beq (Nat.land f e) 0)
    (go (Nat.lor f (Nat.land e s)) (Nat.lor s (Nat.land e r)) (Nat.lor r e)) (go f s r)) (masks n)) ns

/-- **The search** for a table without the lists `gone` that has the words with the numbers `known`. -/
noncomputable def finds (Z : Setup) (word : Nat → Word) (gone : List Word) (known : List Nat) (done : Nat → Bool) (cs : List Nat) : Bool :=
  Any.tally (fun o t h => (Nat.beq (Nat.land h (ones Z.size)) 0).and
    (give (forced fun n => mask Z (word n)) (fun f s r => walk (forced (row Z word)) done cs (.cons f s r .nil)) known
      (Nat.xor o (Nat.land o (ones Z.size))) (Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land o (ones Z.size)))
      (Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land t (ones Z.size)))))
    (gone.map (mask Z)) 0 0 0

/-- No state is dropped. -/
def none : Nat → Bool := fun _ => false

/-- The state has all words of `T`, which has a bit for each of them. -/
def has (size T : Nat) : Nat → Bool := fun f => Nat.beq (Nat.land f (Nat.shiftLeft T size)) (Nat.shiftLeft T size)

/-! ## It loses no table -/

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {ws gone : List Word} (S : Lacks ws gone Z.xs)
  (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

include G hl S hg at_

theorem walk_sound (few : ∀ b < Z.size, load Z b gone ≤ 2) {done : Nat → Bool} : ∀ {cs : List Nat} {st : Stack},
    walk (forced (row Z word)) done cs st = true → st.Has (Any.Fits Z ws gone) → ∃ f s r, Any.Fits Z ws gone f s r ∧ done f = true
  | [], .nil, _, h => h.elim
  | [], .cons .., e, _ => nomatch e
  | _ :: _, .nil, e, _ => nomatch e
  | c :: cs, .cons f s r t, e, h => by
    replace e : (when% (Nat.beq (Nat.land f (bit c)) 0) (walk (forced (row Z word)) done cs (branch f s r (forced (row Z word) c) t))
      (when% (done f) (walk (forced (row Z word)) done cs t) false) : Bool) = true := e
    cases free : Nat.beq (Nat.land f (bit c)) 0 with
    | false =>
      rw [free] at e
      cases d : done f with
      | false => rw [d] at e; cases e
      | true =>
        rw [d] at e
        exact h.elim (fun h => ⟨f, s, r, h, d⟩) (walk_sound few e)
    | true =>
      rw [free] at e
      exact walk_sound few e (h.elim (fun h => Any.step_sound G hl S hg few at_ h free t) fun h => branch_old h)

omit hg at_ in
/-- A word that a state has keeps its own bit. -/
theorem own {f s r : Nat} {H : List Word} (hb : ∀ b < Z.size + Z.size, (f.testBit b = true ↔ Any.room Z gone b ≤ load Z b H) ∧
      (s.testBit b = true ↔ Any.room Z gone b ≤ load Z b H + 1) ∧ (r.testBit b = true ↔ Any.room Z gone b ≤ load Z b H + 2))
    {v : Word} (hv : v ∈ ws) (m : v ∈ H) : Nat.beq (Nat.land f (mask Z v)) 0 = false := by
  have iw := Pairs.in_words G S hl hv
  have b : (mask Z v).testBit (Z.size + Z.code v) = true := mask_bit.mpr (.inl rfl)
  cases e : Nat.beq (Nat.land f (mask Z v)) 0 with
  | false => rfl
  | true =>
    have lt := code_lt G iw
    refine (land_zero.mp e _ ((hb _ (by omega)).1.mpr ?_) b).elim
    have : 0 < load Z (Z.size + Z.code v) H := List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨m, b⟩))
    unfold Any.room
    rw [ite_eq_right (by omega)]
    omega

omit at_ in
theorem give_sound (few : ∀ b < Z.size, load Z b gone ≤ 2) {Q : Prop} {next : Nat → Nat → Nat → Bool}
    (h : ∀ f s r, Any.Fits Z ws gone f s r → next f s r = true → Q) : ∀ {ns : List Nat} {f s r : Nat}, (∀ n ∈ ns, word n ∈ ws) →
      Any.Fits Z ws gone f s r → give (forced fun n => mask Z (word n)) next ns f s r = true → Q
  | [], f, s, r, _, F => h f s r F
  | n :: ns, f, s, r, hn, F => by
    obtain ⟨hv, hn⟩ := List.forall_mem_cons.mp hn
    obtain ⟨H, hd, hs, hb⟩ := F
    show (when% (Nat.beq (Nat.land f (forced (fun n => mask Z (word n)) n)) 0) (give _ next ns _ _ _) (give _ next ns f s r) : Bool) = true → Q
    rw [show forced (fun n => mask Z (word n)) n = mask Z (word n) from forced_eq]
    by_cases m : word n ∈ H
    · rw [own G hl S hb hv m]
      exact give_sound few h hn ⟨H, hd, hs, hb⟩
    · obtain ⟨free, fits⟩ := Any.add G hl S hg few hd hs hb hv m
      rw [free]
      exact give_sound few h hn fits

/-- **The search loses no table.** -/
theorem finds_sound {known : List Nat} (hk : ∀ n ∈ known, word n ∈ ws) {done : Nat → Bool} {cs : List Nat}
    (h : finds Z word gone known done cs = true) : ∃ f s r, Any.Fits Z ws gone f s r ∧ done f = true := by
  obtain ⟨o, t, u, h, c⟩ := Any.tally_sound (n := fun _ => 0) (fun b => by
    rw [Nat.zero_testBit]
    exact ⟨⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩⟩) h
  obtain ⟨three, h⟩ := Bool.and_eq_true_iff.mp h
  have few : ∀ b < Z.size, load Z b gone ≤ 2 := fun b hb => Nat.le_of_not_lt fun l =>
    land_zero.mp three b ((c b).2.2.mpr (by omega)) (ones_bit.trans (decide_eq_true hb))
  refine give_sound G hl S hg few (fun f s r F e => walk_sound G hl S hg at_ few e (show Stack.Has _ (.cons f s r .nil) from Or.inl F)) hk
    ⟨[], .nil, List.forall_mem_nil _, fun b hb => ?_⟩ h
  have x (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
  have n (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
  have all : (ones (Nat.add Z.size Z.size)).testBit b = true := ones_bit.trans (decide_eq_true hb)
  have l₀ : load Z b [] = 0 := rfl
  obtain ⟨c₁, c₂, _⟩ := c b
  rw [Nat.zero_add] at c₁ c₂
  unfold Any.room
  rw [x, x, x, n, n, all, ones_bit, l₀]
  by_cases d : b < Z.size
  · rw [decide_eq_true d, ite_eq_left d]
    refine ⟨⟨fun h => ?_, fun h => by omega⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases e : o.testBit b <;> rw [e] at h <;> cases h
    · refine Nat.le_of_not_lt fun l => ?_
      rw [c₁.mpr (by omega)] at h; cases h
    · cases e : o.testBit b with
      | false => rfl
      | true => have := c₁.mp e; omega
    · refine Nat.le_of_not_lt fun l => ?_
      rw [c₂.mpr (by omega)] at h; cases h
    · cases e : t.testBit b with
      | false => rfl
      | true => have := c₂.mp e; omega
  · rw [decide_eq_false d, ite_eq_right d, Bool.and_false, Bool.and_false, Bool.xor_false, c₁]
    exact ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩

/-- **No table lacks just the lists `gone` and has the known words.** -/
theorem none_sound {known : List Nat} (hk : ∀ n ∈ known, word n ∈ ws) {cs : List Nat} (h : finds Z word gone known none cs = true) : False :=
  have ⟨_, _, _, _, e⟩ := finds_sound G hl S hg at_ hk h
  Bool.false_ne_true e

/-- **Each table that lacks just the lists `gone` and has the known words has those of `T` too.** -/
theorem has_sound {known : List Nat} (hk : ∀ n ∈ known, word n ∈ ws) {cs : List Nat} {T : Nat}
    (h : finds Z word gone known (has Z.size T) cs = true) {v : Word} (hv : v ∈ Z.words) (no : v ∉ gone) (t : T.testBit (Z.code v) = true) :
    v ∈ ws := by
  obtain ⟨f, s, r, ⟨H, _, hs, hb⟩, e⟩ := finds_sound G hl S hg at_ hk h
  have lt := code_lt G hv
  have b : f.testBit (Z.size + Z.code v) = true := by
    have e : f &&& (T <<< Z.size) = T <<< Z.size := Nat.eq_of_beq_eq_true e
    have t' : (T <<< Z.size).testBit (Z.size + Z.code v) = true := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right _ _), Nat.add_sub_cancel_left, t]; rfl
    rw [← e, Nat.testBit_and] at t'
    exact (Bool.and_eq_true_iff.mp t').1
  have cv {x : Word} (h : x ∈ ws ∨ x ∈ gone) : x ∈ Z.words ∧ ∀ m ∈ Z.xs, m :: without m x ∈ Z.words := h.elim
    (fun h => ⟨Pairs.in_words G S hl h, fun _ hm => ask_of G hl (S.nodup x h) (S.over x h) hm⟩)
    fun h => ⟨word_of G hl (hg x h).1 (hg x h).2, fun _ hm => ask_of G hl (hg x h).1 (hg x h).2 hm⟩
  have l := (hb _ (by omega)).1.mp b
  have g : load Z (Z.size + Z.code v) gone = 0 := by
    refine Nat.eq_zero_of_not_pos fun l => ?_
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos l
    obtain ⟨hx, e⟩ := List.mem_filter.mp hx
    exact no ((own_bit G (cv (.inr hx)).1 hv (cv (.inr hx)).2).mp e ▸ hx)
  unfold Any.room at l
  rw [ite_eq_right (by omega), g] at l
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one l)
  obtain ⟨hx, e⟩ := List.mem_filter.mp hx
  have hx := hs x hx
  exact (own_bit G (cv (.inl hx)).1 hv (cv (.inl hx)).2).mp e ▸ hx

end

/-! ## Faces -/

/-- **A table without a field** lacks those of the lists that don't have it. -/
theorem _root_.Cleap.Trace.Obs.FieldsEnv.Lacks.leave {α : Type} [DecidableEq α] {ws gone : List (List α)} {xs : List α} (S : Lacks ws gone xs) {x : α} :
    Lacks (keep (without x xs) ws) (Rest.left x gone) (without x xs) where
  empty := mem_keep.mpr ⟨S.empty, nofun⟩
  distinct := S.distinct.sublist List.filter_sublist
  nodup v hv := S.nodup v (mem_keep.mp hv).1
  over _ hv := (mem_keep.mp hv).2
  absent g hg hw := S.absent g (Rest.mem_left.mp hg).1 (mem_keep.mp hw).1
  quota m hm u hu hs := by
    have hm' := mem_without.mp hm
    have few {l : List (List α)} {p : List α → Bool} (h : ∀ v ∈ l, without m v = u → p v = true) : serving m u (l.filter p) = serving m u l := by
      unfold serving
      rw [List.filter_filter]
      refine congrArg _ (List.filter_congr fun v hv => ?_)
      by_cases e : without m v = u
      · rw [decide_eq_true e, h v hv e]; rfl
      · rw [decide_eq_false e, Bool.false_and]
    -- a list that serves the demand doesn't have the field
    have out {v : List α} (e : without m v = u) : x ∉ v := fun h =>
      (mem_without.mp (hs x (e ▸ mem_without.mpr ⟨h, fun e => hm'.2 e.symm⟩)).1).2 rfl
    have q := S.quota m hm'.1 u hu fun y hy => ⟨(mem_without.mp (hs y hy).1).1, (hs y hy).2⟩
    have a : serving m u (keep (without x xs) ws) = serving m u ws := few fun v hv e => by
      have : ∀ y ∈ v, y ∈ without x xs := fun y hy => mem_without.mpr ⟨S.over v hv y hy, fun c => out e (c ▸ hy)⟩
      first | exact decide_eq_true this | exact List.all_eq_true.mpr fun y hy => decide_eq_true (this y hy)
    have b : serving m u (Rest.left x gone) = serving m u gone := few fun v _ e => decide_eq_true (out e)
    rw [a, b, q]

end Cleap.Trace.Obs.FieldsEnv.Open.Full.Known
