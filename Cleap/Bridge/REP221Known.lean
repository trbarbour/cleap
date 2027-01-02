import Cleap.Bridge.REP203Full

/-!
# Cleap.Bridge.REP221Known: the search of step REP203, from some known words (step REP221)

doc/trace/REP221.md; results in doc/reports/REPORT-REP221.md. Step REP203's search starts with the empty word. Here it
starts with some words that the table is known to have, such as the tails that two other faces give.

* **`refutes`**: the search. `into` adds the known words, by their numbers, and then `walk` is the same as before.
* **`refutes_sound`**: if the search ends, no table has these words and lacks just the lists.
* **`stands`**: whether a table, given as a number with a bit for each word, lacks just some lists. It counts the words
  of all demands at once. `stands_sound`: then it does.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Full.Known

open Absent (Word)
open Reuse (Setup lor_bit land_bit land_zero code_inj code_lt)
open Several (forced forced_eq)
open Any (tally tally_sound)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-- The state with the words `cs` too. There is none if one of them doesn't fit. A word can be there already. -/
noncomputable def into (size : Nat) (mask : Nat → Nat) (cs : List Nat) : Nat → Nat → Nat → Stack :=
  List.rec (fun f s r => .cons f s r .nil) (fun c _ next f s r => when% (Nat.beq (Nat.land f (mask c)) 0)
    (next (Nat.lor f (Nat.land (mask c) s)) (Nat.lor s (Nat.land (mask c) r)) (Nat.lor r (mask c)))
    (when% (Nat.beq (Nat.land f (bit (Nat.add size c))) 0) .nil (next f s r))) cs

/-- **Whether the certificate refutes a table that has the words `known` and lacks the lists `gone`**, at most two of
them for a demand. -/
noncomputable def refutes (Z : Setup) (word : Nat → Word) (known : List Nat) (gone : List Word)
    (cs : List Nat) : Bool :=
  (known.all (Nat.blt · Z.size)).and (tally (fun o t h => (Nat.beq (Nat.land h (ones Z.size)) 0).and
      (walk (forced (row Z word)) cs
    (into Z.size (forced fun n => mask Z (word n)) known (Nat.xor o (Nat.land o (ones Z.size)))
      (Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land o (ones Z.size)))
      (Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land t (ones Z.size)))))) (gone.map (mask Z)) 0 0 0)

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long)
variable {ws : List Word} {gone : List Word} (S : Lacks ws gone Z.xs) (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs)
variable (few : ∀ b < Z.size, load Z b gone ≤ 2) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

include G hl hg S few at_

/-- **Known words lose no table.** -/
theorem into_sound : ∀ {cs : List Nat} {f s r : Nat}, (∀ c ∈ cs, c < Z.size ∧ word c ∈ ws) → Any.Fits Z ws gone f s r →
    (into Z.size (forced fun n => mask Z (word n)) cs f s r).Has (Any.Fits Z ws gone)
  | [], _, _, _, _, h => .inl h
  | c :: cs, f, s, r, hc, h => by
    obtain ⟨⟨lt, hv⟩, hc⟩ := List.forall_mem_cons.mp hc
    have e := Learn.code_at G (at_ c lt)
    obtain ⟨H, hn, hs, hb⟩ := id h
    show Stack.Has _ (when% (Nat.beq (Nat.land f (forced (fun n => mask Z (word n)) c)) 0) _ _)
    rw [forced_eq]
    by_cases new : word c ∈ H
    · have own : (mask Z (word c)).testBit (Z.size + c) = true := mask_bit.mpr (.inl (by rw [e]))
      have full : f.testBit (Z.size + c) = true := (hb _ (by omega)).1.mpr (by
        have : 1 ≤ load Z (Z.size + c) H := List.length_pos_of_mem (List.mem_filter.mpr ⟨new, own⟩)
        unfold Any.room; rw [ite_eq_right (by omega)]; omega)
      have no : ∀ {m : Nat}, m.testBit (Z.size + c) = true → Nat.beq (Nat.land f m) 0 = false := fun {m} h => by
        cases e : Nat.beq (Nat.land f m) 0 with
        | false => rfl
        | true => exact (land_zero.mp e _ full h).elim
      rw [no own, no (m := bit (Nat.add Z.size c)) (bit_iff.mpr rfl)]
      exact into_sound hc h
    · obtain ⟨free, fits⟩ := Any.add G hl S hg few hn hs hb hv new
      rw [free]
      exact into_sound hc fits

omit G hl hg S few at_ in
/-- The first state, without any word. -/
theorem first {o t : Nat} (c : ∀ b, (o.testBit b = true ↔ 1 ≤ load Z b gone) ∧
    (t.testBit b = true ↔ 2 ≤ load Z b gone)) :
    Any.Fits Z ws gone (Nat.xor o (Nat.land o (ones Z.size))) (Nat.xor (ones (Nat.add Z.size Z.size))
        (Nat.land o (ones Z.size)))
      (Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land t (ones Z.size))) := by
  refine ⟨[], List.nodup_nil, List.forall_mem_nil _, fun b hb => ?_⟩
  have x (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
  have n (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
  have all : (ones (Nat.add Z.size Z.size)).testBit b = true := ones_bit.trans (decide_eq_true hb)
  have l₀ : load Z b [] = 0 := rfl
  obtain ⟨c₁, c₂⟩ := c b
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

omit few in
/-- **If the search ends, no table has the words `known` and lacks just the lists `gone`.** -/
theorem refutes_sound {known cs : List Nat} (hk : ∀ c ∈ known, word c ∈ ws)
    (h : refutes Z word known gone cs = true) : False := by
  obtain ⟨lt, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨o, t, u, h, c⟩ := tally_sound (n := fun _ => 0) (fun b => by
    rw [Nat.zero_testBit]
    exact ⟨⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩⟩) h
  have c := fun b => (Nat.zero_add (load Z b gone)) ▸ c b
  obtain ⟨three, h⟩ := Bool.and_eq_true_iff.mp h
  have few : ∀ b < Z.size, load Z b gone ≤ 2 := fun b hb => Nat.le_of_not_lt fun l =>
    land_zero.mp three b ((c b).2.2.mpr (by omega)) (ones_bit.trans (decide_eq_true hb))
  exact Any.walk_sound G hl S hg few at_ h (into_sound G hl S hg few at_
    (fun c hc => ⟨Nat.blt_eq.mp (List.all_eq_true.mp lt c hc), hk c hc⟩) (first fun b => ⟨(c b).1, (c b).2.1⟩))

end

/-! ## A whole table -/

/-- The bits that at least one, two, three and four of the masks have, for the rest of a computation. -/
noncomputable def tally₄ (k : Nat → Nat → Nat → Nat → Bool) (es : List Nat) : Nat → Nat → Nat → Nat → Bool :=
  List.rec k (fun e _ next o t h q => next (Nat.lor o e) (Nat.lor t (Nat.land o e)) (Nat.lor h (Nat.land t e))
      (Nat.lor q (Nat.land h e))) es

/-- One mask more, for one of the four numbers. -/
theorem more {p x e n k b : Nat} (hp : p.testBit b = true ↔ k ≤ n) (hx : x.testBit b = true ↔ k + 1 ≤ n) :
    (Nat.lor x (Nat.land p e)).testBit b = true ↔ k + 1 ≤ n + if e.testBit b = true then 1 else 0 := by
  rw [lor_bit, land_bit, hx, hp]
  cases e.testBit b with
  | false => rw [ite_eq_right Bool.false_ne_true]; exact ⟨fun h => h.elim id fun h => (Bool.false_ne_true h.2).elim,
        .inl⟩
  | true => rw [ite_eq_left rfl]; exact
        ⟨fun h => h.elim (fun h => by omega) fun h => by have h := h.1; omega, fun h => .inr ⟨by omega, rfl⟩⟩

theorem one_more {x e n b : Nat} (hx : x.testBit b = true ↔ 1 ≤ n) :
    (Nat.lor x e).testBit b = true ↔ 1 ≤ n + if e.testBit b = true then 1 else 0 := by
  rw [lor_bit, hx]
  cases e.testBit b with
  | false => rw [ite_eq_right Bool.false_ne_true]; exact ⟨fun h => h.elim id fun h => (Bool.false_ne_true h).elim, .inl⟩
  | true => rw [ite_eq_left rfl]; exact ⟨fun _ => by omega, fun _ => .inr rfl⟩

/-- **What the four numbers count.** -/
theorem tally₄_sound {Z : Setup} {k : Nat → Nat → Nat → Nat → Bool} {b : Nat} : ∀ {l : List Word} {o t h q n : Nat},
    (o.testBit b = true ↔ 1 ≤ n) ∧ (t.testBit b = true ↔ 2 ≤ n) ∧ (h.testBit b = true ↔ 3 ≤ n) ∧
        (q.testBit b = true ↔ 4 ≤ n) →
    tally₄ k (l.map (mask Z)) o t h q = true →
    ∃ o t h q, k o t h q = true ∧ (o.testBit b = true ↔ 1 ≤ n + load Z b l) ∧
        (t.testBit b = true ↔ 2 ≤ n + load Z b l) ∧
      (h.testBit b = true ↔ 3 ≤ n + load Z b l) ∧ (q.testBit b = true ↔ 4 ≤ n + load Z b l)
  | [], o, t, h, q, _, c, e => ⟨o, t, h, q, e, c⟩
  | g :: l, o, t, h, q, n, ⟨c₁, c₂, c₃, c₄⟩, e => by
    obtain ⟨o', t', h', q', e, c⟩ := tally₄_sound (l := l) ⟨one_more (e := mask Z g) c₁, more c₁ c₂, more c₂ c₃,
        more c₃ c₄⟩ e
    refine ⟨o', t', h', q', e, ?_⟩
    rw [load_cons, ← Nat.add_assoc]; exact c

/-- The words of a table. -/
noncomputable def wordsOf (word : Nat → Word) (size n : Nat) : List Word :=
    ((List.range size).filter (Nat.testBit n)).map word

/-- **Whether the table with these bits lacks just the lists `gone`**, at most two of them for a demand. For each demand
the number of its words is one more than that of its lists. The demands have the numbers above `0`. -/
noncomputable def stands (Z : Setup) (word : Nat → Word) (gone : List Word) (n : Nat) : Bool :=
  (Nat.testBit n 0 && gone.all fun g => !Nat.testBit n (code Z g)) &&
  tally₄ (fun o t h q => tally₄ (fun o' t' h' _ => (fun all => Nat.beq (Nat.land o all) all &&
      (Nat.beq (Nat.land t all) (Nat.land o' all) &&
      (Nat.beq (Nat.land h all) (Nat.land t' all) && (Nat.beq (Nat.land q all) 0 && Nat.beq (Nat.land h' all) 0))))
      (Nat.xor (ones Z.size) 1)) (gone.map (mask Z)) 0 0 0 0)
    (((List.range Z.size).filter (Nat.testBit n)).map (forced fun n => mask Z (word n))) 0 0 0 0

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {gone : List Word}
    (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs)
variable {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

include G at_ in
theorem mem_wordsOf {n : Nat} {w : Word} : w ∈ wordsOf word Z.size n ↔ w ∈ Z.words ∧ n.testBit (Z.code w) = true := by
  unfold wordsOf
  rw [List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc, b⟩ := List.mem_filter.mp hc
    have a := at_ c (List.mem_range.mp hc)
    exact ⟨List.mem_of_getElem? a, by rw [Learn.code_at G a]; exact b⟩
  · rintro ⟨hw, b⟩
    have lt := code_lt G hw
    exact ⟨Z.code w, List.mem_filter.mpr ⟨List.mem_range.mpr lt, b⟩,
      code_inj G (List.mem_of_getElem? (at_ _ lt)) hw (Learn.code_at G (at_ _ lt))⟩

include G hl hg at_ in
/-- **Then it is such a table.** -/
theorem stands_sound (e₀ : word 0 = []) {n : Nat} (h : stands Z word gone n = true) : Lacks
    (wordsOf word Z.size n) gone Z.xs := by
  have mem {w : Word} := mem_wordsOf G at_ (n := n) (w := w)
  obtain ⟨h, c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨z, no⟩ := Bool.and_eq_true_iff.mp h
  have clean : ∀ v ∈ wordsOf word Z.size n, v.Nodup ∧ ∀ x ∈ v, x ∈ Z.xs := fun v hv =>
    ⟨(G.only v (mem.mp hv).1).1, (G.only v (mem.mp hv).1).2.1⟩
  have zero : Z.code [] = 0 ∧ 0 < Z.size := by
    have m := word_of G hl List.nodup_nil (List.forall_mem_nil fun x => x ∈ Z.xs)
    have lt : 0 < Z.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (code_lt G m)
    exact ⟨e₀ ▸ Learn.code_at G (at_ 0 lt), lt⟩
  refine ⟨mem.mpr ⟨word_of G hl List.nodup_nil (List.forall_mem_nil _), by rw [zero.1]; exact z⟩, ?_, fun v hv =>
      (clean v hv).1,
    fun v hv => (clean v hv).2, fun g hg' hw => ?_, fun m hm u hu hs => ?_⟩
  · refine List.pairwise_map.mpr ((Reuse.nodup_range _).sublist List.filter_sublist |>.imp_of_mem fun
        {a b} ha hb ne e => ne ?_)
    have lt {a : Nat} (h : a ∈ (List.range Z.size).filter (Nat.testBit n)) := at_ a
        (List.mem_range.mp (List.mem_filter.mp h).1)
    rw [← Learn.code_at G (lt ha), ← Learn.code_at G (lt hb), e]
  · have := List.all_eq_true.mp no g hg'
    rw [code_eq, (mem.mp hw).2] at this; cases this
  · have hd : m :: u ∈ Z.words := word_of G hl (List.nodup_cons.mpr ⟨fun h => (hs m h).2 rfl, hu⟩)
      (List.forall_mem_cons.mpr ⟨hm, fun x hx => (hs x hx).1⟩)
    have ld {l : List Word} (hc : ∀ v ∈ l, v.Nodup ∧ ∀ x ∈ v, x ∈ Z.xs) : load Z (Z.code (m :: u)) l = serving m u l :=
        by
      unfold load serving
      refine congrArg _ (List.filter_congr fun v hv => ?_)
      exact Bool.eq_iff_iff.mpr ((ask_bit G hd fun m hm => ask_of G hl (hc v hv).1
          (hc v hv).2 hm).trans decide_eq_true_iff.symm)
    rw [← ld clean, ← ld hg]
    have start : ((0 : Nat).testBit (Z.code (m :: u)) = true ↔ 1 ≤ 0) ∧
        ((0 : Nat).testBit (Z.code (m :: u)) = true ↔ 2 ≤ 0) ∧
        ((0 : Nat).testBit (Z.code (m :: u)) = true ↔ 3 ≤ 0) ∧ ((0 : Nat).testBit (Z.code (m :: u)) = true ↔ 4 ≤ 0) :=
            by
      rw [Nat.zero_testBit]; exact ⟨⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩⟩
    rw [show ((List.range Z.size).filter (Nat.testBit n)).map (forced fun n => mask Z (word n)) =
        (wordsOf word Z.size n).map (mask Z) by
      unfold wordsOf; rw [List.map_map]; exact List.map_congr_left fun _ _ => forced_eq] at c
    obtain ⟨o, t, h, q, c, a₁, a₂, a₃, a₄⟩ := tally₄_sound start c
    obtain ⟨o', t', h', q', c, b₁, b₂, b₃, _⟩ := tally₄_sound start c
    rw [Nat.zero_add] at a₁ a₂ a₃ a₄ b₁ b₂ b₃
    obtain ⟨c₁, c⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨c₂, c⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨c₃, c⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨c₄, c₅⟩ := Bool.and_eq_true_iff.mp c
    have pos : Z.code (m :: u) ≠ 0 := fun e => nomatch code_inj G hd (word_of G hl List.nodup_nil
        (List.forall_mem_nil _)) (e.trans zero.1.symm)
    have all : (Nat.xor (ones Z.size) 1).testBit (Z.code (m :: u)) = true := by
      rw [show (Nat.xor (ones Z.size) 1).testBit (Z.code (m :: u)) = ((ones Z.size).testBit (Z.code (m :: u)) ^^
          (1 : Nat).testBit (Z.code (m :: u)))
        from Nat.testBit_xor .., ones_bit, decide_eq_true (code_lt G hd)]
      cases e : (1 : Nat).testBit (Z.code (m :: u)) with
      | false => rfl
      | true => exact (pos (bit_iff.mp (show (bit 0).testBit _ = true from e))).elim
    have same {x y : Nat} (h : Nat.beq (Nat.land x (Nat.xor (ones Z.size) 1))
        (Nat.land y (Nat.xor (ones Z.size) 1)) = true) :
        x.testBit (Z.code (m :: u)) = true ↔ y.testBit (Z.code (m :: u)) = true := by
      have h := congrArg (fun z : Nat => z.testBit (Z.code (m :: u)) = true) (Nat.eq_of_beq_eq_true h)
      exact ⟨fun b => (land_bit.mp ((Iff.of_eq h).mp (land_bit.mpr ⟨b, all⟩))).1, fun b =>
          (land_bit.mp ((Iff.of_eq h).mpr (land_bit.mpr ⟨b, all⟩))).1⟩
    have none_ {x : Nat} (h : Nat.beq (Nat.land x (Nat.xor (ones Z.size) 1)) 0 = true) : ¬ x.testBit
        (Z.code (m :: u)) = true := fun b =>
      land_zero.mp h _ b all
    have c₁ : o.testBit (Z.code (m :: u)) = true := by
      have h := congrArg (fun z : Nat => z.testBit (Z.code (m :: u)) = true) (Nat.eq_of_beq_eq_true c₁)
      exact (land_bit.mp (Iff.of_eq h |>.mpr all)).1
    have c₁ := a₁.mp c₁
    have c₂ := a₂.symm.trans ((same c₂).trans b₁)
    have c₃ := a₃.symm.trans ((same c₃).trans b₂)
    have c₄ := (not_congr a₄).mp (none_ c₄)
    have c₅ := (not_congr b₃).mp (none_ c₅)
    revert c₁ c₂ c₃ c₄ c₅
    generalize load Z (Z.code (m :: u)) (wordsOf word Z.size n) = x
    generalize load Z (Z.code (m :: u)) gone = y
    intro c₁ c₂ c₃ c₄ c₅
    by_cases y₁ : 1 ≤ y
    · have x₂ := c₂.mpr y₁
      by_cases y₂ : 2 ≤ y
      · have := c₃.mpr y₂; omega
      · have := fun h => y₂ (c₃.mp h)
        have := Nat.lt_of_not_le this
        omega
    · have := Nat.lt_of_not_le fun h => y₁ (c₂.mp h)
      omega

end

end Cleap.Trace.Obs.FieldsEnv.Open.Full.Known

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.refutes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.refutes_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.stands_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.stands_sound
