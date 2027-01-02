import Cleap.Bridge.REP192Full

/-!
# Cleap.Bridge.REP203Full: the search of step REP192 for any number of known absent lists (step REP203)

doc/trace/REP203.md; results in doc/reports/REPORT-REP203.md. Step REP192's search is for two absent lists. Its
states have three numbers, so
they count up to three free places of a demand. That is enough for any absent lists of which at most two serve the same demand:
it has one word, and one more for each of them. **`refutes`** checks that, and then runs the same search (`walk`, `branch`, `row`).
**`refutes_sound`**: if the search ends, no table lacks just these lists.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Full.Any

open Absent (Word)
open Reuse (Setup inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)
open Several (forced forced_eq)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-- The bits that at least one, two and three of the masks have, for the rest of a computation. -/
noncomputable def tally (k : Nat → Nat → Nat → Bool) (es : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec k (fun e _ next o t h => next (Nat.lor o e) (Nat.lor t (Nat.land o e)) (Nat.lor h (Nat.land t e))) es

/-- **Whether the certificate refutes a table without the lists `gone`**, and at most two of them serve the same demand. -/
noncomputable def refutes (Z : Setup) (word : Nat → Word) (gone : List Word) (cs : List Nat) : Bool :=
  tally (fun o t h => (Nat.beq (Nat.land h (ones Z.size)) 0).and (walk (forced (row Z word)) cs
    (branch (Nat.xor o (Nat.land o (ones Z.size))) (Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land o (ones Z.size)))
      (Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land t (ones Z.size))) [forced (fun n => mask Z (word n)) 0] .nil)))
    (gone.map (mask Z)) 0 0 0

/-- How many words can have the bit, if the lists `gone` are absent. -/
noncomputable def room (Z : Setup) (gone : List Word) (b : Nat) : Nat :=
  if b < Z.size then 1 + load Z b gone else 1 - load Z b gone

/-- What a state says: it has some words of the table, and its numbers tell how much room is left. -/
def Fits (Z : Setup) (ws : List Word) (gone : List Word) (f s r : Nat) : Prop :=
  ∃ H : List Word, H.Nodup ∧ (∀ v ∈ H, v ∈ ws) ∧ ∀ b < Z.size + Z.size, (f.testBit b = true ↔ room Z gone b ≤ load Z b H) ∧
    (s.testBit b = true ↔ room Z gone b ≤ load Z b H + 1) ∧ (r.testBit b = true ↔ room Z gone b ≤ load Z b H + 2)

/-- **What the three numbers count.** -/
theorem tally_sound {Z : Setup} {k : Nat → Nat → Nat → Bool} : ∀ {gone : List Word} {o t h : Nat} {n : Nat → Nat},
    (∀ b, (o.testBit b = true ↔ 1 ≤ n b) ∧ (t.testBit b = true ↔ 2 ≤ n b) ∧ (h.testBit b = true ↔ 3 ≤ n b)) →
    tally k (gone.map (mask Z)) o t h = true →
    ∃ o t h, k o t h = true ∧ ∀ b, (o.testBit b = true ↔ 1 ≤ n b + load Z b gone) ∧
      (t.testBit b = true ↔ 2 ≤ n b + load Z b gone) ∧ (h.testBit b = true ↔ 3 ≤ n b + load Z b gone)
  | [], o, t, h, _, c, e => ⟨o, t, h, e, c⟩
  | g :: gone, o, t, h, n, c, e => by
    have step : ∀ b, ((Nat.lor o (mask Z g)).testBit b = true ↔ 1 ≤ n b + if (mask Z g).testBit b = true then 1 else 0) ∧
        ((Nat.lor t (Nat.land o (mask Z g))).testBit b = true ↔ 2 ≤ n b + if (mask Z g).testBit b = true then 1 else 0) ∧
        ((Nat.lor h (Nat.land t (mask Z g))).testBit b = true ↔ 3 ≤ n b + if (mask Z g).testBit b = true then 1 else 0) := fun b => by
      obtain ⟨c₁, c₂, c₃⟩ := c b
      rw [lor_bit, lor_bit, lor_bit, land_bit, land_bit, c₁, c₂, c₃]
      cases (mask Z g).testBit b with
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
    rw [load_cons, ← Nat.add_assoc]; exact c' b

section
variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long)
variable {ws : List Word} {gone : List Word} (S : Lacks ws gone Z.xs) (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs)

include G hl hg S

theorem load_serving {m : Nat} {u : Word} (hd : m :: u ∈ Z.words) {l : List Word} (h : ∀ v ∈ l, v ∈ ws ∨ v ∈ gone) :
    load Z (Z.code (m :: u)) l = serving m u l := by
  unfold load serving
  refine congrArg _ (List.filter_congr fun v hv => ?_)
  have cv : ∀ m ∈ Z.xs, m :: without m v ∈ Z.words := fun m hm => (h v hv).elim
    (fun h => ask_of G hl (S.nodup v h) (S.over v h) hm) fun h => ask_of G hl (hg v h).1 (hg v h).2 hm
  exact Bool.eq_iff_iff.mpr ((ask_bit G hd cv).trans decide_eq_true_iff.symm)

/-- **No bit has more words than there is room for.** -/
theorem most {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws) {b : Nat} {v : Word} (hv : v ∈ H) (h : (mask Z v).testBit b = true) :
    load Z b H ≤ room Z gone b := by
  have cv {v : Word} (h : v ∈ ws) (m : Nat) (hm : m ∈ Z.xs) := ask_of G hl (S.nodup v h) (S.over v h) hm
  obtain ⟨_, low, high⟩ := mask_lt G (Pairs.in_words G S hl (hs v hv)) (cv (hs v hv)) h
  unfold room
  by_cases c : b < Z.size
  · rw [ite_eq_left c]
    obtain ⟨m, u, hd, rfl⟩ := low c
    obtain ⟨n, o, _⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp n
    rw [load_serving G hl S hg hd fun v h => .inl (hs v h), load_serving G hl S hg hd fun v h => .inr h]
    exact S.most hn hs (o m List.mem_cons_self) hu fun x hx => ⟨o x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
  · rw [ite_eq_right c]
    obtain ⟨w, hw, rfl⟩ := high c
    have own {x : Word} (hx : x ∈ ws) := own_bit G (Pairs.in_words G S hl hx) hw (cv hx)
    obtain rfl := (own (hs v hv)).mp h
    have none_ : load Z (Z.size + Z.code v) gone = 0 := by
      refine List.length_eq_zero_iff.mpr ?_
      match e : gone.filter fun x => (mask Z x).testBit (Z.size + Z.code v) with
      | [] => rfl
      | g :: _ =>
        obtain ⟨hg', b⟩ := List.mem_filter.mp (e ▸ List.mem_cons_self : g ∈ gone.filter fun x => (mask Z x).testBit (Z.size + Z.code v))
        have := (own_bit G (word_of G hl (hg g hg').1 (hg g hg').2) hw fun m hm => ask_of G hl (hg g hg').1 (hg g hg').2 hm).mp b
        exact (S.absent g hg' (this ▸ hs v hv)).elim
    rw [none_]
    exact length_le_of_nodup (xs := [v]) (hn.sublist List.filter_sublist) fun x hx =>
      List.mem_singleton.mpr ((own (hs x (List.mem_filter.mp hx).1)).mp (List.mem_filter.mp hx).2)

variable (few : ∀ b < Z.size, load Z b gone ≤ 2)

include few in
/-- **A new word of the table is never refused**, and the numbers stay right. -/
theorem add {f s r : Nat} {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws)
    (hb : ∀ b < Z.size + Z.size, (f.testBit b = true ↔ room Z gone b ≤ load Z b H) ∧
      (s.testBit b = true ↔ room Z gone b ≤ load Z b H + 1) ∧ (r.testBit b = true ↔ room Z gone b ≤ load Z b H + 2))
    {v : Word} (hv : v ∈ ws) (new : v ∉ H) : Nat.beq (Nat.land f (mask Z v)) 0 = true ∧
      Fits Z ws gone (Nat.lor f (Nat.land (mask Z v) s)) (Nat.lor s (Nat.land (mask Z v) r)) (Nat.lor r (mask Z v)) := by
  have hn' : (v :: H).Nodup := List.nodup_cons.mpr ⟨new, hn⟩
  have hs' : ∀ x ∈ v :: H, x ∈ ws := List.forall_mem_cons.mpr ⟨hv, hs⟩
  have lt {b : Nat} (h : (mask Z v).testBit b = true) := (mask_lt G (Pairs.in_words G S hl hv)
    (fun m hm => ask_of G hl (S.nodup v hv) (S.over v hv) hm) h).1
  have le {b : Nat} (h : (mask Z v).testBit b = true) : load Z b H + 1 ≤ room Z gone b := by
    have := most G hl S hg hn' hs' List.mem_cons_self h
    rw [load_cons, ite_eq_left h] at this
    omega
  refine ⟨land_zero.mpr fun b h₁ h₂ => ?_, v :: H, hn', hs', fun b hb' => ?_⟩
  · have := (hb b (lt h₂)).1.mp h₁
    have := le h₂
    omega
  · obtain ⟨h₁, h₂, h₃⟩ := hb b hb'
    rw [lor_bit, lor_bit, lor_bit, land_bit, land_bit, h₁, h₂, h₃, load_cons]
    cases e : (mask Z v).testBit b with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, Nat.zero_add]
      exact ⟨⟨fun h => h.elim id fun h => (Bool.false_ne_true h.1).elim, .inl⟩,
        ⟨fun h => h.elim id fun h => (Bool.false_ne_true h.1).elim, .inl⟩,
        ⟨fun h => h.elim id fun h => (Bool.false_ne_true h).elim, .inl⟩⟩
    | true =>
      have := le e
      rw [ite_eq_left rfl]
      refine ⟨⟨fun h => ?_, fun h => .inr ⟨rfl, ?_⟩⟩, ⟨fun h => ?_, fun h => .inr ⟨rfl, ?_⟩⟩, ⟨fun _ => ?_, fun _ => .inr rfl⟩⟩
      · exact h.elim (fun h => by omega) fun h => by have h := h.2; omega
      · omega
      · exact h.elim (fun h => by omega) fun h => by have h := h.2; omega
      · omega
      · have : room Z gone b ≤ 3 := by
          unfold room
          by_cases c : b < Z.size
          · have := few b c; rw [ite_eq_left c]; omega
          · rw [ite_eq_right c]; omega
        omega

variable {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

include at_ few

/-- **A step loses no table.** -/
theorem step_sound {f s r c : Nat} (h : Fits Z ws gone f s r) (free : Nat.beq (Nat.land f (bit c)) 0 = true) (t : Stack) :
    (branch f s r (forced (row Z word) c) t).Has (Fits Z ws gone) := by
  obtain ⟨H, hn, hs, hb⟩ := h
  rw [forced_eq]
  have same_ : (branch f s r [0] t).Has (Fits Z ws gone) := by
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
      show (branch f s r ((u :: ins m u).map _) t).Has _
      obtain ⟨n, o, _⟩ := G.only _ hd
      obtain ⟨hmu, hu⟩ := List.nodup_cons.mp n
      have less : load Z c H < room Z gone c := by
        refine Nat.lt_of_not_le fun le => ?_
        have := (hb c (by omega)).1.mpr le
        exact (land_zero.mp free c this (bit_iff.mpr rfl)).elim
      unfold room at less
      rw [ite_eq_left lt, ← hc, load_serving G hl S hg hd fun v h => .inl (hs v h), load_serving G hl S hg hd fun v h => .inr h,
        ← S.quota m (o m List.mem_cons_self) u hu fun x hx => ⟨o x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩] at less
      have ex : ∃ v ∈ ws, without m v = u ∧ v ∉ H := by
        have key : ∀ {l : List Word}, l.Nodup → (∀ v ∈ l, v ∈ ws ∧ without m v = u) → serving m u H < l.length →
            ∃ v ∈ ws, without m v = u ∧ v ∉ H := fun {l} hn hm lt => by
          cases e : l.any fun v => !decide (v ∈ H) with
          | false =>
            exfalso
            refine Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (length_le_of_nodup
              (xs := H.filter fun v => decide (without m v = u)) hn fun v hv => List.mem_filter.mpr ⟨?_, decide_eq_true (hm v hv).2⟩))
            refine Decidable.byContradiction fun no => ?_
            rw [List.any_eq_true.mpr ⟨v, hv, by rw [decide_eq_false no]; rfl⟩] at e; cases e
          | true =>
            obtain ⟨v, hv, e⟩ := List.any_eq_true.mp e
            exact ⟨v, (hm v hv).1, (hm v hv).2, fun h => by rw [decide_eq_true h] at e; cases e⟩
        exact key (S.distinct.sublist (List.filter_sublist (p := fun v => decide (without m v = u))))
          (fun v hv => ⟨(List.mem_filter.mp hv).1, of_decide_eq_true (List.mem_filter.mp hv).2⟩) less
      obtain ⟨v, hv, e, new⟩ := ex
      obtain ⟨free, fits⟩ := add G hl S hg few hn hs hb hv new
      refine branch_new free fits (List.mem_map.mpr ⟨v, ?_, ?_⟩)
      · rw [ins_eq]; exact e ▸ mem_inserts (S.nodup v hv)
      · show forced (fun n => mask Z (word n)) (code Z v) = _
        rw [code_eq]; exact kept G at_ (Pairs.in_words G S hl hv)

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound : ∀ {cs : List Nat} {st : Stack}, walk (forced (row Z word)) cs st = true → ¬ st.Has (Fits Z ws gone)
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons f s r t, h => by
    replace h : (when% (Nat.beq (Nat.land f (bit c)) 0)
      (walk (forced (row Z word)) cs (branch f s r (forced (row Z word) c) t)) false : Bool) = true := h
    cases free : Nat.beq (Nat.land f (bit c)) 0 with
    | false => rw [free] at h; cases h
    | true =>
      rw [free] at h
      rintro (hs | hs)
      · exact walk_sound h (step_sound G hl S hg few at_ hs free t)
      · exact walk_sound h (branch_old hs)

omit hg few in
/-- **If the search ends, no table lacks just the lists `gone`.** -/
theorem refutes_sound (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) {cs : List Nat} (e₀ : Z.code [] = 0)
    (h : refutes Z word gone cs = true) : False := by
  obtain ⟨o, t, u, h, c⟩ := tally_sound (n := fun _ => 0) (fun b => by
    rw [Nat.zero_testBit]
    exact ⟨⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩⟩) h
  obtain ⟨three, h⟩ := Bool.and_eq_true_iff.mp h
  have few : ∀ b < Z.size, load Z b gone ≤ 2 := fun b hb => Nat.le_of_not_lt fun l =>
    land_zero.mp three b ((c b).2.2.mpr (by omega)) (ones_bit.trans (decide_eq_true hb))
  refine walk_sound G hl S hg few at_ h ?_
  have start : ∀ b < Z.size + Z.size, ((Nat.xor o (Nat.land o (ones Z.size))).testBit b = true ↔ room Z gone b ≤ load Z b []) ∧
      ((Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land o (ones Z.size))).testBit b = true ↔ room Z gone b ≤ load Z b [] + 1) ∧
      ((Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land t (ones Z.size))).testBit b = true ↔
        room Z gone b ≤ load Z b [] + 2) := fun b hb => by
    have x (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
    have n (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
    have all : (ones (Nat.add Z.size Z.size)).testBit b = true := ones_bit.trans (decide_eq_true hb)
    have l₀ : load Z b [] = 0 := rfl
    obtain ⟨c₁, c₂, _⟩ := c b
    rw [Nat.zero_add] at c₁ c₂
    unfold room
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
  obtain ⟨free, fits⟩ := add G hl S hg few List.nodup_nil (List.forall_mem_nil _) start S.empty (List.not_mem_nil)
  refine branch_new free fits (List.mem_singleton.mpr ?_)
  have := kept G at_ (Pairs.in_words G S hl S.empty)
  rw [e₀] at this
  exact this.symm

end

end Cleap.Trace.Obs.FieldsEnv.Open.Full.Any
