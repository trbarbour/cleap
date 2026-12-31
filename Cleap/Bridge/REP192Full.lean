import Cleap.Bridge.REP186Fast

/-!
# Cleap.Bridge.REP192Full: a search for two known absent lists (step REP192)

doc/trace/REP192.md; results in doc/reports/REPORT-REP192.md. A table lacks two given lists `p` and `q`. So each demand has one word, and one
more for each of the two that serves it. A state of the search has some words of the table. It is three numbers, and each demand has a
bit in them:

* `f`: the demand is full, so no other word serves it;
* `s`: it has room for one more word at most;
* `r`: it has room for two more at most.

There is also a bit for each word itself, which is full if the word is known, and from the start for `p` and `q`. The *mask* of a word
has the bits of its demands and its own. So a word can be new exactly if its mask shares no bit with `f`, and one step updates all demands
of the word at once. Steps REP151B and REP186 look at them one by one, because their absent lists can be open.

**`refutes`** is the search. A certificate is a list of demands, and nothing relies on it: at a demand that isn't full, some word is new.
**`refutes_sound`**: if the search ends, there is no such table.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Full

open Absent (Word)
open Reuse (Setup inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)
open Several (forced forced_eq)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The search -/

/-- The states still to be refuted. -/
inductive Stack where
  /-- None. -/
  | nil : Stack
  /-- One more. -/
  | cons : Nat → Nat → Nat → Stack → Stack

/-- One state for each mask of a word that can be new. -/
noncomputable def branch (f s r : Nat) (es : List Nat) (t : Stack) : Stack :=
  List.rec t (fun e _ t => when% (Nat.beq (Nat.land f e) 0)
    (.cons (Nat.lor f (Nat.land e s)) (Nat.lor s (Nat.land e r)) (Nat.lor r e) t) t) es

/-- **The search.** It ends well if no state is left. -/
noncomputable def walk (rows : Nat → List Nat) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => Stack.rec true (fun _ _ _ _ _ => false) st)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun f s r t _ =>
      when% (Nat.beq (Nat.land f (bit c)) 0) (next (branch f s r (rows c) t)) false) st) cs

/-- The mask of a word. -/
noncomputable def mask (Z : Setup) (w : Word) : Nat := (entry Z 0 w).mask

/-- The masks of the words that serve the demand with a number. If there is none, the mask `0`, which changes no state. -/
noncomputable def row (Z : Setup) (word : Nat → Word) (n : Nat) : List Nat :=
  when% (Nat.blt n Z.size) (List.rec [0] (fun m u _ => (u :: ins m u).map fun v => forced (fun n => mask Z (word n)) (code Z v)) (word n)) [0]

/-- All bits below `n`. -/
def ones (n : Nat) : Nat := Nat.pred (Nat.pow 2 n)

/-- The state with the empty word, from the masks of the two absent lists. -/
noncomputable def begin_ (Z : Setup) (word : Nat → Word) (a b : Nat) : Stack :=
  (fun low all => branch (Nat.xor (Nat.lor a b) (Nat.land (Nat.lor a b) low)) (Nat.xor all (Nat.land (Nat.lor a b) low))
    (Nat.xor all (Nat.land (Nat.land a b) low)) [forced (fun n => mask Z (word n)) 0] .nil) (ones Z.size) (ones (Nat.add Z.size Z.size))

/-- **Whether the certificate refutes a table without `p` and `q`.** -/
noncomputable def refutes (Z : Setup) (word : Nat → Word) (p q : Word) (cs : List Nat) : Bool :=
  walk (forced (row Z word)) cs (begin_ Z word (mask Z p) (mask Z q))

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
noncomputable def load (Z : Setup) (b : Nat) (l : List Word) : Nat := (l.filter fun v => (mask Z v).testBit b).length

theorem load_cons {Z : Setup} {b : Nat} {v : Word} {l : List Word} :
    load Z b (v :: l) = (if (mask Z v).testBit b = true then 1 else 0) + load Z b l := by
  unfold load
  cases e : (mask Z v).testBit b with
  | true => rw [List.filter_cons, ite_eq_left e, ite_eq_left rfl, List.length_cons, Nat.add_comm]
  | false => rw [List.filter_cons, ite_eq_right (by rw [e]; exact Bool.false_ne_true), ite_eq_right Bool.false_ne_true, Nat.zero_add]

/-- How many words can have the bit, if `p` and `q` are absent. -/
noncomputable def room (Z : Setup) (p q : Word) (b : Nat) : Nat :=
  if b < Z.size then 1 + load Z b [p, q] else 1 - load Z b [p, q]

/-- What a state says: it has some words of the table, and its numbers tell how much room is left. -/
def Fits (Z : Setup) (ws : List Word) (p q : Word) (f s r : Nat) : Prop :=
  ∃ H : List Word, H.Nodup ∧ (∀ v ∈ H, v ∈ ws) ∧ ∀ b < Z.size + Z.size, (f.testBit b = true ↔ room Z p q b ≤ load Z b H) ∧
    (s.testBit b = true ↔ room Z p q b ≤ load Z b H + 1) ∧ (r.testBit b = true ↔ room Z p q b ≤ load Z b H + 2)

/-- One of the states says something true. -/
def Stack.Has (P : Nat → Nat → Nat → Prop) : Stack → Prop
  | .nil => False
  | .cons f s r t => P f s r ∨ Has P t

theorem branch_old {P : Nat → Nat → Nat → Prop} {f s r : Nat} {t : Stack} (h : t.Has P) : ∀ {es : List Nat}, (branch f s r es t).Has P
  | [] => h
  | e :: es => by
    show Stack.Has P (when% (Nat.beq (Nat.land f e) 0) (.cons _ _ _ (branch f s r es t)) (branch f s r es t))
    cases Nat.beq (Nat.land f e) 0 with
    | true => exact .inr (branch_old h)
    | false => exact branch_old h

theorem branch_new {P : Nat → Nat → Nat → Prop} {f s r e : Nat} {t : Stack} (free : Nat.beq (Nat.land f e) 0 = true)
    (h : P (Nat.lor f (Nat.land e s)) (Nat.lor s (Nat.land e r)) (Nat.lor r e)) : ∀ {es : List Nat}, e ∈ es → (branch f s r es t).Has P
  | e' :: es, he => by
    show Stack.Has P (when% (Nat.beq (Nat.land f e') 0) (.cons _ _ _ (branch f s r es t)) (branch f s r es t))
    rcases List.mem_cons.mp he with rfl | he
    · rw [free]; exact .inl h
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

variable {ws : List Word} {p q : Word} (S : Lacks ws [p, q] Z.xs) (hg : ∀ g ∈ [p, q], g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs)

include G hl hg S

theorem load_serving {m : Nat} {u : Word} (hd : m :: u ∈ Z.words) {l : List Word} (h : ∀ v ∈ l, v ∈ ws ∨ v ∈ [p, q]) :
    load Z (Z.code (m :: u)) l = serving m u l := by
  unfold load serving
  refine congrArg _ (List.filter_congr fun v hv => ?_)
  have cv : ∀ m ∈ Z.xs, m :: without m v ∈ Z.words := fun m hm => (h v hv).elim
    (fun h => ask_of G hl (S.nodup v h) (S.over v h) hm) fun h => ask_of G hl (hg v h).1 (hg v h).2 hm
  exact Bool.eq_iff_iff.mpr ((ask_bit G hd cv).trans decide_eq_true_iff.symm)

/-- **No bit has more words than there is room for.** -/
theorem most {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws) {b : Nat} {v : Word} (hv : v ∈ H) (h : (mask Z v).testBit b = true) :
    load Z b H ≤ room Z p q b := by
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
    have none_ : load Z (Z.size + Z.code v) [p, q] = 0 := by
      refine List.length_eq_zero_iff.mpr ?_
      match e : [p, q].filter fun x => (mask Z x).testBit (Z.size + Z.code v) with
      | [] => rfl
      | g :: _ =>
        obtain ⟨hg', b⟩ := List.mem_filter.mp (e ▸ List.mem_cons_self : g ∈ [p, q].filter fun x => (mask Z x).testBit (Z.size + Z.code v))
        have := (own_bit G (word_of G hl (hg g hg').1 (hg g hg').2) hw fun m hm => ask_of G hl (hg g hg').1 (hg g hg').2 hm).mp b
        exact (S.absent g hg' (this ▸ hs v hv)).elim
    rw [none_]
    exact length_le_of_nodup (xs := [v]) (hn.sublist List.filter_sublist) fun x hx =>
      List.mem_singleton.mpr ((own (hs x (List.mem_filter.mp hx).1)).mp (List.mem_filter.mp hx).2)

/-- **A new word of the table is never refused**, and the numbers stay right. -/
theorem add {f s r : Nat} {H : List Word} (hn : H.Nodup) (hs : ∀ v ∈ H, v ∈ ws)
    (hb : ∀ b < Z.size + Z.size, (f.testBit b = true ↔ room Z p q b ≤ load Z b H) ∧
      (s.testBit b = true ↔ room Z p q b ≤ load Z b H + 1) ∧ (r.testBit b = true ↔ room Z p q b ≤ load Z b H + 2))
    {v : Word} (hv : v ∈ ws) (new : v ∉ H) : Nat.beq (Nat.land f (mask Z v)) 0 = true ∧
      Fits Z ws p q (Nat.lor f (Nat.land (mask Z v) s)) (Nat.lor s (Nat.land (mask Z v) r)) (Nat.lor r (mask Z v)) := by
  have hn' : (v :: H).Nodup := List.nodup_cons.mpr ⟨new, hn⟩
  have hs' : ∀ x ∈ v :: H, x ∈ ws := List.forall_mem_cons.mpr ⟨hv, hs⟩
  have lt {b : Nat} (h : (mask Z v).testBit b = true) := (mask_lt G (Pairs.in_words G S hl hv)
    (fun m hm => ask_of G hl (S.nodup v hv) (S.over v hv) hm) h).1
  have le {b : Nat} (h : (mask Z v).testBit b = true) : load Z b H + 1 ≤ room Z p q b := by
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
      · have : room Z p q b ≤ 3 := by
          have : load Z b [p, q] ≤ 2 := List.length_filter_le _ _
          unfold room
          by_cases c : b < Z.size
          · rw [ite_eq_left c]; omega
          · rw [ite_eq_right c]; omega
        omega

variable {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

omit S hl hg in
include at_ in
theorem kept {v : Word} (hv : v ∈ Z.words) : forced (fun n => mask Z (word n)) (Z.code v) = mask Z v := by
  have lt := code_lt G hv
  have e : word (Z.code v) = v := code_inj G (List.mem_of_getElem? (at_ _ lt)) hv (Learn.code_at G (at_ _ lt))
  rw [forced_eq, e]

include at_

/-- **A step loses no table.** -/
theorem step_sound {f s r c : Nat} (h : Fits Z ws p q f s r) (free : Nat.beq (Nat.land f (bit c)) 0 = true) (t : Stack) :
    (branch f s r (forced (row Z word) c) t).Has (Fits Z ws p q) := by
  obtain ⟨H, hn, hs, hb⟩ := h
  rw [forced_eq]
  have same_ : (branch f s r [0] t).Has (Fits Z ws p q) := by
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
      have less : load Z c H < room Z p q c := by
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
      obtain ⟨free, fits⟩ := add G hl S hg hn hs hb hv new
      refine branch_new free fits (List.mem_map.mpr ⟨v, ?_, ?_⟩)
      · rw [ins_eq]; exact e ▸ mem_inserts (S.nodup v hv)
      · show forced (fun n => mask Z (word n)) (code Z v) = _
        rw [code_eq]; exact kept G at_ (Pairs.in_words G S hl hv)

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound : ∀ {cs : List Nat} {st : Stack}, walk (forced (row Z word)) cs st = true → ¬ st.Has (Fits Z ws p q)
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons f s r t, h => by
    replace h : (when% (Nat.beq (Nat.land f (bit c)) 0) (walk (forced (row Z word)) cs (branch f s r (forced (row Z word) c) t)) false : Bool) =
      true := h
    cases free : Nat.beq (Nat.land f (bit c)) 0 with
    | false => rw [free] at h; cases h
    | true =>
      rw [free] at h
      rintro (hs | hs)
      · exact walk_sound h (step_sound G hl S hg at_ hs free t)
      · exact walk_sound h (branch_old hs)

omit hg in
/-- **If the search ends, no table lacks just `p` and `q`.** -/
theorem refutes_sound (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ Z.xs) (oq : ∀ x ∈ q, x ∈ Z.xs) {cs : List Nat}
    (e₀ : Z.code [] = 0) (h : refutes Z word p q cs = true) : False := by
  have hg : ∀ g ∈ [p, q], g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs :=
    List.forall_mem_cons.mpr ⟨⟨hp, op⟩, List.forall_mem_cons.mpr ⟨⟨hq, oq⟩, List.forall_mem_nil _⟩⟩
  refine walk_sound G hl S hg at_ h ?_
  have start : ∀ b < Z.size + Z.size,
      ((Nat.xor (Nat.lor (mask Z p) (mask Z q)) (Nat.land (Nat.lor (mask Z p) (mask Z q)) (ones Z.size))).testBit b = true ↔
        room Z p q b ≤ load Z b []) ∧
      ((Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land (Nat.lor (mask Z p) (mask Z q)) (ones Z.size))).testBit b = true ↔
        room Z p q b ≤ load Z b [] + 1) ∧
      ((Nat.xor (ones (Nat.add Z.size Z.size)) (Nat.land (Nat.land (mask Z p) (mask Z q)) (ones Z.size))).testBit b = true ↔
        room Z p q b ≤ load Z b [] + 2) := fun b hb => by
    have x (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
    have o (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
    have n (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
    have all : (ones (Nat.add Z.size Z.size)).testBit b = true := ones_bit.trans (decide_eq_true hb)
    have l₀ : load Z b [] = 0 := rfl
    have l₂ : load Z b [p, q] = (if (mask Z p).testBit b = true then 1 else 0) + ((if (mask Z q).testBit b = true then 1 else 0) + 0) := by
      rw [load_cons, load_cons]; rfl
    unfold room
    rw [x, x, x, n, n, n, o, all, ones_bit, l₀, l₂]
    by_cases c : b < Z.size
    · rw [decide_eq_true c, ite_eq_left c]
      cases (mask Z p).testBit b <;> cases (mask Z q).testBit b <;> decide
    · rw [decide_eq_false c, ite_eq_right c]
      cases (mask Z p).testBit b <;> cases (mask Z q).testBit b <;> decide
  obtain ⟨free, fits⟩ := add G hl S hg List.nodup_nil (List.forall_mem_nil _) start S.empty (List.not_mem_nil)
  refine branch_new free fits (List.mem_singleton.mpr ?_)
  have := kept G at_ (Pairs.in_words G S hl S.empty)
  rw [e₀] at this
  exact this.symm

end

end Cleap.Trace.Obs.FieldsEnv.Open.Full
