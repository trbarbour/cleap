import Cleap.Bridge.REP72Search

/-!
# Cleap.Bridge.REP111Free: a search among the tables that don't have a given pattern (step REP111)

doc/TASK-LEAN-AFTER-1033.md; doc/REVIEW-LEAN-AFTER-1033.md; doc/DESIGN.md D24, D33, Q22. The search of step REP72 ends a
branch where a refuted set of words is there, under any names of the letters. Here it may also end one where a *pattern* is
there, although some tables have it. What it shows then is that each table has the pattern under some names.

* `named`: the words of a list under other names, read backwards if the flag is set.
* **`Free P n F`**: the table `F` has the words `P` under no names. `Free.names`: this stays true under other names.
* `run_on`, `tables_on`: the search of step REP72 for one table, with premises about this table only.
* **`has_pattern`**: if the items of step REP72 are accepted with the pattern among the refuted sets, and the last one is
  about words that each table has, then no table is without the pattern.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Reuse

open Bij

/-- The words under other names, read backwards if the flag is set. -/
def named (σ : Nat → Nat) (back : Bool) (w : List Nat) : List Nat := bif back then (w.map σ).reverse else w.map σ

/-- Names for the letters below `n`: they are different, and below `n` too. -/
structure Names (n : Nat) (σ : Nat → Nat) : Prop where
  inj : ∀ x ∈ List.range n, ∀ y ∈ List.range n, σ x = σ y → x = y
  sub : ∀ x ∈ List.range n, σ x ∈ List.range n

/-- **The table has the words `P` under no names.** -/
def Free (P : List (List Nat)) (n : Nat) (F : List Nat → Prop) : Prop :=
  ∀ σ, Names n σ → ∀ back, ¬ ∀ w ∈ P, F (named σ back w)

/-- No table without the pattern has these words. -/
def Off (P : List (List Nat)) (n : Nat) (ws : List (List Nat)) : Prop :=
  ∀ F, Fam (List.range n) F → Free P n F → ¬ ∀ w ∈ ws, F w

theorem Names.comp {n : Nat} {σ τ : Nat → Nat} (h : Names n σ) (h' : Names n τ) : Names n (σ ∘ τ) where
  inj x hx y hy e := h'.inj x hx y hy (h.inj _ (h'.sub x hx) _ (h'.sub y hy) e)
  sub x hx := h.sub _ (h'.sub x hx)

/-- The table under other names. -/
theorem Free.names {P : List (List Nat)} {n : Nat} {F : List Nat → Prop} (h : Free P n F) {σ : Nat → Nat} (hσ : Names n σ)
    (back : Bool) : Free P n fun w => (∀ x ∈ w, x ∈ List.range n) ∧ F (named σ back w) := fun τ hτ back' no => by
  refine h (σ ∘ τ) (hσ.comp hτ) (back ^^ back') fun w hw => ?_
  have := (no w hw).2
  cases back <;> cases back' <;> simpa only [named, Bool.cond_true, Bool.cond_false, List.map_map, List.map_reverse,
    List.reverse_reverse, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false]
    using this

theorem fam_names {n : Nat} {F : List Nat → Prop} (h : Fam (List.range n) F) {σ : Nat → Nat} (hσ : Names n σ) :
    ∀ back, Fam (List.range n) fun w => (∀ x ∈ w, x ∈ List.range n) ∧ F (named σ back w)
  | false => h.onto hσ.inj hσ.sub
  | true => h.back.onto hσ.inj hσ.sub

/-- What no table without the pattern has, none has under other names. -/
theorem Off.names {P ws : List (List Nat)} {n : Nat} (h : Off P n ws) (hw : ∀ w ∈ ws, ∀ x ∈ w, x ∈ List.range n)
    {σ : Nat → Nat} (hσ : Names n σ) (back : Bool) : Off P n (ws.map (named σ back)) := fun _ hF hP hs =>
  h _ (fam_names hF hσ back) (hP.names hσ back) fun w hw' => ⟨hw w hw', hs _ (List.mem_map_of_mem hw')⟩

/-- The pattern itself. -/
theorem off_self (P : List (List Nat)) (n : Nat) : Off P n P := fun F _ hP hs =>
  hP id ⟨fun _ _ _ _ e => e, fun _ h => h⟩ false fun w hw => by
    rw [named, Bool.cond_false, List.map_id]; exact hs w hw

/-- What no table has at all. -/
theorem Known.off {P : List (List Nat)} {b : Nat × List (List Nat)} (h : Known b) : Off P b.1 b.2 :=
  fun F hF _ => h.1 F hF

/-- What a list of accepted items refutes, for use by others. -/
def starts (S : Setup) (its : List Item) : List (Nat × List (List Nat)) := its.map fun it => (S.xs.length, it.start)

/-- The check of `n` items after the first `k`. A long list is checked in parts, as the kernel keeps what it has computed
until a proof is done. -/
def part (S : Setup) (d : Nat) (base : List (Nat × List (List Nat))) (its : List Item) (k n : Nat) : Bool :=
  checkAll S d ((starts S (its.take k)).reverse ++ base) ((its.drop k).take n)

theorem of_take {α : Type} {x : α} {n : Nat} : ∀ {k : Nat} {l : List α}, x ∈ l.take (k + n) →
    x ∈ l.take k ∨ x ∈ (l.drop k).take n
  | 0, l, h => by rw [Nat.zero_add] at h; exact .inr h
  | k + 1, [], h => by rw [List.take_nil] at h; cases h
  | k + 1, y :: l, h => by
    rw [Nat.succ_add_eq_add_succ, Nat.add_succ, List.take_succ_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl List.mem_cons_self
    · exact (of_take h).imp (List.mem_cons_of_mem _) id

theorem part_known {S : Setup} (G : S.Good) (hx : S.xs = List.range S.xs.length) {d : Nat}
    {base : List (Nat × List (List Nat))} {its : List Item} (hb : ∀ b ∈ base, Known b) {k n : Nat}
    (h : part S d base its k n = true) (before : ∀ b ∈ starts S (its.take k), Known b) :
    ∀ b ∈ starts S (its.take (k + n)), Known b := fun b hb' => by
  obtain ⟨it, hi, rfl⟩ := List.mem_map.mp hb'
  rcases of_take hi with hi | hi
  · exact before _ (List.mem_map_of_mem hi)
  · exact all_refuted G hx (fun b h => (List.mem_append.mp h).elim (fun h => before b (List.mem_reverse.mp h)) (hb b)) h it hi

/-! ## The search, for one table -/

section Search

variable {S : Setup} (G : S.Good) {F : List Nat → Prop} (T : Fam S.xs F)

include G T

/-- **The search skips nothing**, as `run_sound`, but the sets `ks` have to be refuted for this table only. -/
theorem run_on {d : Nat} : ∀ {cs st : List Nat} {ks : List (List (List Nat))} {acc sols : List Nat},
    run S S.full (S.rows d) cs st ks acc = some sols →
    (∀ k ∈ ks, (¬ ∀ w ∈ k, F w) ∧ ∀ w ∈ k, w ∈ S.words) → (∃ s ∈ st, Fits S F s) →
    ∃ s ∈ sols, ∀ w ∈ S.words, F w ↔ Holds S s w
  | [], [], _, _, _, _, _, ⟨_, h, _⟩ => nomatch h
  | [], _ :: _, _, _, _, h, _, _ => nomatch h
  | _ :: _, [], _, _, _, h, _, _ => nomatch h
  | c :: cs, s :: st, ks, acc, sols, h, hk, ⟨s', hs', hf⟩ => by
    rcases run_step h with ⟨k, ks', rfl, e, h⟩ | ⟨e, h⟩ | ⟨r, eg, e, h⟩
    · rcases List.mem_cons.mp hs' with rfl | hs'
      · obtain ⟨h₁, h₂⟩ := hk k List.mem_cons_self
        exact (h₁ fun w hw => (hf.there w (h₂ w hw) (has_word e w hw)).1).elim
      · exact run_on h (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) ⟨s', hs', hf⟩
    · rcases List.mem_cons.mp hs' with rfl | hs'
      · exact ⟨s', mem_acc h List.mem_cons_self, holds_iff G T hf e⟩
      · exact run_on h hk ⟨s', hs', hf⟩
    · obtain ⟨d', hd, rfl⟩ := List.mem_map.mp (Tree.of_get eg)
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact run_on h hk (fits_push G T hf hd e st)
      · exact run_on h hk ⟨s', mem_push_of hs', hf⟩

theorem tables_on {d : Nat} {ws : List (List Nat)} {ks : List (List (List Nat))} {cert sols : List Nat}
    (h : tables S d ws ks cert = some sols) (hk : ∀ k ∈ ks, (¬ ∀ w ∈ k, F w) ∧ ∀ w ∈ k, w ∈ S.words)
    (hw : ∀ w ∈ ws, w ∈ S.words ∧ F w) : ∃ s ∈ sols, ∀ w ∈ S.words, F w ↔ Holds S s w := by
  unfold tables at h
  cases e : begin (S.look (S.masks d)) ws 0 with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    exact run_on G T h hk ⟨s, List.mem_cons_self, fits_begin G T hw Fits.zero e⟩

end Search

/-! ## The items -/

/-- What is known of a member of `base`: all letters are below `n`, and no table without the pattern has its words. -/
def KnownOff (P : List (List Nat)) (n : Nat) (b : Nat × List (List Nat)) : Prop :=
  b.1 = n ∧ Off P n b.2 ∧ ∀ w ∈ b.2, w.Nodup ∧ ∀ x ∈ w, x ∈ List.range n

theorem image_named {ys : List Nat} {back : Bool} {ws : List (List Nat)} :
    image ys back ws = ws.map (named (fun i => ys.getD i 0) back) := rfl

/-- Names that are given as a list. -/
theorem fit_names {n : Nat} {ys : List Nat} (h : fit (List.range n) n ys = true) : Names n fun i => ys.getD i 0 := by
  obtain ⟨hf, hin⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hd⟩ := Bool.and_eq_true_iff.mp hf
  have hn := Nat.eq_of_beq_eq_true hn
  have lt : ∀ {x}, x ∈ List.range n → x < ys.length := fun h => hn ▸ List.mem_range.mp h
  refine ⟨fun x hx y hy => getD_inj (of_decide_eq_true hd) (lt hx) (lt hy), fun x hx => ?_⟩
  rw [← List.getElem_eq_getD (h := lt hx)]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hin _ (List.getElem_mem _))

section Items

variable {S : Setup} (G : S.Good) {n : Nat} (hx : S.xs = List.range n) {P : List (List Nat)}

include G hx

theorem known_off {base : List (Nat × List (List Nat))} (hb : ∀ b ∈ base, KnownOff P n b) {F : List Nat → Prop}
    (T : Fam (List.range n) F) (hP : Free P n F) : ∀ {uses : List (Nat × List Nat × Bool)} {ks : List (List (List Nat))},
    known S base uses = some ks → ∀ k ∈ ks, (¬ ∀ w ∈ k, F w) ∧ ∀ w ∈ k, w ∈ S.words
  | [], _, h => by cases h; exact fun _ h => nomatch h
  | (i, ys, back) :: us, ks, h => by
    unfold known at h
    cases e₁ : base[i]? with
    | none => rw [e₁] at h; cases h
    | some b =>
      cases e₂ : known S base us with
      | none => rw [e₁, e₂] at h; cases h
      | some ks' =>
        obtain ⟨m, ws⟩ := b
        rw [e₁, e₂] at h
        dsimp only at h
        cases e : fit S.xs m ys && ws.all S.asks with
        | false => rw [e] at h; cases h
        | true =>
          rw [e] at h
          cases h
          obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp e
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · obtain ⟨rfl, off, hw⟩ := hb _ (List.mem_of_getElem? e₁)
            rw [hx] at h₁
            have hσ := fit_names h₁
            refine ⟨off.names (fun w h => (hw w h).2) hσ back F T hP, fun v hv => ?_⟩
            obtain ⟨w, hw', rfl⟩ := List.mem_map.mp (image_named ▸ hv)
            obtain ⟨a, b⟩ := hw w hw'
            have c := Nat.le_of_ble_eq_true (List.all_eq_true.mp h₂ w hw')
            have a' : (w.map fun i => ys.getD i 0).Nodup := nodup_map a fun x hx y hy => hσ.inj x (b x hx) y (b y hy)
            have b' : ∀ x ∈ w.map fun i => ys.getD i 0, x ∈ S.xs := fun x h => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
              exact hx ▸ hσ.sub y (b y hy)
            have c' : (w.map fun i => ys.getD i 0).length ≤ S.long := List.length_map (as := w) _ ▸ c
            cases back with
            | false => exact G.all _ a' b' c'
            | true =>
              exact G.all _ (nodup_back.mpr a') (fun x hx => b' x (List.mem_reverse.mp hx))
                (Nat.le_trans (Nat.le_of_eq List.length_reverse) c')
          · exact known_off hb T hP e₂ k hk

theorem check_off {d : Nat} {base : List (Nat × List (List Nat))} (hb : ∀ b ∈ base, KnownOff P n b) {it : Item}
    (h : check S d base it = true) : Off P n it.start ∧ ∀ w ∈ it.start, w.Nodup ∧ ∀ x ∈ w, x ∈ List.range n := by
  unfold check at h
  obtain ⟨h₀, h⟩ := Bool.and_eq_true_iff.mp h
  have hw := mem_of_all G h₀
  refine ⟨fun F hF hP hs => ?_, fun w h => ⟨(G.only w (hw w h)).1, hx ▸ (G.only w (hw w h)).2.1⟩⟩
  cases e₁ : known S base it.uses with
  | none => rw [e₁] at h; cases h
  | some ks =>
    rw [e₁] at h
    dsimp only at h
    cases e₂ : tables S d it.start ks it.cert with
    | none => rw [e₂] at h; cases h
    | some sols =>
      rw [e₂] at h
      match sols, e₂, h with
      | [], e₂, _ =>
        obtain ⟨_, h, _⟩ := tables_on G (hx ▸ hF) e₂ (known_off G hx hb hF hP e₁) fun w h => ⟨hw w h, hs w h⟩
        cases h

/-- **No table without the pattern has the words of an item.** -/
theorem all_off {d : Nat} : ∀ {its : List Item} {base : List (Nat × List (List Nat))}, (∀ b ∈ base, KnownOff P n b) →
    checkAll S d base its = true → ∀ it ∈ its, Off P n it.start
  | [], _, _, _, _, h => nomatch h
  | it :: its, base, hb, h, i, hi => by
    unfold checkAll at h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    have k := check_off G hx hb h₁
    rcases List.mem_cons.mp hi with rfl | hi
    · exact k.1
    · refine all_off (fun b h => ?_) h₂ i hi
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by rw [hx, List.length_range], k.1, k.2⟩
      · exact hb b h

/-- **Each table has the pattern.** An item is about words that every table has, here the letters alone. There is a double
negation, as a table is any predicate. -/
theorem has_pattern {d : Nat} {its : List Item} {base : List (Nat × List (List Nat))} (hb : ∀ b ∈ base, KnownOff P n b)
    (h : checkAll S d base its = true) {it : Item} (hi : it ∈ its) (single : ∀ w ∈ it.start, w.length = 1)
    {F : List Nat → Prop} (T : Fam (List.range n) F) : ¬ Free P n F := fun hP => by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hi
  refine all_off G hx hb h it hi F T hP fun w hw => ?_
  match w, single w hw with
  | [x], _ =>
    refine T.single ?_
    -- The words of an item are checked to be words of the letters.
    have ok : ∀ {s : List Item} {base : List (Nat × List (List Nat))}, checkAll S d base (s ++ it :: t) = true →
        ∃ base, check S d base it = true := by
      intro s
      induction s with
      | nil => exact fun h => ⟨_, (Bool.and_eq_true_iff.mp h).1⟩
      | cons i s ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).2
    obtain ⟨base, h⟩ := ok h
    exact hx ▸ (G.only _ (mem_of_all G (Bool.and_eq_true_iff.mp h).1 _ hw)).2.1 x List.mem_cons_self

end Items

end Cleap.Trace.Obs.FieldsEnv.Reuse
