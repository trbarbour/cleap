import Cleap.Bridge.REP75Last
import Cleap.Tests.REP66Adaptive

/-!
# Cleap.Tests.REP75Gap: a tester that sees trees needs at least 17 orders (step REP75)

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP75.md. Step REP66 leaves 16 to 57 orders for a tester of four
shared fields
that sees what the pieces do.

* **`seventeen`**: at least 17. There are two environments (`fields`). In the one each field shows nothing, in the other one
  the field `0`
  shows its coin. A tester with 16 orders for the first one asks each set of fields with nothing after the result
  (`all_empty`). It can't
  tell the two apart before it asks for the field `0`, and that order is of no use in the other environment, which needs 16 more.
* **`thrifty`**: a tester that needs one order less for each field that shows one value only. So a tester that asks 57 orders
  in the
  worst case does so only if every field shows two values.
* `worst_one`, `worst_two`: a last field with one value and several histories, and one with two values, where the lemma fails.
-/

namespace Cleap.Tests.REP75Gap

open Cleap.REP66
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins
open Cleap.Tests.REP38Four Cleap.Tests.REP47Groups Cleap.Tests.REP58Join Cleap.Tests.REP66Adaptive

attribute [-instance] Fin.instLinearOrderPackage

variable {c : Ty}

/-! ## Two environments, one left piece -/

/-- Each field has its own coin. The field `0` shows it if `b` is `true`, and the others show nothing. -/
def fields (b : Bool) : Fin 4 → Field := fun i => if i = 0 ∧ b = true then .see i (.out false) (.out true) else .wait i

/-- **A difference**: the fields `s` come before the result, and the field `a` isn't one of them. -/
structure Comp where
  s : List (Fin 4)
  a : Fin 4
  kind : Fin 3
  deriving DecidableEq

/-- The two pieces, once all fields but `a` are known. The first two differ if nobody asks for `a`, the second two if somebody
asks for it
after the result and sees its value, and the last two always. -/
def Comp.base (x : Comp) : Piece (Fin 4) × Piece (Fin 4) :=
  match x.kind with
  | 0 => (.ask x.a (.out false), .out false)
  | 1 => (.ask x.a (.toss (.out false) (.out false)), .toss (.ask x.a (.out false)) (.ask x.a (.out false)))
  | 2 => (.out false, .out true)

/-- The other fields that don't come before the result. -/
def Comp.others (x : Comp) : List (Fin 4) := [0, 1, 2, 3].filter fun i => !decide (i ∈ x.s) && !decide (i = x.a)

def Comp.pair (x : Comp) : Piece (Fin 4) × Piece (Fin 4) := veiled x.others (hidden x.s x.base)

/-- Whether the two pieces agree in this order. -/
def Comp.agrees (b : Bool) (x : Comp) (o : Label) : Bool :=
  !(x.others.all fun i => !decide (i ∈ o.1)) || !(x.s.all fun i => decide (i ∈ o.1 ++ x.others)) ||
    decide (obs (fields b) x.base.1 (o.1 ++ x.others) o.2 = obs (fields b) x.base.2 (o.1 ++ x.others) o.2)

/-- The hidden fields must have a coin that nobody sees. -/
def Comp.Fine (b : Bool) (x : Comp) : Prop := x.others.Nodup ∧ (b = true → 0 ∉ x.s ∧ 0 ∉ x.others)

instance (b : Bool) (x : Comp) : Decidable (x.Fine b) := by unfold Comp.Fine; infer_instance

theorem owns_fields {b : Bool} {i : Fin 4} (h : b = true → i ≠ 0) : Own (fields b) i i := by
  refine ⟨ite_eq_right fun e => h e.2 e.1, fun j hj => ?_⟩
  unfold fields
  by_cases e : j = 0 ∧ b = true
  · rw [ite_eq_left e]; exact ⟨hj, trivial, trivial⟩
  · rw [ite_eq_right e]; exact ⟨hj, trivial, trivial⟩

theorem Comp.agrees_iff {b : Bool} {x : Comp} (hx : x.Fine b) (o : Label) :
    x.agrees b o = true ↔ obs (fields b) x.pair.1 o.1 o.2 = obs (fields b) x.pair.2 o.1 o.2 := by
  unfold pair agrees
  rw [veiled_iff (own := id) _ _ _ (fun j hj => owns_fields fun hb e => (hx.2 hb).2 (e ▸ hj)) hx.1,
    hidden_iff (κ := id) _ _ _ _ fun i hi => owns_fields fun hb e => (hx.2 hb).1 (e ▸ hi)]
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · rintro ((h | h) | h) h₁ h₂
    · rw [List.all_eq_true.mpr fun i hi => by rw [decide_eq_false (h₁ i hi)]; rfl] at h; cases h
    · rw [List.all_eq_true.mpr fun i hi => decide_eq_true (h₂ i hi)] at h; cases h
    · exact h
  · intro h
    cases h₁ : x.others.all fun i => !decide (i ∈ o.1) with
    | false => exact .inl (.inl rfl)
    | true =>
      cases h₂ : x.s.all fun i => decide (i ∈ o.1 ++ x.others) with
      | false => exact .inl (.inr rfl)
      | true =>
        refine .inr (h (fun i hi hi' => ?_) fun i hi => of_decide_eq_true (List.all_eq_true.mp h₂ i hi))
        have := List.all_eq_true.mp h₁ i hi
        rw [decide_eq_true hi'] at this
        cases this

/-- For each set of fields and each field `a` outside of it the first kind, for `a = 0` the second kind too, and one for all
fields. -/
def comps : List Comp := ((parts [0, 1, 2, 3]).flatMap fun s =>
  ([0, 1, 2, 3].filter fun a => !decide (a ∈ s)).flatMap fun a => ⟨s, a, 0⟩ :: if a = 0 then [⟨s, a, 1⟩] else []) ++
    [⟨[0, 1, 2, 3], 0, 2⟩]

/-- In which orders the two pieces should differ. -/
def Comp.sees (x : Comp) (o : Label) : Bool := alike x.s o.1 && match x.kind with
  | 0 => !decide (x.a ∈ o.2)
  | 1 => decide (x.a ∈ o.2)
  | 2 => true

/-- **What each pair shows.** In the first environment those of the kinds 0 and 2, in the second one those with `a = 0`. -/
theorem comps_only : ∀ x ∈ comps, x.Fine false ∧ (x.kind ≠ 1 → ∀ o ∈ every, x.agrees false o = !x.sees o) ∧
    (x.a = 0 → x.kind ≠ 2 → x.Fine true ∧ ∀ o ∈ every, x.agrees true o = !x.sees o) := by decide +kernel

/-! ## With names, in any nesting -/

/-- The environment, with names. -/
def named (π : Names c) (b : Bool) : Leaf c → Field := fun l => fields b (π.label l)

/-- **The left piece**, the same for both environments. -/
def left (π : Names c) : Piece (Leaf c) := (mix (comps.map fun x => x.pair.1)).map π.name

/-- The right piece for one of the differences. -/
def right (π : Names c) (x : Comp) : Piece (Leaf c) :=
  (mix (comps.map fun y => if y = x then y.pair.2 else y.pair.1)).map π.name

theorem left_right (π : Names c) {x : Comp} (hx : x ∈ comps) {b : Bool} (hf : x.Fine b) (o : Order c) :
    obs (named π b) (left π) o.1 o.2 = obs (named π b) (right π x) o.1 o.2 ↔
      x.agrees b (o.1.map π.label, o.2.map π.label) = true := by
  have hF : (fun i => named π b (π.name i)) = fields b := funext fun i => congrArg (fields b) (π.label_name i)
  rw [Comp.agrees_iff hf]
  conv => lhs; rw [← names_map π o.1, ← names_map π o.2]
  unfold left right
  rw [obs_map, obs_map, hF, mix_iff]
  constructor
  · intro h
    have := h x hx
    rwa [ite_eq_left rfl] at this
  · intro h y _
    by_cases hy : y = x
    · rw [ite_eq_left hy, hy]; exact h
    · rw [ite_eq_right hy]

/-- **The two environments look the same** to a client that doesn't ask for the field `0`. -/
theorem same_look (π : Names c) (e : Piece (Leaf c)) {o : Order c} (h₁ : π.name 0 ∉ o.1) (h₂ : π.name 0 ∉ o.2) :
    obs (named π true) e o.1 o.2 = obs (named π false) e o.1 o.2 := by
  have other : ∀ l : Leaf c, l ≠ π.name 0 → named π true l = named π false l := fun l hl => by
    have h : π.label l ≠ 0 := fun e => hl (by rw [← e, π.name_label])
    exact (ite_eq_right fun h' => h h'.1).trans (ite_eq_right fun h' => h h'.1).symm
  have many : ∀ (g : List (Leaf c)) (S : St), π.name 0 ∉ g → reads (named π true) g S = reads (named π false) g S := by
    intro g
    induction g with
    | nil => exact fun _ _ => rfl
    | cons l g ih =>
      intro S hg
      have hl : π.name 0 ≠ l := fun e => hg (e ▸ List.mem_cons_self)
      have hg : π.name 0 ∉ g := fun h => hg (List.mem_cons_of_mem _ h)
      unfold reads
      rw [other l (Ne.symm hl)]
      exact congrArg _ (funext fun x => by rw [ih x.2 hg])
  have piece : ∀ (e : Piece (Leaf c)) (S : St), e.read (named π true) S = e.read (named π false) S := by
    intro e
    induction e with
    | out _ => exact fun _ => rfl
    | toss _ _ h₀ h₁ => exact fun S => by unfold Piece.read; rw [h₀ S, h₁ S]
    | ask l e ih =>
      intro S
      unfold Piece.read
      rw [funext fun x : Bool × St => ih x.2]
      by_cases hl : l = π.name 0
      · -- The piece doesn't look at the value, and the two fields read the same coin.
        have h₀ : π.label l = 0 := by rw [hl, π.label_name]
        have t : named π true l = .see 0 (.out false) (.out true) := by
          show fields true (π.label l) = _
          rw [h₀]; rfl
        have f : named π false l = .wait 0 := by
          show fields false (π.label l) = _
          rw [h₀]; rfl
        rw [t, f]
        unfold Field.wait Field.read
        cases S 0 with
        | none => rfl
        | some k => cases k <;> rfl
      · rw [other l hl]
  unfold obs later
  rw [many o.1 _ h₁, funext fun S : St => piece e S]
  refine congrArg _ (funext fun x => congrArg (Coins.Tree.bind · _) (congrArg _ (funext fun y => ?_)))
  rw [many o.2 _ h₂]

/-! ## The lower bound -/

/-- What the tester sees of two equal pieces. -/
abbrev Seen (π : Names c) (b : Bool) (o : Order c) : Coins.Tree (List Bool) × Coins.Tree (List Bool) :=
  (obs (named π b) (left π) o.1 o.2, obs (named π b) (left π) o.1 o.2)

/-- What is needed of the names. -/
theorem label_facts (h : Four c) (π : Names c) :
    (∀ o ∈ full c, (o.1.map π.label, o.2.map π.label) ∈ every) ∧
    ∀ g ∈ parts (Leaf.all c), ∀ s, alike s (g.map π.label) = true → ∀ g' ∈ parts (Leaf.all c),
      alike s (g'.map π.label) = true → g' = g := by
  have inj : ∀ {l l' : Leaf c}, π.label l = π.label l' → l = l' := fun {l l'} h => by
    rw [← π.name_label l, h, π.name_label]
  have nodup : ∀ {s : List (Leaf c)}, s.Nodup → (s.map π.label).Nodup := fun hs =>
    List.pairwise_map.mpr (hs.imp fun h e => h (inj e))
  have back : ∀ {l : Leaf c} {g : List (Leaf c)}, π.label l ∈ g.map π.label ↔ l ∈ g := fun {l g} =>
    ⟨fun h => by obtain ⟨l', hl, e⟩ := List.mem_map.mp h; exact inj e ▸ hl, List.mem_map_of_mem⟩
  constructor
  · intro o ho
    obtain ⟨h₁, h₂, h₃⟩ := mem_full ho
    exact mem_every (nodup (before_facts h _ h₁).1) (nodup h₂) fun i hi hi' => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
      exact h₃ l hl (back.mp hi')
  · intro g hg s hs g' hg' hs'
    have hl : ∀ l, l ∈ g' ↔ l ∈ g := fun l => back.symm.trans (((alike_iff.mp hs' _).symm.trans (alike_iff.mp hs _)).trans back)
    have h₁ := before_facts h _ hg
    have h₂ := before_facts h _ hg'
    refine h₁.2.2 _ hg' (Nat.le_antisymm ?_ ?_) fun l h => (hl l).mp h
    · exact length_le_of_nodup h₂.1 fun l h => (hl l).mp h
    · exact length_le_of_nodup h₁.1 fun l h => (hl l).mpr h

/-- The set of labels for some fields, in the fixed order. -/
def setOf (π : Names c) (g : List (Leaf c)) : List (Fin 4) := [0, 1, 2, 3].filter fun i => decide (i ∈ g.map π.label)

theorem setOf_mem (π : Names c) (g : List (Leaf c)) (i : Fin 4) : i ∈ setOf π g ↔ i ∈ g.map π.label := by
  have all : ∀ i : Fin 4, i ∈ [0, 1, 2, 3] := by decide
  exact List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨all i, decide_eq_true h⟩⟩

/-- **The path for two equal pieces has an order that each pair needs.** -/
theorem meets (h : Four c) {T : Tester (Order c) _} (hT : JudgesTrees T) (π : Names c) {b : Bool} {x : Comp} (hx : x ∈ comps)
    (hf : x.Fine b) (hs : ∀ o ∈ every, x.agrees b o = !x.sees o) (ho : ∃ o ∈ full c, x.sees (o.1.map π.label,
        o.2.map π.label) = true) :
    ∃ o ∈ T.path (Seen π b), x.sees (o.1.map π.label, o.2.map π.label) = true := by
  have key : ∀ o ∈ full c, obs (named π b) (left π) o.1 o.2 = obs (named π b) (right π x) o.1 o.2 ↔
      x.sees (o.1.map π.label, o.2.map π.label) = false := fun o ho => by
    rw [left_right π hx hf, hs _ ((label_facts h π).1 o ho), Bool.not_eq_true']
  obtain ⟨q, hq, hd⟩ := ho
  refine T.meets_block (w := fun o => (obs (named π b) (left π) o.1 o.2, obs (named π b) (right π x) o.1 o.2))
    (b := fun o => x.sees (o.1.map π.label, o.2.map π.label) = true) ?_ ?_
  · exact fun o ho hb => by rw [← (key o (hT.asks _ o ho)).mpr (Bool.eq_false_iff.mpr hb)]
  · intro e
    have := (key q hq).mp ((hT.right _ _ _).mp (e.trans ((hT.right _ _ _).mpr fun _ _ => rfl)) q hq)
    rw [hd] at this
    cases this

/-- The pairs, and an order for each. -/
theorem comps_mem : ∀ s ∈ parts [0, 1, 2, 3], (∀ a ∉ s, (⟨s, a, 0⟩ : Comp) ∈ comps ∧ (a = 0 → (⟨s, a, 1⟩ : Comp) ∈ comps)) ∧
    ((∀ a, a ∈ s) → (⟨s, 0, 2⟩ : Comp) ∈ comps) := by decide +kernel

theorem half (h : Four c) : ∀ a : Leaf c, (((parts (Leaf.all c)).filter fun g => !decide (a ∈ g))).length = 8 := fun a =>
  shapes (M := fun c => ∀ a ∈ Leaf.all c, (((parts (Leaf.all c)).filter fun g => !decide (a ∈ g))).length = 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h a a.mem_all

/-- An order of the 168. -/
theorem put {g t : List (Leaf c)} (hg : g ∈ parts (Leaf.all c)) (ht : t.Nodup) (hr : ∀ l ∈ t, l ∉ g) : (g, t) ∈ full c :=
  have hr := fun l hl => mem_rest.mpr (hr l hl)
  List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨t, mem_seqs_of ht hr (length_le_of_nodup ht hr), rfl⟩⟩

variable {T : Tester (Order c) (Coins.Tree (List Bool) × Coins.Tree (List Bool))}

/-- **In the first environment**: for each set `g` of fields and each field `a` outside of it the path has an order with `g`
before the result
and without `a`. -/
theorem need_first (h : Four c) (hT : JudgesTrees T) (π : Names c) {g : List (Leaf c)} (hg : g ∈ parts (Leaf.all c)) :
    (∃ o ∈ T.path (Seen π false), o.1 = g) ∧ ∀ a ∉ g, ∃ o ∈ T.path (Seen π false), o.1 = g ∧ a ∉ o.2 := by
  have hs : setOf π g ∈ parts [0, 1, 2, 3] := filter_parts _ _
  have hg' : alike (setOf π g) (g.map π.label) = true := alike_iff.mpr (setOf_mem π g)
  have two : ∀ a ∉ g, ∃ o ∈ T.path (Seen π false), o.1 = g ∧ a ∉ o.2 := by
    intro a ha
    have ha' : π.label a ∉ setOf π g := fun hi => by
      obtain ⟨l, hl, e⟩ := List.mem_map.mp ((setOf_mem π g _).mp hi)
      exact ha (by rw [← π.name_label a, ← e, π.name_label]; exact hl)
    have hx := ((comps_mem _ hs).1 _ ha').1
    obtain ⟨hf, hk, _⟩ := comps_only _ hx
    obtain ⟨o, ho, hsee⟩ := meets h hT π hx hf (hk nofun) ⟨(g, []), put hg .nil nofun, by
      show (alike (setOf π g) (g.map π.label) && _) = true
      rw [hg']; rfl⟩
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hsee
    refine ⟨o, ho, (label_facts h π).2 g hg _ hg' _ (mem_full (hT.asks _ o ho)).1 h₁, fun hin => ?_⟩
    have h₂ : (!decide (π.label a ∈ o.2.map π.label)) = true := h₂
    rw [decide_eq_true (List.mem_map_of_mem hin)] at h₂
    cases h₂
  refine ⟨?_, two⟩
  by_cases hall' : ∀ a ∈ Leaf.all c, a ∈ g
  · have hall : ∀ a, a ∈ g := fun a => hall' a a.mem_all
    have hx := (comps_mem _ hs).2 fun i => (setOf_mem π g i).mpr (by
      rw [← π.label_name i]; exact List.mem_map_of_mem (hall _))
    obtain ⟨hf, hk, _⟩ := comps_only _ hx
    obtain ⟨o, ho, hsee⟩ := meets h hT π hx hf (hk nofun) ⟨(g, []), put hg .nil nofun, by
      show (alike (setOf π g) (g.map π.label) && _) = true
      rw [hg']; rfl⟩
    exact ⟨o, ho, (label_facts h π).2 g hg _ hg' _ (mem_full (hT.asks _ o ho)).1 (Bool.and_eq_true_iff.mp hsee).1⟩
  · have : ∃ a ∈ Leaf.all c, a ∉ g := Decidable.byContradiction fun hn => hall' fun a _ =>
      Decidable.byContradiction fun ha => hn ⟨a, a.mem_all, ha⟩
    obtain ⟨a, _, ha⟩ := this
    obtain ⟨o, ho, e, _⟩ := two a ha
    exact ⟨o, ho, e⟩

/-- **In the second environment**: for each set `g` without the field `0` the path has two orders, one with this field after
the result and
one without. -/
theorem need_second (h : Four c) (hT : JudgesTrees T) (π : Names c) {g : List (Leaf c)} (hg : g ∈ parts (Leaf.all c))
    (ha : π.name 0 ∉ g) (k : Bool) : ∃ o ∈ T.path (Seen π true), o.1 = g ∧ decide (π.name 0 ∈ o.2) = k := by
  have hs : setOf π g ∈ parts [0, 1, 2, 3] := filter_parts _ _
  have hg' : alike (setOf π g) (g.map π.label) = true := alike_iff.mpr (setOf_mem π g)
  have back : ∀ {t : List (Leaf c)}, (0 : Fin 4) ∈ t.map π.label ↔ π.name 0 ∈ t := fun {t} =>
    ⟨fun h => by obtain ⟨l, hl, e⟩ := List.mem_map.mp h; rw [← e, π.name_label]; exact hl,
      fun h => π.label_name 0 ▸ List.mem_map_of_mem h⟩
  have ha' : (0 : Fin 4) ∉ setOf π g := fun hi => ha (back.mp ((setOf_mem π g _).mp hi))
  obtain ⟨h₀, h₁⟩ := (comps_mem _ hs).1 _ ha'
  cases k with
  | false =>
    obtain ⟨hf, hk⟩ := (comps_only _ h₀).2.2 rfl nofun
    obtain ⟨o, ho, hsee⟩ := meets h hT π h₀ hf hk ⟨(g, []), put hg .nil nofun, by
      show (alike (setOf π g) (g.map π.label) && _) = true
      rw [hg']; rfl⟩
    obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.mp hsee
    have e₂ : (!decide ((0 : Fin 4) ∈ o.2.map π.label)) = true := e₂
    refine ⟨o, ho, (label_facts h π).2 g hg _ hg' _ (mem_full (hT.asks _ o ho)).1 e₁, decide_eq_false fun hin => ?_⟩
    rw [decide_eq_true (back.mpr hin)] at e₂
    cases e₂
  | true =>
    obtain ⟨hf, hk⟩ := (comps_only _ (h₁ rfl)).2.2 rfl nofun
    obtain ⟨o, ho, hsee⟩ := meets h hT π (h₁ rfl) hf hk ⟨(g, [π.name 0]), put hg (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
        (fun l hl => List.mem_singleton.mp hl ▸ ha), by
      show (alike (setOf π g) (g.map π.label) && decide ((0 : Fin 4) ∈ [π.name 0].map π.label)) = true
      rw [hg', decide_eq_true (back.mpr List.mem_cons_self)]; rfl⟩
    obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.mp hsee
    have e₂ : decide ((0 : Fin 4) ∈ o.2.map π.label) = true := e₂
    exact ⟨o, ho, (label_facts h π).2 g hg _ hg' _ (mem_full (hT.asks _ o ho)).1 e₁,
      decide_eq_true (back.mp (of_decide_eq_true e₂))⟩

theorem split_length {α : Type} (p : α → Bool) : ∀ xs : List α,
    xs.length = (xs.filter p).length + (xs.filter fun x => !p x).length
  | [] => rfl
  | x :: xs => by
    rw [List.filter_cons, List.filter_cons, List.length_cons, split_length p xs]
    cases p x with
    | false => rfl
    | true => exact (Nat.add_right_comm _ _ _).symm.trans rfl

/-- Two members with the same image, and an image that covers `ys`: then the list is longer than `ys`. -/
theorem longer {α β : Type} [DecidableEq α] {f : α → β} {xs : List α} {ys : List β} (hn : ys.Nodup) (hy : ∀ y ∈ ys, ∃ x ∈ xs, f x = y)
    {p q : α} (hp : p ∈ xs) (hq : q ∈ xs) (hne : p ≠ q) (he : f p = f q) : ys.length < xs.length := by
  have keep : ∀ x ∈ xs, x ≠ p → x ∈ xs.filter fun x => !decide (x = p) := fun x hx h =>
    List.mem_filter.mpr ⟨hx, by rw [decide_eq_false h]; rfl⟩
  have cover : ∀ y ∈ ys, y ∈ (xs.filter fun x => !decide (x = p)).map f := fun y h => by
    obtain ⟨x, hx, e⟩ := hy y h
    by_cases hxp : x = p
    · exact List.mem_map.mpr ⟨q, keep q hq (Ne.symm hne), by rw [← he, ← hxp, e]⟩
    · exact List.mem_map.mpr ⟨x, keep x hx hxp, e⟩
  have h₁ := length_le_of_nodup hn cover
  rw [List.length_map] at h₁
  have h₂ : 0 < (xs.filter fun x => decide (x = p)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hp, decide_eq_true rfl⟩)
  rw [split_length (fun x => decide (x = p)) xs]
  exact Nat.lt_of_le_of_lt h₁ (Nat.lt_add_of_pos_left h₂)

/-- **A path of 16 orders in the first environment** has nothing after the result in any of them. -/
theorem all_empty (h : Four c) (hT : JudgesTrees T) (π : Names c) (hl : (T.path (Seen π false)).length ≤ 16) :
    ∀ o ∈ T.path (Seen π false), o.2 = [] := by
  intro o ho
  obtain ⟨hp, hn⟩ := parts_facts h
  match e : o.2 with
  | [] => rfl
  | a :: t =>
    obtain ⟨hg, _, hr⟩ := mem_full (hT.asks _ o ho)
    have ha : a ∈ o.2 := e ▸ List.mem_cons_self
    obtain ⟨q, hq, e₁, e₂⟩ := (need_first h hT π hg).2 a (hr a ha)
    have := longer hp (fun g hg => (need_first h hT π hg).1) ho hq (fun e => e₂ (e ▸ ha)) e₁.symm
    rw [hn] at this
    exact absurd hl (Nat.not_le_of_lt this)

/-- **At least 17 orders in the worst case.** -/
theorem seventeen (h : Four c) (hT : JudgesTrees T) : ∃ v, 17 ≤ (T.path v).length := by
  obtain ⟨π, _⟩ := names h (s := []) .nil
  by_cases hl : (T.path (Seen π false)).length ≤ 16
  case neg => exact ⟨_, Nat.lt_of_not_le hl⟩
  refine ⟨Seen π true, ?_⟩
  obtain ⟨hp, _⟩ := parts_facts h
  let a := π.name 0
  -- The path has an order with the field `0` before the result.
  have hall : Leaf.all c ∈ parts (Leaf.all c) := by
    have := filter_parts (fun _ : Leaf c => true) (Leaf.all c)
    rwa [List.filter_eq_self.mpr fun _ _ => rfl] at this
  obtain ⟨q, hq, e⟩ := (need_first h hT π hall).1
  obtain ⟨o, ho, ho', hb⟩ := T.first_common (v := Seen π false) (w := Seen π true) (b := fun o => a ∈ o.1 ∨ a ∈ o.2)
    (fun o _ hn => by
      have := same_look π (left π) (o := o) (fun h => hn (.inl h)) fun h => hn (.inr h)
      unfold Seen
      rw [this]) ⟨q, hq, .inl (e ▸ a.mem_all)⟩
  have hb : a ∈ o.1 := hb.resolve_right fun h' => by
    rw [all_empty h hT π hl o ho'] at h'; cases h'
  -- The other sixteen.
  let gs := (parts (Leaf.all c)).filter fun g => !decide (a ∈ g)
  have hgs : ∀ g ∈ gs, g ∈ parts (Leaf.all c) ∧ a ∉ g := fun g hg => by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hg
    exact ⟨h₁, fun h => by rw [decide_eq_true h] at h₂; cases h₂⟩
  let keys : List (List (Leaf c) × Bool) := (o.1, false) :: (gs.map (·, false) ++ gs.map (·, true))
  have hk : keys.length = 17 := by
    show (gs.map (·, false) ++ gs.map (·, true)).length + 1 = 17
    rw [List.length_append, List.length_map, List.length_map, half h a]
  have hn : keys.Nodup := by
    have hg : gs.Nodup := hp.sublist List.filter_sublist
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
        have e : g = o.1 := congrArg Prod.fst e
        exact (hgs g hg).2 (e ▸ hb)
      · obtain ⟨g, _, e⟩ := List.mem_map.mp hm
        cases e
    · exact List.pairwise_map.mpr (hg.imp fun h e => h (congrArg Prod.fst e))
    · exact List.pairwise_map.mpr (hg.imp fun h e => h (congrArg Prod.fst e))
    · rintro x hx y hy rfl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, e⟩ := List.mem_map.mp hy
      cases e
  rw [← hk, ← List.length_map (as := T.path (Seen π true)) fun o : Order c => (o.1, decide (a ∈ o.2))]
  refine length_le_of_nodup hn fun x hx => ?_
  have other : ∀ (k : Bool), x ∈ gs.map (·, k) → x ∈ (T.path (Seen π true)).map fun o : Order c => (o.1, decide (a ∈ o.2)) := by
    intro k hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, e₁, e₂⟩ := need_second h hT π (hgs g hg).1 (hgs g hg).2 k
    exact List.mem_map.mpr ⟨q, hq, by rw [e₁, e₂]⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · refine List.mem_map.mpr ⟨o, ho, ?_⟩
    rw [all_empty h hT π hl o ho']
    rfl
  · rcases List.mem_append.mp hx with hx | hx
    · exact other _ hx
    · exact other _ hx

/-! ## A tester that saves an order for each field with one value -/

/-- Each leaf has the value `v` at the place `i`. -/
def shows (i : Nat) (v : Bool) : Coins.Tree (List Bool) → Bool
  | .leaf l => decide (l[i]? = some v)
  | .node t₀ t₁ => shows i v t₀ && shows i v t₁

theorem shows_iff {i : Nat} {v : Bool} : ∀ {t : Coins.Tree (List Bool)}, shows i v t = true ↔ t.All fun l => l[i]? = some v
  | .leaf _ => decide_eq_true_iff
  | .node _ _ => Bool.and_eq_true_iff.trans (and_congr shows_iff shows_iff)

/-- In the tree for all fields and then the result, whether the field `a` shows one value. -/
def constant (a : Leaf c) (t : Coins.Tree (List Bool)) : Bool :=
  shows ((Leaf.all c).idxOf a) false t || shows ((Leaf.all c).idxOf a) true t

/-- What the tester sees of a field is its value. -/
theorem constant_iff {F : Leaf c → Field} {e : Piece (Leaf c)} {a : Leaf c} :
    constant a (obs F e (Leaf.all c) []) = true ↔ ∃ v, ∀ ρ, (F a).val ρ = v := by
  have hi := List.idxOf_lt_length_of_mem a.mem_all
  have at_ : ∀ (ρ : Fin 4 → Bool) (ys : List Bool), (((Leaf.all c).map fun l => (F l).val ρ) ++ ys)[(Leaf.all c).idxOf a]? =
      some ((F a).val ρ) := fun ρ ys => by
    rw [List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem_idxOf hi]
    rfl
  have one : ∀ v, shows ((Leaf.all c).idxOf a) v (obs F e (Leaf.all c) []) = true ↔ ∀ ρ, (F a).val ρ = v := by
    intro v
    rw [shows_iff]
    constructor
    · intro h ρ
      obtain ⟨x, hx, _, e'⟩ := reads_find _ (St.fits_none ρ) (all_bind.mp h)
      have hx := ((all_bind.mp hx).imp (q := fun _ => some ((F a).val ρ) = some v) fun y hy => by
        rw [← at_ ρ y, ← e']; exact hy).any
      exact Option.some.inj hx
    · intro h
      refine (reads_val _ _).bind fun x hx => ?_
      refine all_bind.mpr (Tree.All.of (fun y => ?_) _)
      obtain ⟨ρ, hρ⟩ := x.2.exists_fits
      show (x.1 ++ y)[_]? = some v
      rw [(hx ρ hρ).2, at_, h ρ]
  unfold constant
  rw [Bool.or_eq_true, one, one]
  exact ⟨fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩), fun ⟨v, hv⟩ => by cases v with
    | false => exact .inl hv
    | true => exact .inr hv⟩

/-- All fields but `a`. -/
def but (a : Leaf c) : List (Leaf c) := (Leaf.all c).filter fun l => !decide (l = a)

theorem mem_but {a l : Leaf c} : l ∈ but a ↔ l ≠ a := by
  refine List.mem_filter.trans ⟨fun h e => ?_, fun h => ⟨l.mem_all, by rw [decide_eq_false h]; rfl⟩⟩
  have := h.2
  rw [decide_eq_true e] at this
  cases this

/-- The orders that a tester leaves out once it has seen the tree for all fields: that one, and for each field with one value the
order that asks for this field alone after the result. -/
def spare (t : Coins.Tree (List Bool)) (o : Order c) : Bool :=
  decide (o = (Leaf.all c, [])) || (Leaf.all c).any fun a => constant a t && decide (o = (but a, [a]))

/-- **Look at all fields first, and leave out what the fields with one value make superfluous.** -/
def frugal (X : List (Order c)) : Tester (Order c) (Coins.Tree (List Bool) × Coins.Tree (List Bool)) :=
  .ask (Leaf.all c, []) fun r =>
    if r.1 = r.2 then .inOrder (fun p => decide (p.1 = p.2)) (X.filter fun o => !spare r.1 o) else .done false

/-- The five orders are groups by themselves. -/
theorem singles : (⟨Leaf.all c, [], none⟩ : Req c) ∈ requirements c ∧ ∀ a ∈ Leaf.all c,
    (⟨but a, [], none⟩ : Req c) ∈ requirements c ∧ (⟨but a, [a], none⟩ : Req c) ∈ requirements c := by
  have hp : ∀ p : Leaf c → Bool, (Leaf.all c).filter p ∈ parts (Leaf.all c) := fun p => filter_parts p _
  have hall : Leaf.all c ∈ parts (Leaf.all c) := by
    have := hp fun _ => true
    rwa [List.filter_eq_self.mpr fun _ _ => rfl] at this
  refine ⟨mem_requirements.mpr ⟨hall, .inl ⟨rfl, rfl⟩⟩, fun a _ => ⟨mem_requirements.mpr ⟨hp _, .inl ⟨rfl, rfl⟩⟩,
    mem_requirements.mpr ⟨hp _, .inr (.inl ⟨a, ?_, rfl, rfl⟩)⟩⟩⟩
  have hr : ∀ l, l ∈ rest (but a) ↔ l = a := fun l => mem_rest.trans
    ⟨fun h => Decidable.byContradiction fun e => h (mem_but.mpr e), fun e h => mem_but.mp h e⟩
  match e : rest (but a), rest_nodup (but a), hr with
  | [], _, hr => exact absurd ((hr a).mpr rfl) List.not_mem_nil
  | [x], _, hr => rw [(hr x).mp List.mem_cons_self]
  | x :: y :: _, hn, hr =>
    have := (hr x).mp List.mem_cons_self
    have := (hr y).mp (List.mem_cons_of_mem _ List.mem_cons_self)
    subst_vars
    exact ((List.nodup_cons.mp hn).1 List.mem_cons_self).elim

/-- **One order less for each field that shows one value only.** The same tester is right for all inputs, and it asks at most
57 orders less
the number of these fields. -/
theorem thrifty (h : Four c) : ∃ T : Tester (Order c) _, JudgesTrees T ∧ ∀ (F : Leaf c → Field) (e e' : Piece (Leaf c))
    (as : List (Leaf c)), as.Nodup → (∀ a ∈ as, ∃ v, ∀ ρ, (F a).val ρ = v) →
      (T.path fun o => (obs F e o.1 o.2, obs F e' o.1 o.2)).length + as.length ≤ 57 := by
  obtain ⟨X, hl, hX, hd⟩ := (minimum h).1
  obtain ⟨s₀, s₁⟩ := singles (c := c)
  have x₀ := always h hX hd s₀
  have x₁ : ∀ a : Leaf c, (but a, []) ∈ X ∧ (but a, [a]) ∈ X := fun a =>
    ⟨always h hX hd (s₁ a a.mem_all).1, always h hX hd (s₁ a a.mem_all).2⟩
  refine ⟨frugal X, ⟨fun v o ho => ?_, fun F e e' => ?_⟩, fun F e e' as hn ha => ?_⟩
  · rcases List.mem_cons.mp ho with rfl | ho
    · exact hX _ x₀
    · have ho : o ∈ Tester.path v (if (v (Leaf.all c, [])).1 = (v (Leaf.all c, [])).2 then _ else _) := ho
      by_cases hr : (v (Leaf.all c, [])).1 = (v (Leaf.all c, [])).2
      · rw [ite_eq_left hr] at ho
        exact hX o (List.mem_filter.mp ((Tester.inOrder_path _ _ _).2 o ho)).1
      · rw [ite_eq_right hr] at ho
        cases ho
  · show (if obs F e (Leaf.all c) [] = obs F e' (Leaf.all c) [] then _ else _ : Tester (Order c) _).run _ = true ↔ _
    by_cases hr : obs F e (Leaf.all c) [] = obs F e' (Leaf.all c) []
    · rw [ite_eq_left hr, Tester.inOrder_run]
      constructor
      · intro hs
        have kept : ∀ o ∈ X, spare (obs F e (Leaf.all c) []) o = false → obs F e o.1 o.2 = obs F e' o.1 o.2 := fun o ho hk =>
          of_decide_eq_true (hs o (List.mem_filter.mpr ⟨ho, by rw [hk]; rfl⟩))
        have alone : ∀ a : Leaf c, obs F e (but a) [] = obs F e' (but a) [] := fun a => by
          refine kept _ (x₁ a).1 (Bool.eq_false_iff.mpr fun hsp => ?_)
          rcases Bool.or_eq_true_iff.mp hsp with hsp | hsp
          · have := congrArg Prod.fst (of_decide_eq_true hsp)
            have : a ∈ but a := by
              have e : but a = Leaf.all c := this
              rw [e]; exact a.mem_all
            exact mem_but.mp this rfl
          · obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hsp
            have := congrArg Prod.snd (of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2)
            cases this
        have all : ∀ o ∈ X, SameOn (env F) e.tm e'.tm (order o.1 o.2) := fun o ho => by
          cases hk : spare (obs F e (Leaf.all c) []) o with
          | false => exact (same_iff ..).mpr (kept o ho hk)
          | true =>
            rcases Bool.or_eq_true_iff.mp hk with hk | hk
            · rw [of_decide_eq_true hk]
              exact (same_iff ..).mpr hr
            · obtain ⟨a, _, hb⟩ := List.any_eq_true.mp hk
              obtain ⟨hc, ho⟩ := Bool.and_eq_true_iff.mp hb
              obtain ⟨v, hv⟩ := constant_iff.mp hc
              rw [of_decide_eq_true ho]
              refine last_same (fun i hi => mem_but.mpr hi) (Tree.All.of (fun x => ⟨v, one_value hv x.2⟩) _)
                ((same_iff ..).mpr (alone a)) (before (g :=
                    Leaf.all c) (fun l _ => ?_) (fun l _ => l.mem_all) ((same_iff ..).mpr hr))
              by_cases hl : l = a
              · exact List.mem_append_right _ (hl ▸ List.mem_cons_self)
              · exact List.mem_append_left _ (mem_but.mpr hl)
        exact fun o ho => (same_iff ..).mp ((same_iff_full h).mp (hd _ _ _ all) o ho)
      · exact fun hs o ho => decide_eq_true (hs o (hX o (List.mem_filter.mp ho).1))
    · rw [ite_eq_right hr]
      exact ⟨nofun, fun hs => (hr (hs _ (hX _ x₀))).elim⟩
  · -- The orders that are left out are in the family.
    let t := obs F e (Leaf.all c) []
    let out : List (Order c) := (Leaf.all c, []) :: as.map fun a => (but a, [a])
    have hout : out.Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.pairwise_map.mpr (hn.imp fun {a b} h => ?_)⟩
      · obtain ⟨_, _, e⟩ := List.mem_map.mp hm
        cases (Prod.mk.inj e).2
      · exact fun e => h (List.cons.inj (Prod.mk.inj e).2).1
    have count : (X.filter fun o => !spare t o).length + (as.length + 1) ≤ 57 := by
      have hs : out.length ≤ (X.filter (spare t)).length := length_le_of_nodup hout fun o ho => by
        rcases List.mem_cons.mp ho with rfl | ho
        · exact List.mem_filter.mpr ⟨x₀, by unfold spare; rw [decide_eq_true rfl]; rfl⟩
        · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ho
          refine List.mem_filter.mpr ⟨(x₁ a).2, Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨a, a.mem_all, ?_⟩))⟩
          rw [constant_iff.mpr (ha a ha'), decide_eq_true rfl]; rfl
      have := split_length (spare t) X
      have e : out.length = as.length + 1 := by
        show (as.map _).length + 1 = _
        rw [List.length_map]
      rw [e] at hs
      rw [hl] at this
      rw [this, Nat.add_comm]
      exact Nat.add_le_add_right hs _
    show ((if obs F e (Leaf.all c) [] = obs F e' (Leaf.all c) [] then _ else _ : Tester (Order c) _).path _).length + 1 +
        as.length ≤ 57
    rw [Nat.add_assoc, Nat.add_comm 1]
    by_cases hr : obs F e (Leaf.all c) [] = obs F e' (Leaf.all c) []
    · rw [ite_eq_left hr]
      exact Nat.le_trans (Nat.add_le_add_right (Tester.inOrder_path _ _ _).1 _) count
    · rw [ite_eq_right hr]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.zero_le _) _) count

/-- **The bounds so far**: at least 17, at most 57, and at most 53 if every field shows one value. -/
theorem bounds (h : Four c) : (∀ T : Tester (Order c) _, JudgesTrees T → ∃ v, 17 ≤ (T.path v).length) ∧
    ∃ T : Tester (Order c) _, JudgesTrees T ∧ ∀ (F : Leaf c → Field) (e e' : Piece (Leaf c)),
      (T.path fun o => (obs F e o.1 o.2, obs F e' o.1 o.2)).length ≤ 57 ∧ ((∀ a, ∃ v, ∀ ρ, (F a).val ρ = v) →
        (T.path fun o => (obs F e o.1 o.2, obs F e' o.1 o.2)).length ≤ 53) := by
  obtain ⟨T, hT, hc⟩ := thrifty h
  refine ⟨fun T hT => seventeen h hT, T, hT, fun F e e' => ⟨hc F e e' [] .nil nofun, fun hv => ?_⟩⟩
  have := hc F e e' (Leaf.all c) (nodup_all c) fun a _ => hv a
  rw [show (Leaf.all c).length = 4 from h] at this
  exact Nat.le_of_add_le_add_right this

/-! ## A last field with one value, and one with two -/

/-- The field `3` looks at one or two coins, which nobody sees. Its value is `true` in each of the three histories. -/
def histories : Fin 4 → Field := fun i => if i = 3 then .see 3 (.out true) (.see 0 (.out true) (.out true)) else .out false

theorem worst_one : (∀ ρ, (histories 3).val ρ = true) ∧ ((histories 3).read St.none ≠ .leaf (true, St.none)) := by
  refine ⟨fun ρ => ?_, nofun⟩
  show (if ρ 3 then (if ρ 0 then true else true) else true) = true
  cases ρ 3 <;> cases ρ 0 <;> rfl

/-- Two pieces for these fields that don't agree: the lemma has all its premises, and what it says is no triviality. -/
example : obs histories (.ask 3 (.out false)) [0, 1, 2] [] ≠ obs histories (.out false) [0, 1, 2] [] ∧
    obs histories (.ask 3 (.out false)) [0, 1, 2, 3] [] = obs histories (.out false) [0, 1, 2, 3] [] ∧
    obs histories (.ask 3 (.out false)) [0, 1, 2] [3] = obs histories (.out false) [0, 1, 2] [3] := by decide

/-- **With two values the lemma is false**: these pieces agree before the field `0` is known, and once it is known. The client
that asks for
it after the result sees which coin was its own. -/
theorem worst_two :
    let e : Piece (Fin 4) := .ask 0 (.toss (.out false) (.out false))
    let e' : Piece (Fin 4) := .toss (.ask 0 (.out false)) (.ask 0 (.out false))
    obs (fields true) e [1, 2, 3] [] = obs (fields true) e' [1, 2, 3] [] ∧
      obs (fields true) e [1, 2, 3, 0] [] = obs (fields true) e' [1, 2, 3, 0] [] ∧
      obs (fields true) e [1, 2, 3] [0] ≠ obs (fields true) e' [1, 2, 3] [0] ∧
      obs (fields false) e [1, 2, 3] [0] = obs (fields false) e' [1, 2, 3] [0] := by decide +kernel

/-- A tester with nothing but the sixteen orders without a later field isn't right. -/
theorem sixteen_fail (h : Four c) {T : Tester (Order c) _} (ho : ∀ v, (T.path v).length ≤ 16) : ¬ JudgesTrees T := fun hT =>
  let ⟨v, hv⟩ := seventeen h hT
  absurd (Nat.le_trans hv (ho v)) (Nat.not_succ_le_self 16)

/-! ## Axioms -/

/-- info: 'Cleap.REP66.Tester.first_common' depends on axioms: [propext] -/
#guard_msgs in #print axioms Tester.first_common
/-- info: 'Cleap.Trace.Obs.Coins.read_val' does not depend on any axioms -/
#guard_msgs in #print axioms read_val
/-- info: 'Cleap.Trace.Obs.Coins.reads_find' does not depend on any axioms -/
#guard_msgs in #print axioms reads_find
/-- info: 'Cleap.Trace.Obs.Coins.reads_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reads_known
/-- info: 'Cleap.Trace.Obs.Coins.later_fresh' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms later_fresh
/-- info: 'Cleap.Trace.Obs.Coins.later_field' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms later_field
/-- info: 'Cleap.Trace.Obs.Coins.last_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms last_later
/-- info: 'Cleap.Trace.Obs.Coins.last_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms last_obs
/-- info: 'Cleap.Trace.Obs.Coins.last_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms last_same
/-- info: 'Cleap.Trace.Obs.Coins.one_value' does not depend on any axioms -/
#guard_msgs in #print axioms one_value
/-- info: 'Cleap.Tests.REP75Gap.owns_fields' depends on axioms: [propext] -/
#guard_msgs in #print axioms owns_fields
/-- info: 'Cleap.Tests.REP75Gap.Comp' does not depend on any axioms -/
#guard_msgs in #print axioms Comp
/-- info: 'Cleap.Tests.REP75Gap.comps_only' depends on axioms: [propext] -/
#guard_msgs in #print axioms comps_only
/-- info: 'Cleap.Tests.REP75Gap.left_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms left_right
/-- info: 'Cleap.Tests.REP75Gap.same_look' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_look
/-- info: 'Cleap.Tests.REP75Gap.label_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms label_facts
/-- info: 'Cleap.Tests.REP75Gap.setOf_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms setOf_mem
/-- info: 'Cleap.Tests.REP75Gap.meets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meets
/-- info: 'Cleap.Tests.REP75Gap.comps_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms comps_mem
/-- info: 'Cleap.Tests.REP75Gap.half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms half
/-- info: 'Cleap.Tests.REP75Gap.put' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms put
/-- info: 'Cleap.Tests.REP75Gap.need_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms need_first
/-- info: 'Cleap.Tests.REP75Gap.need_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms need_second
/-- info: 'Cleap.Tests.REP75Gap.split_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms split_length
/-- info: 'Cleap.Tests.REP75Gap.longer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms longer
/-- info: 'Cleap.Tests.REP75Gap.all_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_empty
/-- info: 'Cleap.Tests.REP75Gap.seventeen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seventeen
/-- info: 'Cleap.Tests.REP75Gap.shows_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms shows_iff
/-- info: 'Cleap.Tests.REP75Gap.constant_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms constant_iff
/-- info: 'Cleap.Tests.REP75Gap.mem_but' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_but
/-- info: 'Cleap.Tests.REP75Gap.singles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms singles
/-- info: 'Cleap.Tests.REP75Gap.thrifty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms thrifty
/-- info: 'Cleap.Tests.REP75Gap.bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounds
/-- info: 'Cleap.Tests.REP75Gap.worst_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms worst_one
/-- info: 'Cleap.Tests.REP75Gap.worst_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms worst_two
/-- info: 'Cleap.Tests.REP75Gap.sixteen_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sixteen_fail

end Cleap.Tests.REP75Gap
