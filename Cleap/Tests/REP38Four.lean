import Cleap.Bridge.REP38Need
import Cleap.Tests.REP32Three

/-!
# Cleap.Tests.REP38Four: which orders four shared fields need (step REP38)

doc/TASK-LEAN-AFTER-654.md; results in doc/reports/REPORT-REP38.md. An order asks for some fields, the result, and more
fields. Step REP29 has 108 orders for four fields that decide every client, and step REP32 left 92 of them. All of this
holds for four bits in any nesting `c` (`Four c`).

* **`decides_iff`**: exactly which families of the 108 decide every client.
* **`least`**: 84 is the least number, and `chosen` is the one family of that size.
* **`least_fewer`**: among the 92, 86 are enough, and no fewer.
* `only`, `one_or_two`: the witnesses, each with one environment and two pieces that agree in all the other orders.
  `rep_only` and `wOne_only` check them over four labels, and `Wit.move` gives the labels any names in any nesting.
* Controls: a witness of step REP29 for three fields written again (`three_recovered`), an order for three fields that
  the others imply (`three_dropped`), and two fields, where the rule leaves nothing out.
-/

namespace Cleap.Tests.REP38Four

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins

attribute [-instance] Fin.instLinearOrderPackage

/-! ## The witnesses, over the labels -/

section Witnesses

/-- Look at a coin, and go on in the same way. -/
def also (j : Fin 4) (f : Field) : Field := .see j f f
/-- Show a coin. -/
def shows (j : Fin 4) : Field := .see j (.out false) (.out true)
def no : Piece (Fin 4) := .out false
/-- Toss a coin and ignore it. -/
def tossed (e : Piece (Fin 4)) : Piece (Fin 4) := .toss e e

/-- Ask for the field and toss, or toss and ask for the field. -/
def swap (i : Fin 4) : Piece (Fin 4) × Piece (Fin 4) := (.ask i (tossed no), tossed (.ask i no))

/-- One for each label. -/
def four {β : Type} (a b c d : β) : Fin 4 → β
  | 0 => a | 1 => b | 2 => c | 3 => d

/-- The result alone. The piece makes the one choice of the environment, or none. -/
def w00 : Wit := ⟨[], id, fun _ => .wait 0, (.ask 0 no, no), by decide⟩
/-- One of the fields and then the result, and the same for two, three and four. -/
def w10 : Wit := ⟨[0], fun _ => 3, four (.wait 3) (.wait 0) (.wait 0) (.wait 0), (.ask 1 no, no), by decide⟩
def w20 : Wit := ⟨[0, 1], four 2 3 0 0, four (.wait 2) (.wait 3) (.wait 0) (.wait 0), (.ask 2 no, no), by decide⟩
def w30 : Wit := ⟨[0, 1, 2], four 1 2 3 0, four (.wait 1) (.wait 2) (.wait 3) (.wait 0), (.ask 3 no, no), by decide⟩
def w40 : Wit := ⟨[0, 1, 2, 3], id, .wait, (no, .out true), by decide⟩

/-- The result and then `0`, `1`, `2`, in that order. -/
def w03 : Wit := ⟨[], id, four (also 0 (.wait 1)) (.see 0 (also 1 (also 3 (.wait 2))) (also 2 (also 3 (.wait 1))))
  (also 1 (also 2 (shows 3))) (.wait 0), swap 3, by decide⟩
/-- `0`, the result, and then `1`, `2`: the environment `pick` of step REP29, behind the field `0`. -/
def w12 : Wit := ⟨[0], fun _ => 3, four (.wait 3) (.see 0 (.wait 2) (.wait 1)) (.see 1 (.wait 2) (also 2 (.out false)))
  (.wait 0), swap 3, by decide⟩
/-- `0`, `1`, the result, and then `2`: the pieces of step REP27 for two fields, behind two more. -/
def w21 : Wit := ⟨[0, 1], four 2 3 0 0, four (.wait 2) (.wait 3) (shows 0) (.wait 0), swap 3, by decide⟩
def w31 : Wit := ⟨[0, 1, 2], four 1 2 3 0, four (.wait 1) (.wait 2) (.wait 3) (shows 0), swap 3, by decide⟩

/-- The result and then `0`, alone or with `1`. -/
def wOne : Wit := ⟨[], id, four (.see 0 (.wait 1) (also 1 (.wait 2))) (.wait 0) (also 1 (.wait 2)) (also 1 (.wait 2)),
  swap 1, by decide⟩

/-- The witness for so many fields before and after the result. -/
def rep : Nat → Nat → Option Wit
  | 0, 0 => some w00 | 0, 3 => some w03
  | 1, 0 => some w10 | 1, 2 => some w12
  | 2, 0 => some w20 | 2, 1 => some w21
  | 3, 0 => some w30 | 3, 1 => some w31
  | 4, 0 => some w40
  | _, _ => none

/-- So many labels from this one on. -/
def from_ (k m : Nat) : List (Fin 4) := ([0, 1, 2, 3].drop k).take m

/-- **Each witness tells one order apart**, of all 189 over the labels: but for the order of the fields before the result,
which has no effect. -/
theorem rep_only : ∀ k ∈ [0, 1, 2, 3, 4], ∀ m ∈ [0, 1, 2, 3], ∀ w ∈ rep k m, ∀ o ∈ labels,
    w.agrees o = !(decide (o.1.length = k) && o.1.all (fun i => decide (i ∈ from_ 0 k)) && decide (o.2 = from_ k m)) := by
  decide +kernel

/-- **The one that three orders see.** -/
theorem wOne_only : ∀ o ∈ labels,
    wOne.agrees o = !(decide (o ∈ [([], [0]), ([], [0, 1]), (([], [1, 0]) : Label)])) := by decide +kernel

end Witnesses

/-! ## Four fields in any nesting -/

/-- Four shared bits. -/
abbrev Four (c : Ty) : Prop := (Leaf.all c).length = 4

theorem size_pos : ∀ c : Ty, 0 < (Leaf.all c).length
  | .bit => Nat.one_pos
  | .pair a b => by
    show 0 < ((Leaf.all a).map Leaf.fst ++ (Leaf.all b).map Leaf.snd).length
    rw [List.length_append, List.length_map]
    exact Nat.lt_of_lt_of_le (size_pos a) (Nat.le_add_right _ _)

theorem size_pair (a b : Ty) : (Leaf.all (.pair a b)).length = (Leaf.all a).length + (Leaf.all b).length := by
  show ((Leaf.all a).map Leaf.fst ++ (Leaf.all b).map Leaf.snd).length = _
  rw [List.length_append, List.length_map, List.length_map]

/-- **The five nestings of four bits.** What holds for these holds for all. -/
theorem shapes {M : Ty → Prop} (h₁ : M (.pair .bit (.pair .bit (.pair .bit .bit))))
    (h₂ : M (.pair .bit (.pair (.pair .bit .bit) .bit))) (h₃ : M (.pair (.pair .bit .bit) (.pair .bit .bit)))
    (h₄ : M (.pair (.pair .bit (.pair .bit .bit)) .bit)) (h₅ : M (.pair (.pair (.pair .bit .bit) .bit) .bit)) :
    ∀ {c : Ty}, Four c → M c := by
  have one : ∀ {c : Ty}, (Leaf.all c).length = 1 → c = .bit := fun {c} h => by
    cases c with
    | bit => rfl
    | pair a b => rw [size_pair] at h; have := size_pos a; have := size_pos b; exfalso; omega
  have two : ∀ {c : Ty}, (Leaf.all c).length = 2 → c = .pair .bit .bit := fun {c} h => by
    cases c with
    | bit => cases h
    | pair a b =>
      rw [size_pair] at h; have := size_pos a; have := size_pos b
      rw [one (c := a) (by omega), one (c := b) (by omega)]
  have three : ∀ {c : Ty}, (Leaf.all c).length = 3 →
      c = .pair .bit (.pair .bit .bit) ∨ c = .pair (.pair .bit .bit) .bit := fun {c} h => by
    cases c with
    | bit => cases h
    | pair a b =>
      rw [size_pair] at h; have := size_pos a; have := size_pos b
      have : (Leaf.all a).length = 1 ∨ (Leaf.all a).length = 2 := by omega
      rcases this with ha | ha
      · rw [one ha, two (c := b) (by omega)]; exact .inl rfl
      · rw [two ha, one (c := b) (by omega)]; exact .inr rfl
  intro c h
  cases c with
  | bit => cases h
  | pair a b =>
    have h : _ = 4 := h
    rw [size_pair] at h; have := size_pos a; have := size_pos b
    have : (Leaf.all a).length = 1 ∨ (Leaf.all a).length = 2 ∨ (Leaf.all a).length = 3 := by omega
    rcases this with ha | ha | ha
    · rw [one ha]
      rcases three (c := b) (by omega) with e | e <;> rw [e] <;> assumption
    · rw [two ha, two (c := b) (by omega)]; exact h₃
    · rw [one (c := b) (by omega)]
      rcases three ha with e | e <;> rw [e] <;> assumption

section Four

variable {c : Ty}

/-- An order over the fields of `c`. -/
abbrev Order (c : Ty) : Type := List (Leaf c) × List (Leaf c)

/-- What is needed of the fields before the result. -/
theorem before_facts (h : Four c) : ∀ g ∈ parts (Leaf.all c), g.Nodup ∧ (rest g).length + g.length = 4 ∧
    ∀ g' ∈ parts (Leaf.all c), g'.length = g.length → (∀ l ∈ g', l ∈ g) → g' = g :=
  shapes (M := fun c => ∀ g ∈ parts (Leaf.all c), g.Nodup ∧ (rest g).length + g.length = 4 ∧
    ∀ g' ∈ parts (Leaf.all c), g'.length = g.length → (∀ l ∈ g', l ∈ g) → g' = g)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem mem_parts {o : Order c} (h : o ∈ orders c) : o.1 ∈ parts (Leaf.all c) := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact hg

/-- Names that begin with the fields `s`. -/
theorem names (h : Four c) {s : List (Leaf c)} (hs : s.Nodup) : ∃ π : Names c, ∃ r,
    [0, 1, 2, 3].map π.name = s ++ r := by
  let r := (Leaf.all c).filter fun l => !decide (l ∈ s)
  have hr : ∀ l, l ∈ r ↔ l ∉ s := fun l => mem_rest (g := s)
  have hn : (s ++ r).Nodup := List.nodup_append.mpr ⟨hs, (nodup_all c).sublist List.filter_sublist,
    fun x hx y hy e => (hr y).mp hy (e ▸ hx)⟩
  have all : ∀ l, l ∈ s ++ r := fun l => List.mem_append.mpr <| by
    by_cases hl : l ∈ s
    · exact .inl hl
    · exact .inr ((hr l).mpr hl)
  have h₄ : (s ++ r).length = 4 := Nat.le_antisymm
    (h ▸ length_le_of_nodup hn fun l _ => l.mem_all) (h ▸ length_le_of_nodup (nodup_all c) fun l _ => all l)
  refine ⟨.ofList (s ++ r) hn h₄ all, r, ?_⟩
  generalize s ++ r = p at hn h₄ all
  match p, h₄ with
  | [_, _, _, _], _ => rfl

theorem names_map (π : Names c) (s : List (Leaf c)) : (s.map π.label).map π.name = s := by
  rw [List.map_map]
  exact (List.map_congr_left fun l _ => π.name_label l).trans (List.map_id _)

theorem label_map (π : Names c) (s : List (Fin 4)) : (s.map π.name).map π.label = s := by
  rw [List.map_map]
  exact (List.map_congr_left fun i _ => π.label_name i).trans (List.map_id _)

/-- **A witness, with the names in a list, on the orders of `c`.** -/
theorem named (h : Four c) (w : Wit) (π : Names c) : ∃ (d : Tm [] c) (e e' : Tm [.shared c] .bit), ∀ o ∈ orders c,
    (SameOn d e e' (order o.1 o.2) ↔ w.agrees (o.1.map π.label, o.2.map π.label) = true) ∧
      (o.1.map π.label, o.2.map π.label) ∈ labels := by
  obtain ⟨d, e, e', hw⟩ := w.move π
  have inj : ∀ {l l' : Leaf c}, π.label l = π.label l' → l = l' := fun {l l'} h => by
    rw [← π.name_label l, h, π.name_label]
  have nodup : ∀ {s : List (Leaf c)}, s.Nodup → (s.map π.label).Nodup := fun hs =>
    List.pairwise_map.mpr (hs.imp fun h e => h (inj e))
  refine ⟨d, e, e', fun ⟨g, t⟩ ho => ⟨?_, ?_⟩⟩
  · have := hw (g.map π.label, t.map π.label)
    rwa [names_map, names_map] at this
  · obtain ⟨hg, hl, _⟩ := before_facts h _ (mem_parts ho)
    obtain ⟨ht, hr, hm⟩ := mem_orders ho
    refine mem_labels (nodup hg) (nodup ht) (fun i hi hi' => ?_) ?_
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
      obtain ⟨l', hl', e⟩ := List.mem_map.mp hi'
      exact hr l hl (inj e ▸ hl')
    · rw [List.length_map, List.length_map]
      change (rest g).length + g.length = 4 at hl
      change t.length ≤ 1 ∨ t.length < (rest g).length at hm
      show t.length ≤ 1 ∨ t.length + g.length < 4
      omega

/-! ## What can't be left out -/

/-- **A witness for each class of orders**: two pieces that agree in all of the 108 orders but this one. -/
theorem only (h : Four c) {o : Order c} (ho : o ∈ orders c) {w : Wit} (hw : w ∈ rep o.1.length o.2.length) :
    ∃ (d : Tm [] c) (e e' : Tm [.shared c] .bit), ∀ q ∈ orders c, SameOn d e e' (order q.1 q.2) ↔ q ≠ o := by
  obtain ⟨g, t⟩ := o
  obtain ⟨hg, hlen, huniq⟩ := before_facts h _ (mem_parts ho)
  obtain ⟨ht, hr, hm⟩ := mem_orders ho
  change g.Nodup at hg
  change (rest g).length + g.length = 4 at hlen
  obtain ⟨π, r, hπ⟩ := names h (s := g ++ t) (List.nodup_append.mpr ⟨hg, ht, fun x hx y hy e => hr y hy (e ▸ hx)⟩)
  have hg' : (from_ 0 g.length).map π.name = g := by
    unfold from_
    rw [List.map_take, List.map_drop, hπ, List.drop_zero, List.append_assoc, List.take_left]
  have ht' : (from_ g.length t.length).map π.name = t := by
    unfold from_
    rw [List.map_take, List.map_drop, hπ, List.append_assoc, List.drop_left, List.take_left]
  obtain ⟨d, e, e', hd⟩ := named h w π
  refine ⟨d, e, e', fun ⟨g', t'⟩ hq => ?_⟩
  obtain ⟨hd, hq'⟩ := hd _ hq
  have range : ∀ n, n ≤ 4 → n ∈ [0, 1, 2, 3, 4] := by decide
  have range' : ∀ n, n ≤ 3 → n ∈ [0, 1, 2, 3] := by decide
  rw [hd, rep_only g.length (range _ (by omega)) t.length (range' _ (by omega)) w hw _ hq', Bool.not_eq_true',
    ← Bool.not_eq_true, not_congr]
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, List.all_eq_true]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have h₁ : (g'.map π.label).length = g.length := h₁
    have h₃ : t'.map π.label = from_ g.length t.length := h₃
    rw [List.length_map] at h₁
    have e₁ : g' = g := huniq g' (mem_parts hq) h₁ fun l hl => by
      have := List.mem_map_of_mem (f := π.name) (of_decide_eq_true (h₂ _ (List.mem_map_of_mem hl)))
      rwa [π.name_label, hg'] at this
    have e₂ : t' = t := by rw [← names_map π t', h₃, ht']
    rw [e₁, e₂]
  · intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨⟨List.length_map _, fun i hi => decide_eq_true ?_⟩, ?_⟩
    · have hi : i ∈ g'.map π.label := hi
      exact ((congrArg (List.map π.label) hg'.symm).trans (label_map π _)) ▸ hi
    · show t'.map π.label = _
      exact (congrArg _ ht'.symm).trans (label_map π _)

/-- **For two fields `a` and `m`** two pieces that differ in the result and then `a`, alone or with `m`, and agree in the
other 105 orders. -/
theorem one_or_two (h : Four c) {a m : Leaf c} (ham : a ≠ m) : ∃ (d : Tm [] c) (e e' : Tm [.shared c] .bit),
    ∀ q ∈ orders c, SameOn d e e' (order q.1 q.2) ↔ q ∉ [([], [a]), ([], [a, m]), (([], [m, a]) : Order c)] := by
  obtain ⟨π, r, hπ⟩ := names h (s := [a, m])
    (List.nodup_cons.mpr ⟨fun h => ham (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩)
  have ha : π.name 0 = a := (List.cons.inj hπ).1
  have hm : π.name 1 = m := (List.cons.inj (List.cons.inj hπ).2).1
  have ha' : π.label a = 0 := ha ▸ π.label_name 0
  have hm' : π.label m = 1 := hm ▸ π.label_name 1
  obtain ⟨d, e, e', hd⟩ := named h wOne π
  refine ⟨d, e, e', fun ⟨g', t'⟩ hq => ?_⟩
  obtain ⟨hd, hq'⟩ := hd _ hq
  rw [hd, wOne_only _ hq', Bool.not_eq_true', decide_eq_false_iff_not, not_congr]
  constructor
  · intro h
    have := List.mem_map_of_mem (f := fun o : Label => ((o.1.map π.name, o.2.map π.name) : Order c)) h
    show (g', t') ∈ _
    have e : ((g'.map π.label).map π.name, (t'.map π.label).map π.name) = (g', t') := by rw [names_map, names_map]
    rw [← e, ← ha, ← hm]
    exact this
  · intro h
    have := List.mem_map_of_mem (f := fun o : Order c => ((o.1.map π.label, o.2.map π.label) : Label)) h
    show (g'.map π.label, t'.map π.label) ∈ _
    rw [← ha', ← hm']
    exact this

/-! ## Which families decide -/

/-- The orders in `F` decide every client that shares the result of a piece in a common environment. -/
def Decides (F : List (Order c)) : Prop :=
  ∀ (d : Tm [] c) (e e' : Tm [.shared c] .bit), (∀ o ∈ F, SameOn d e e' (order o.1 o.2)) →
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))

/-- The 80 orders that no family can do without: `chosen`, but for the result and then one field. -/
def needed (c : Ty) : List (Order c) := (chosen c).filter fun o => !(decide (o.1 = []) && decide (o.2.length = 1))

/-- **The criterion**: the 80 orders, and for any two fields `a` and `m` the result and then `a`, alone or with `m`. -/
structure Enough (F : List (Order c)) : Prop where
  all : ∀ o ∈ needed c, o ∈ F
  one : ∀ a m : Leaf c, a ≠ m → ([], [a]) ∈ F ∨ ([], [a, m]) ∈ F ∨ ([], [m, a]) ∈ F

theorem needed_rep (h : Four c) : ∀ o ∈ needed c, (rep o.1.length o.2.length).isSome = true :=
  shapes (M := fun c => ∀ o ∈ needed c, (rep o.1.length o.2.length).isSome = true)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem needed_none (h : Four c) : ([], []) ∈ needed c ∧ ∀ l ∈ Leaf.all c, ([l], []) ∈ needed c :=
  shapes (M := fun c => ([], []) ∈ needed c ∧ ∀ l ∈ Leaf.all c, ([l], []) ∈ needed c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem needed_three (h : Four c) : ∀ t ∈ seqs (Leaf.all c) 3, t.length = 3 → ([], t) ∈ needed c :=
  shapes (M := fun c => ∀ t ∈ seqs (Leaf.all c) 3, t.length = 3 → ([], t) ∈ needed c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- **Exactly these families of the 108 orders decide every client**, in every nesting of four bits. -/
theorem decides_iff (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ orders c) : Decides F ↔ Enough F := by
  constructor
  · intro hd
    refine ⟨fun o ho => ?_, fun a m ham => ?_⟩
    · have ho' : o ∈ orders c := (List.mem_filter.mp (List.mem_filter.mp ho).1).1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (needed_rep h o ho)
      obtain ⟨d, e, e', he⟩ := only h ho' (w := w) hw
      refine Decidable.byContradiction fun hn => ?_
      exact (he o ho').mp (fields_iff.mpr (hd d e e' fun q hq => (he q (hF q hq)).mpr fun hqo => hn (hqo ▸ hq)) o ho') rfl
    · obtain ⟨d, e, e', he⟩ := one_or_two h ham
      refine Decidable.byContradiction fun hn => ?_
      rw [not_or, not_or] at hn
      have ho' : (([], [a]) : Order c) ∈ orders c := by
        refine List.mem_flatMap.mpr ⟨[], ?_, List.mem_map.mpr ⟨[a], List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩⟩
        · have none_ : ∀ s : List (Leaf c), s.filter (fun _ => false) = [] := fun s => by
            induction s with
            | nil => rfl
            | cons _ _ ih => exact ih
          exact none_ (Leaf.all c) ▸ filter_parts (fun _ => false) (Leaf.all c)
        · exact mem_seqs_of (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) (fun l _ => mem_rest.mpr List.not_mem_nil)
            (length_le_of_nodup (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun l _ => mem_rest.mpr List.not_mem_nil)
      refine (he _ ho').mp (fields_iff.mpr (hd d e e' fun q hq => (he q (hF q hq)).mpr fun hq' => ?_) _ ho')
        List.mem_cons_self
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hn.1 hq
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hn.2.1 hq
      · cases List.mem_singleton.mp hq'
        exact hn.2.2 hq
  · intro hE d e e' hs
    obtain ⟨m₀, m₁⟩ := needed_none h
    have use : ∀ o ∈ needed c, SameOn d e e' (order o.1 o.2) := fun o ho => hs o (hE.all o ho)
    have all4 : (rest ([] : List (Leaf c))).length = 4 := by
      have : rest ([] : List (Leaf c)) = Leaf.all c := List.filter_eq_self.mpr fun _ _ => rfl
      rw [this]; exact h
    have M : ∀ {a : Leaf c}, a ∉ [] → SameOn d e e' (order [] [a]) := (mixed (g := []) (Nat.le_of_eq all4.symm) (use _ m₀) (fun l _ => use _ (m₁ l l.mem_all))
      (fun {k l m} _ _ _ h₁ h₂ h₃ => use _ (needed_three h _ (mem_seqs_of
        (List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim h₁ fun h => h₂ (List.mem_singleton.mp h),
          List.nodup_cons.mpr ⟨fun h => h₃ (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩⟩)
        (fun l _ => l.mem_all) (Nat.le_refl 3)) rfl))
      (fun {a m} _ _ ham => (hE.one a m ham).imp (hs _) (Or.imp (hs _) (hs _)))).1
    have key : ∀ o ∈ chosen c, SameOn d e e' (order o.1 o.2) := fun o ho => by
      by_cases hn : o ∈ needed c
      · exact use o hn
      have hb : ¬ _ := fun hb => hn (List.mem_filter.mpr ⟨ho, hb⟩)
      rw [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at hb
      obtain ⟨g, t⟩ := o
      obtain ⟨rfl, hl⟩ := hb
      match t, hl with
      | [a], _ => exact M List.not_mem_nil
    exact fun {_} t => parity_iff.mp key t

/-! ## How many -/

/-- The result and then one of two fields, or both of them: any deciding family has one of the first three. -/
def block (a m : Leaf c) : List (Order c) := [([], [a]), ([], [a, m]), ([], [m, a])]
/-- Any deciding family without the result and then `a` has one of these two. -/
def pairBlock (a m : Leaf c) : List (Order c) := [([], [a, m]), ([], [m, a])]

/-- 84 disjoint blocks. -/
def blocks (c : Ty) : List (List (Order c)) := (needed c).map ([·]) ++ match Leaf.all c with
  | [k, l, m, n] => [block k l, block l m, block m n, block n k]
  | _ => []
/-- 86 disjoint blocks. -/
def blocksWithout (a : Leaf c) : List (List (Order c)) :=
  (needed c).map ([·]) ++ match (Leaf.all c).filter fun l => !decide (l = a) with
    | [k, l, m] => [pairBlock a k, pairBlock a l, pairBlock a m, block k l, block l m, block m k]
    | _ => []

theorem blocks_facts (h : Four c) : ((blocks c).flatten.Nodup ∧ (blocks c).length = 84) ∧
    ∀ a ∈ Leaf.all c, (blocksWithout a).flatten.Nodup ∧ (blocksWithout a).length = 86 :=
  shapes (M := fun c => ((blocks c).flatten.Nodup ∧ (blocks c).length = 84) ∧
    ∀ a ∈ Leaf.all c, (blocksWithout a).flatten.Nodup ∧ (blocksWithout a).length = 86)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem size_needed {F : List (Order c)} (h : Four c) (hE : Enough F) :
    84 ≤ F.length ∧ ∀ a, ([], [a]) ∉ F → 86 ≤ F.length := by
  obtain ⟨⟨hn, hl⟩, hw⟩ := blocks_facts h
  have one : ∀ b ∈ (needed c).map ([·]), ∃ x ∈ b, x ∈ F := fun b hb => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
    exact ⟨o, List.mem_cons_self, hE.all o ho⟩
  have two : ∀ {a m : Leaf c}, a ≠ m → ∃ x ∈ block a m, x ∈ F := fun {a m} ham => by
    rcases hE.one a m ham with h | h | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
  constructor
  · refine hl ▸ hits hn fun b hb => ?_
    rcases List.mem_append.mp hb with hb | hb
    · exact one b hb
    have nd := nodup_all c
    generalize Leaf.all c = L at hb nd
    revert hb
    split
    · intro hb
      simp only [List.nodup_cons, List.mem_cons, not_or] at nd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact two nd.1.1
      · exact two nd.2.1.1
      · exact two nd.2.2.1.1
      · exact two (Ne.symm nd.1.2.2.1)
    · exact fun hb => (List.not_mem_nil hb).elim
  · intro a ha
    have pair : ∀ {m : Leaf c}, a ≠ m → ∃ x ∈ pairBlock a m, x ∈ F := fun {m} ham => by
      rcases hE.one a m ham with h | h | h
      · exact (ha h).elim
      · exact ⟨_, List.mem_cons_self, h⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
    obtain ⟨hn, hl⟩ := hw a a.mem_all
    refine hl ▸ hits hn fun b hb => ?_
    rcases List.mem_append.mp hb with hb | hb
    · exact one b hb
    have nd := (nodup_all c).sublist (List.filter_sublist (p := fun l => !decide (l = a)))
    have na : ∀ l ∈ (Leaf.all c).filter fun l => !decide (l = a), a ≠ l := fun l hl e => by
      have := (List.mem_filter.mp hl).2
      rw [decide_eq_true e.symm] at this
      cases this
    generalize ((Leaf.all c).filter fun l => !decide (l = a)) = L at hb nd na
    revert hb
    split
    · intro hb
      simp only [List.nodup_cons, List.mem_cons, not_or] at nd
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb na
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact pair na.1
      · exact pair na.2.1
      · exact pair na.2.2
      · exact two nd.1.1
      · exact two nd.2.1.1
      · exact two (Ne.symm nd.1.2.1)
    · exact fun hb => (List.not_mem_nil hb).elim

/-- The 80 orders, and the result and then two fields, once for any two. -/
def halfPairs (c : Ty) : List (Order c) := needed c ++ match Leaf.all c with
  | [k, l, m, n] => [([], [k, l]), ([], [k, m]), ([], [k, n]), ([], [l, m]), ([], [l, n]), ([], [m, n])]
  | _ => []

/-- The numbers of orders: 108 of step REP29, 92 of step REP32, and those of this step. -/
theorem counts (h : Four c) : ((orders c).length = 108 ∧ (fewer c).length = 92) ∧ (chosen c).length = 84 ∧
    (needed c).length = 80 ∧ (halfPairs c).length = 86 :=
  shapes (M := fun c => ((orders c).length = 108 ∧ (fewer c).length = 92) ∧ (chosen c).length = 84 ∧
    (needed c).length = 80 ∧ (halfPairs c).length = 86)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem half_facts (h : Four c) : (∀ o ∈ halfPairs c, o ∈ fewer c) ∧ (∀ a ∈ Leaf.all c, ([], [a]) ∉ fewer c) ∧
    ∀ a ∈ Leaf.all c, ∀ m ∈ Leaf.all c, a = m ∨ ([], [a, m]) ∈ halfPairs c ∨ ([], [m, a]) ∈ halfPairs c :=
  shapes (M := fun c => (∀ o ∈ halfPairs c, o ∈ fewer c) ∧ (∀ a ∈ Leaf.all c, ([], [a]) ∉ fewer c) ∧
    ∀ a ∈ Leaf.all c, ∀ m ∈ Leaf.all c, a = m ∨ ([], [a, m]) ∈ halfPairs c ∨ ([], [m, a]) ∈ halfPairs c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- **84 is the least number, and `chosen` the one family of that size.** Of the 108 orders:

* the 84 in `chosen` decide every client;
* a family that decides every client has at least 84 orders;
* if it has fewer than 86, all of `chosen` is in it. -/
theorem least (h : Four c) : (Decides (chosen c) ∧ (chosen c).length = 84) ∧
    ∀ F : List (Order c), (∀ o ∈ F, o ∈ orders c) → Decides F →
      84 ≤ F.length ∧ (F.length < 86 → ∀ o ∈ chosen c, o ∈ F) := by
  refine ⟨⟨fun d e e' hs => parity_iff.mp hs, (counts h).2.1⟩, fun F hF hd => ?_⟩
  have hE := (decides_iff h hF).mp hd
  obtain ⟨h₁, h₂⟩ := size_needed h hE
  refine ⟨h₁, fun hl o ho => ?_⟩
  by_cases hn : o ∈ needed c
  · exact hE.all o hn
  have hb : ¬ _ := fun hb => hn (List.mem_filter.mpr ⟨ho, hb⟩)
  rw [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at hb
  obtain ⟨g, t⟩ := o
  obtain ⟨rfl, ht⟩ := hb
  match t, ht with
  | [a], _ => exact Decidable.byContradiction fun ha => Nat.not_le.mpr hl (h₂ a ha)

/-- **Among the 92 orders of step REP32** 86 are enough, and no fewer. -/
theorem least_fewer (h : Four c) : ((∀ o ∈ halfPairs c, o ∈ fewer c) ∧ Decides (halfPairs c) ∧ (halfPairs c).length = 86) ∧
    ∀ F : List (Order c), (∀ o ∈ F, o ∈ fewer c) → Decides F → 86 ≤ F.length := by
  obtain ⟨h₁, h₂, h₃⟩ := half_facts h
  have sub : ∀ o ∈ fewer c, o ∈ orders c := fun o ho => (List.mem_filter.mp ho).1
  refine ⟨⟨h₁, (decides_iff h fun o ho => sub o (h₁ o ho)).mpr ⟨fun o ho => List.mem_append_left _ ho,
    fun a m ham => .inr ((h₃ a a.mem_all m m.mem_all).resolve_left ham)⟩, (counts h).2.2.2⟩, fun F hF hd => ?_⟩
  have hE := (decides_iff h fun o ho => sub o (hF o ho)).mp hd
  match ha : Leaf.all c with
  | [] => rw [Four, ha] at h; cases h
  | a :: _ => exact (size_needed h hE).2 a fun h' => h₂ a a.mem_all (hF _ h')

end Four

/-! ## Controls: three fields and two -/

open Cleap.Tests.REP27Env (Fields)
open Cleap.Tests.REP29Three (needed_orders open_orders)

/-- For one, two and three fields the rule keeps what steps REP29 and REP32 found necessary: 3, 8 and 23 orders. -/
example : chosen .bit = orders .bit ∧ chosen (.pair .bit .bit) = orders (.pair .bit .bit) ∧
    (chosen Fields).length = 23 := by decide +kernel
theorem chosen_three : (∀ o ∈ chosen Fields, o ∈ needed_orders) ∧ ∀ o ∈ needed_orders, o ∈ chosen Fields := by
  decide +kernel

/-- A witness of step REP29 (`only_y_ba`), written as trees of coins: it differs in the result, the second field and then
the first, and in no other of the 26 orders. -/
def pickFields : Leaf Fields → Field
  | .fst .bit => .see 1 (.wait 2) (also 2 (.out false))
  | .snd (.fst .bit) => .see 0 (.wait 2) (.wait 1)
  | .snd (.snd .bit) => .wait 0
def pickPieces : Piece (Leaf Fields) × Piece (Leaf Fields) :=
  (.ask (.snd (.snd .bit)) (.toss (.out false) (.out false)), .toss (.ask (.snd (.snd .bit)) (.out false))
    (.ask (.snd (.snd .bit)) (.out false)))
theorem three_recovered : ∀ o ∈ orders Fields,
    SameOn (env pickFields) pickPieces.1.tm pickPieces.2.tm (order o.1 o.2) ↔ o ≠ ([], [.snd (.fst .bit), .fst .bit]) := by
  have h : (orders Fields).all (fun o => decide (obs pickFields pickPieces.1 o.1 o.2 = obs pickFields pickPieces.2 o.1 o.2) ==
      !decide (o = ([], [.snd (.fst .bit), .fst .bit]))) = true := by decide +kernel
  intro o ho
  have h := eq_of_beq (List.all_eq_true.mp h o ho)
  rw [same_iff]
  refine decide_eq_true_iff.symm.trans ?_
  rw [h, Bool.not_eq_true', decide_eq_false_iff_not]

/-- An order that the others imply: for three fields the result and then one field. -/
theorem three_dropped {d : Tm [] Fields} {e e' : Tm [.shared Fields] .bit}
    (h : ∀ o ∈ needed_orders, SameOn d e e' (order o.1 o.2)) : ∀ o ∈ open_orders, SameOn d e e' (order o.1 o.2) :=
  fun o ho => chosen_orders (fun o ho => h o (chosen_three.1 o ho)) o
    ((Cleap.Tests.REP29Three.two_lists o).mpr (List.mem_append_right _ ho))

/-- **The first failure**: with two fields left the result and then two fields isn't among the orders, so the result and
then one field has nothing longer to follow from. The rule keeps it, and it is needed. -/
example : ([], [.fst .bit]) ∈ chosen (.pair .bit .bit) ∧
    ∃ (d : Tm [] (.pair .bit .bit)) (e e' : Tm [.shared (.pair .bit .bit)] .bit),
      ∀ o ∈ orders (.pair .bit .bit), SameOn d e e' (order o.1 o.2) ↔ o ≠ ([], [.fst .bit]) :=
  ⟨by decide +kernel, _, _, _, Cleap.Tests.REP32Three.two_fields_need.1⟩

/-- **The negative control for four fields**: `chosen` without any one of its 84 orders doesn't decide. -/
example {c : Ty} (h : Four c) {o : Order c} (ho : o ∈ chosen c) : ¬ Decides ((chosen c).filter fun q => !decide (q = o)) := by
  intro hd
  have hF : ∀ q ∈ (chosen c).filter fun q => !decide (q = o), q ∈ orders c := fun q hq =>
    (List.mem_filter.mp (List.mem_filter.mp hq).1).1
  have hlt : ((chosen c).filter fun q => !decide (q = o)).length < (chosen c).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨o, ho, by rw [decide_eq_true rfl]; exact Bool.false_ne_true⟩
  exact Nat.not_le.mpr hlt ((counts h).2.1 ▸ ((least h).2 _ hF hd).1)

/-- info: 'Cleap.Trace.Obs.FieldsEnv.parity_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parity_iff
/-- info: 'Cleap.Trace.Obs.Coins.same_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_iff
/-- info: 'Cleap.Trace.Obs.Coins.Wit.move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Wit.move
/-- info: 'Cleap.Tests.REP38Four.only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms only
/-- info: 'Cleap.Tests.REP38Four.decides_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decides_iff
/-- info: 'Cleap.Tests.REP38Four.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least
/-- info: 'Cleap.Tests.REP38Four.least_fewer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_fewer
/-- info: 'Cleap.Tests.REP38Four.three_recovered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_recovered
/-- info: 'Cleap.Tests.REP38Four.three_dropped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_dropped

end Cleap.Tests.REP38Four
