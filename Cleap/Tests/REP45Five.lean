import Cleap.Bridge.REP45Mixed
import Cleap.Bridge.REP45Need
import Cleap.Tests.REP38Four

/-!
# Cleap.Tests.REP45Five: which orders five shared fields need (step REP45)

doc/TASK-LEAN-AFTER-692.md; results in doc/reports/REPORT-REP45.md. An order asks for some fields, the result, and more
fields. Step REP29 has 552 orders for five fields that decide every client, and step REP38 leaves 397 of them
(`chosen`). All of this holds for five bits in any nesting `c` (`Five c`).

* **`decides_iff`**: exactly which families of the 552 decide every client.
* **`least`**: 397 is the least number.
* **`another_least`**: `chosen` isn't the only family of that size. Another has ten orders that `chosen` leaves out.
* `must`: how one witness over the labels gives, for any names in any nesting, a set of orders of which a deciding family
  has one. `rep_only`, `one_only` and `two_only` check the witnesses against all 552.
* Control: the same definitions and theorems with four labels give the criterion of step REP38 again (`four_recovered`).
-/

namespace Cleap.Tests.REP45Five

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins Cleap.Trace.Obs.Coins.Any
open Cleap.Tests.REP38Four (Decides)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## The criterion, over any list of fields -/

section Criterion

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The orders that no family can do without: no field after the result; or all but one of the fields that are left; or
only one field is left. -/
def neededOf (xs : List α) : List (List α × List α) := (ordersOf xs).filter fun o => decide (o.2.length = 0) ||
  (decide (o.2.length + o.1.length + 1 = xs.length) || decide (o.1.length + 1 = xs.length))

/-- **The criterion for five fields.** -/
structure Enough (xs : List α) (F : List (List α × List α)) : Prop where
  all : ∀ o ∈ neededOf xs, o ∈ F
  /-- After the result `a`, alone or with `m`, if at most one field comes before it. -/
  one : ∀ g ∈ parts xs, g.length ≤ 1 → ∀ a ∈ xs, ∀ m ∈ xs, a ∉ g ∧ m ∉ g ∧ a ≠ m →
    (g, [a]) ∈ F ∨ (g, [a, m]) ∈ F ∨ (g, [m, a]) ∈ F
  /-- After the result `a` and then `b`, alone or with `m` anywhere, if no field comes before it. -/
  two : ∀ a ∈ xs, ∀ b ∈ xs, ∀ m ∈ xs, a ≠ b ∧ a ≠ m ∧ b ≠ m →
    ([], [a, b]) ∈ F ∨ ([], [a, b, m]) ∈ F ∨ ([], [a, m, b]) ∈ F ∨ ([], [m, a, b]) ∈ F

instance (xs : List α) (F : List (List α × List α)) : Decidable (Enough xs F) :=
  have one : Decidable (∀ g ∈ parts xs, g.length ≤ 1 → ∀ a ∈ xs, ∀ m ∈ xs, a ∉ g ∧ m ∉ g ∧ a ≠ m →
    (g, [a]) ∈ F ∨ (g, [a, m]) ∈ F ∨ (g, [m, a]) ∈ F) := inferInstance
  have two : Decidable (∀ a ∈ xs, ∀ b ∈ xs, ∀ m ∈ xs, a ≠ b ∧ a ≠ m ∧ b ≠ m →
    ([], [a, b]) ∈ F ∨ ([], [a, b, m]) ∈ F ∨ ([], [a, m, b]) ∈ F ∨ ([], [m, a, b]) ∈ F) := inferInstance
  if h₁ : ∀ o ∈ neededOf xs, o ∈ F then
    match one, two with
    | .isTrue h₂, .isTrue h₃ => .isTrue ⟨h₁, h₂, h₃⟩
    | .isFalse h₂, _ => .isFalse fun h => h₂ h.one
    | _, .isFalse h₃ => .isFalse fun h => h₃ h.two
  else .isFalse fun h => h₁ h.all

variable {f : α → β} (hf : ∀ {x y}, f x = f y → x = y)
include hf

theorem neededOf_rename (xs : List α) : neededOf (xs.map f) = (neededOf xs).map (rename f) := by
  unfold neededOf
  rw [ordersOf_rename hf, List.filter_map]
  refine congrArg _ (List.filter_congr fun o _ => ?_)
  simp only [Function.comp, rename, List.length_map]

/-- **The names of the fields don't matter.** -/
theorem Enough.rename {xs : List α} {F : List (List α × List α)} (h : Enough xs F) :
    Enough (xs.map f) (F.map (rename f)) := by
  have put : ∀ {o}, o ∈ F → Any.rename f o ∈ F.map (Any.rename f) := List.mem_map_of_mem
  refine ⟨fun o ho => ?_, fun g hg hl a ha m hm ⟨hag, hmg, ham⟩ => ?_, fun a ha b hb m hm ⟨hab, ham, hbm⟩ => ?_⟩
  · rw [neededOf_rename hf] at ho
    obtain ⟨o, ho', rfl⟩ := List.mem_map.mp ho
    exact put (h.all o ho')
  · rw [parts_rename] at hg
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
    exact (h.one g hg' (by rwa [List.length_map] at hl) a ha' m hm' ⟨fun h => hag ((mem_rename hf).mpr h),
      fun h => hmg ((mem_rename hf).mpr h), fun e => ham (congrArg f e)⟩).imp put (Or.imp put put)
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
    exact (h.two a ha' b hb' m hm' ⟨fun e => hab (congrArg f e), fun e => ham (congrArg f e),
      fun e => hbm (congrArg f e)⟩).imp put (Or.imp put (Or.imp put put))

end Criterion

/-! ## Necessity, for any number of fields -/

section Necessity

variable {c : Ty} {k n : Nat} {F : List (List (Leaf c) × List (Leaf c))}

/-- **What one witness says**: its pieces differ in the orders `seen` alone, so a family that decides every client has one
of these orders, for any names and in any nesting. All of them have the same fields `a` before the result. -/
theorem must (hF : ∀ o ∈ F, o ∈ orders c) (hd : Decides F) (π : Names c k) {w : Wit k n} {a : List (Fin k)}
    {seen : List (List (Fin k))} (h : w.Only (seen.map (a, ·))) (ha : a ∈ parts (every k)) {t : List (Fin k)} (ht : t ∈ seen)
    (ho : rename π.name (a, t) ∈ orders c) : ∃ t ∈ seen, rename π.name (a, t) ∈ F := by
  obtain ⟨d, e, e', he⟩ := Wit.sees h π
  refine Decidable.byContradiction fun hn => ?_
  refine (he _ ho).mp (fields_iff.mpr (hd d e e' fun q hq => (he q (hF q hq)).mpr fun hs => hn ?_) _ ho) ?_
  · obtain ⟨s, hs, e⟩ := List.mem_map.mp hs
    have := π.put_norm (hF q hq)
    rw [← e, π.put_eq ((mem_ordersOf (nodup_all c)).mp ho).1] at this
    exact ⟨s, hs, this ▸ hq⟩
  · rw [π.norm_eq ha]
    exact List.mem_map_of_mem ht

/-- So many labels from this one on. -/
def from_ {k : Nat} (i j : Nat) : List (Fin k) := ((every k).drop i).take j

/-- **An order that nothing else replaces**: if a witness for its two lengths differs in one order alone. -/
theorem only (hk : (Leaf.all c).length = k) (hF : ∀ o ∈ F, o ∈ orders c) (hd : Decides F)
    {o : List (Leaf c) × List (Leaf c)} (ho : o ∈ orders c) {w : Wit k n}
    (h : w.Only ([from_ o.1.length o.2.length].map (from_ 0 o.1.length, ·))) : o ∈ F := by
  obtain ⟨g, t⟩ := o
  obtain ⟨hg, ht, hr, _⟩ := (mem_ordersOf (nodup_all c)).mp ho
  have hg' : g.Nodup := parts_eq (nodup_all c) hg ▸ (nodup_all c).sublist List.filter_sublist
  obtain ⟨π, r, hπ⟩ := Names.start hk (s := g ++ t)
    (List.nodup_append.mpr ⟨hg', ht, fun x hx y hy e => (hr y hy).2 (e ▸ hx)⟩)
  have e : rename π.name (from_ 0 g.length, from_ g.length t.length) = (g, t) := by
    unfold rename from_
    refine Prod.ext ?_ ?_
    · show (((every k).drop 0).take g.length).map π.name = g
      rw [List.map_take, List.map_drop, hπ, List.drop_zero, List.append_assoc, List.take_left]
    · show (((every k).drop g.length).take t.length).map π.name = t
      rw [List.map_take, List.map_drop, hπ, List.append_assoc, List.drop_left, List.take_left]
  obtain ⟨_, hs, h⟩ := must hF hd π h (parts_take _ _) List.mem_cons_self (by rw [e]; exact ho)
  cases List.mem_singleton.mp hs
  exact e ▸ h

end Necessity

/-! ## The witnesses, over the labels -/

section Witnesses

variable {k n : Nat}

/-- Look at a coin, and go on in the same way. -/
def also (j : Fin n) (f : Field n) : Field n := .see j f f
/-- Show a coin. -/
def shows (j : Fin n) : Field n := .see j (.out false) (.out true)
def no : Piece (Fin k) := .out false

/-- One for each label. -/
def five {β : Type} (a b c d e : β) : Fin 5 → β
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

/-- The result alone: the piece makes the one choice of the environment, or none. -/
def w00 : Wit 5 1 := ⟨[], fun _ => 0, fun _ => .wait 0, (.ask 0 no, no), by decide⟩
/-- One field and then the result, and the same for two to five. -/
def w10 : Wit 5 2 := ⟨[0], fun _ => 1, five (.wait 1) (.wait 0) (.wait 0) (.wait 0) (.wait 0), (.ask 1 no, no), by decide⟩
def w20 : Wit 5 3 := ⟨[0, 1], five 1 2 0 0 0, five (.wait 1) (.wait 2) (.wait 0) (.wait 0) (.wait 0), (.ask 2 no, no),
  by decide⟩
def w30 : Wit 5 4 := ⟨[0, 1, 2], five 1 2 3 0 0, five (.wait 1) (.wait 2) (.wait 3) (.wait 0) (.wait 0), (.ask 3 no, no),
  by decide⟩
def w40 : Wit 5 5 := ⟨[0, 1, 2, 3], five 1 2 3 4 0, five (.wait 1) (.wait 2) (.wait 3) (.wait 4) (.wait 0),
  (.ask 4 no, no), by decide⟩
def w50 : Wit 5 5 := ⟨[0, 1, 2, 3, 4], id, .wait, (no, .out true), by decide⟩

/-- **The result and then `0`, `1`, `2`, `3`, in that order.** All fields look at the coin `0` first, and the field `4` is
that coin. `1` looks at two coins in an order that the coin `0` chooses. Only `2` after `0` and `1`, and then `3`, see
which. -/
def w04 : Wit 5 6 := ⟨[], fun _ => 0, five (also 0 (.wait 1))
  (.see 0 (also 1 (also 3 (.wait 2))) (also 2 (also 3 (.wait 1))))
  (also 0 (also 1 (also 2 (.see 3 (also 4 (.wait 5)) (also 5 (.wait 4))))))
  (also 0 (also 1 (also 2 (also 3 (.see 4 (also 5 (.out false)) (.wait 5)))))) (.wait 0), swap 4, by decide⟩
/-- `0`, the result, and then `1`, `2`, `3`: the environment of step REP38 for the result and three fields, behind one. -/
def w13 : Wit 5 5 := ⟨[0], fun _ => 4, five (.wait 4) (also 0 (.wait 1))
  (.see 0 (also 1 (also 3 (.wait 2))) (also 2 (also 3 (.wait 1)))) (also 1 (also 2 (shows 3))) (.wait 0), swap 4,
  by decide⟩
/-- `0`, `1`, the result, and then `2`, `3`: the environment `pick` of step REP29, behind two fields. -/
def w22 : Wit 5 5 := ⟨[0, 1], five 3 4 0 0 0, five (.wait 3) (.wait 4) (.see 0 (.wait 2) (.wait 1))
  (.see 1 (.wait 2) (also 2 (.out false))) (.wait 0), swap 4, by decide⟩
/-- `0`, `1`, `2`, the result, and then `3`: the pieces of step REP27 for two fields, behind three. -/
def w31 : Wit 5 4 := ⟨[0, 1, 2], five 1 2 3 0 0, five (.wait 1) (.wait 2) (.wait 3) (shows 0) (.wait 0), swap 4,
  by decide⟩
/-- Four fields, the result, and then the last field, which shows its coin. -/
def w41 : Wit 5 5 := ⟨[0, 1, 2, 3], five 1 2 3 4 0, five (.wait 1) (.wait 2) (.wait 3) (.wait 4) (shows 0), swap 4,
  by decide⟩

/-- The result and then `0`, alone or with `1`: `0` looks at one coin or at two. -/
def one0 : Wit 5 3 := ⟨[], fun _ => 0, five (.see 0 (.wait 1) (also 1 (.wait 2))) (.wait 0) (also 1 (.wait 2))
  (also 1 (.wait 2)) (also 1 (.wait 2)), swap 1, by decide⟩
/-- The same behind the field `0`. -/
def one1 : Wit 5 4 := ⟨[0], fun _ => 3, five (.wait 3) (.see 0 (.wait 1) (also 1 (.wait 2))) (.wait 0) (also 1 (.wait 2))
  (also 1 (.wait 2)), swap 2, by decide⟩
/-- **The result and then `0`, `1`, alone or with `2` anywhere.** `0` makes one choice. `1` alone makes the same choices
for both values of the coin `0`, but after `0` it doesn't. -/
def two0 : Wit 5 4 := ⟨[], fun _ => 0, five (also 0 (.wait 1))
  (.see 0 (.see 2 (.wait 1) (.see 1 (.wait 3) (.out true))) (.see 1 (.wait 2) (.see 2 (.wait 3) (.out true))))
  (.wait 0) (also 0 (also 1 (also 2 (.wait 3)))) (also 0 (also 1 (also 2 (.wait 3)))), swap 2, by decide⟩

/-- The witness for so many fields before and after the result. -/
def rep : Nat → Nat → Option ((n : Nat) × Wit 5 n)
  | 0, 0 => some ⟨_, w00⟩ | 0, 4 => some ⟨_, w04⟩
  | 1, 0 => some ⟨_, w10⟩ | 1, 3 => some ⟨_, w13⟩
  | 2, 0 => some ⟨_, w20⟩ | 2, 2 => some ⟨_, w22⟩
  | 3, 0 => some ⟨_, w30⟩ | 3, 1 => some ⟨_, w31⟩
  | 4, 0 => some ⟨_, w40⟩ | 4, 1 => some ⟨_, w41⟩
  | 5, 0 => some ⟨_, w50⟩
  | _, _ => none

/-- **Each of these witnesses tells one order apart**, of all 552. -/
theorem rep_only {i j : Nat} {w : (n : Nat) × Wit 5 n} (h : rep i j = some w) :
    w.2.Only ([from_ i j].map (from_ 0 i, ·)) := by
  unfold rep at h
  split at h <;> cases h
  · decide +kernel
  · exact Wit.only_swap 4 0 rfl rfl (by decide +kernel)
  · decide +kernel
  · exact Wit.only_swap 4 0 rfl rfl (by decide +kernel)
  · decide +kernel
  · exact Wit.only_swap 4 0 rfl rfl (by decide +kernel)
  · decide +kernel
  · exact Wit.only_swap 4 0 rfl rfl (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **The ones that three orders see.** -/
theorem one_only : one0.Only ([[0], [0, 1], [1, 0]].map ([], ·)) ∧ one1.Only ([[1], [1, 2], [2, 1]].map ([0], ·)) :=
  ⟨Wit.only_swap 1 0 rfl rfl (by decide +kernel), Wit.only_swap 2 0 rfl rfl (by decide +kernel)⟩

/-- **The one that four orders see.** -/
theorem two_only : two0.Only ([[0, 1], [0, 1, 2], [0, 2, 1], [2, 0, 1]].map ([], ·)) :=
  Wit.only_swap 2 0 rfl rfl (by decide +kernel)

end Witnesses

/-! ## Which families decide -/

/-- Five shared bits. -/
abbrev Five (c : Ty) : Prop := (Leaf.all c).length = 5

section Five

variable {c : Ty}

/-- An order over the fields of `c`. -/
abbrev Order (c : Ty) : Type := List (Leaf c) × List (Leaf c)

/-- The orders over the five labels. -/
abbrev labels : List (Label 5) := ordersOf (every 5)

theorem all_names (hk : (Leaf.all c).length = 5) : (every 5).map (Names.base hk).name = Leaf.all c :=
  Names.ofList_all (nodup_all c) hk (·.mem_all)

theorem needed_names (h : Five c) : neededOf (Leaf.all c) = (neededOf (every 5)).map (rename (Names.base h).name) := by
  rw [← neededOf_rename (Names.base h).inj, all_names]

theorem needed_rep (h : Five c) : ∀ o ∈ neededOf (Leaf.all c), (rep o.1.length o.2.length).isSome = true := by
  rw [needed_names h]
  intro o ho
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ho
  show (rep (s.1.map _).length (s.2.map _).length).isSome = true
  rw [List.length_map, List.length_map]
  exact (by decide +kernel : ∀ o ∈ neededOf (every 5), (rep o.1.length o.2.length).isSome = true) s hs

theorem rest_length (h : Five c) {o : Order c} (ho : o ∈ orders c) : (rest o.1).length + o.1.length = 5 :=
  (parts_length (nodup_all c) ((mem_ordersOf (nodup_all c)).mp ho).1).trans h

theorem short {g : List (Leaf c)} (hl : g.length ≤ 1) : g ∈ parts (Leaf.all c) := by
  match g, hl with
  | [], _ => exact parts_take (Leaf.all c) 0
  | [l], _ => exact parts_single l.mem_all

/-- **Exactly these families of the 552 orders decide every client**, in every nesting of five bits. -/
theorem decides_iff (h : Five c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ orders c) :
    Decides F ↔ Enough (Leaf.all c) F := by
  constructor
  · intro hd
    refine ⟨fun o ho => ?_, fun g hg hl a _ m _ ⟨hag, hmg, ham⟩ => ?_, fun a _ b _ m _ ⟨hab, ham, hbm⟩ => ?_⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (needed_rep h o ho)
      exact only h hF hd (List.mem_filter.mp ho).1 (rep_only hw)
    · have two : [a, m].Nodup := List.nodup_cons.mpr
        ⟨fun h => ham (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩
      have ho : (g, [a]) ∈ orders c := (mem_ordersOf (nodup_all c)).mpr ⟨hg, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
        fun l hl => ⟨l.mem_all, List.mem_singleton.mp hl ▸ hag⟩, .inl (Nat.le_refl 1)⟩
      match g, hl with
      | [], _ =>
        obtain ⟨π, r, hπ⟩ := Names.start h two
        have ha : π.name 0 = a := (List.cons.inj hπ).1
        have hm : π.name 1 = m := (List.cons.inj (List.cons.inj hπ).2).1
        subst ha hm
        obtain ⟨t, ht, hF⟩ := must hF hd π one_only.1 (a := []) (parts_take _ 0) List.mem_cons_self ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact .inl hF
        · exact .inr (.inl hF)
        · exact .inr (.inr hF)
      | [k], _ =>
        obtain ⟨π, r, hπ⟩ := Names.start h (s := [k, a, m]) (List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h | h
          · exact hag (List.mem_singleton.mpr h.symm)
          · exact hmg (List.mem_singleton.mpr (List.mem_singleton.mp h).symm), two⟩)
        have hk : π.name 0 = k := (List.cons.inj hπ).1
        have ha : π.name 1 = a := (List.cons.inj (List.cons.inj hπ).2).1
        have hm : π.name 2 = m := (List.cons.inj (List.cons.inj (List.cons.inj hπ).2).2).1
        subst hk ha hm
        obtain ⟨t, ht, hF⟩ := must hF hd π one_only.2 (a := [0]) (parts_take _ 1) List.mem_cons_self ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact .inl hF
        · exact .inr (.inl hF)
        · exact .inr (.inr hF)
    · have pair : [a, b].Nodup := List.nodup_cons.mpr
        ⟨fun h => hab (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩
      have hn : [a, b, m].Nodup := List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hab
        fun h => ham (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨fun h => hbm (List.mem_singleton.mp h),
          List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩⟩
      have ho : ([], [a, b]) ∈ orders c := (mem_ordersOf (nodup_all c)).mpr ⟨parts_take _ 0, pair,
        fun l _ => ⟨l.mem_all, List.not_mem_nil⟩, .inr ⟨m, m.mem_all, List.not_mem_nil, fun h =>
          (List.mem_cons.mp h).elim (Ne.symm ham) fun h => hbm (List.mem_singleton.mp h).symm⟩⟩
      obtain ⟨π, r, hπ⟩ := Names.start h hn
      have ha : π.name 0 = a := (List.cons.inj hπ).1
      have hb : π.name 1 = b := (List.cons.inj (List.cons.inj hπ).2).1
      have hm : π.name 2 = m := (List.cons.inj (List.cons.inj (List.cons.inj hπ).2).2).1
      subst ha hb hm
      obtain ⟨t, ht, hF⟩ := must hF hd π two_only (a := []) (parts_take _ 0) List.mem_cons_self ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact .inl hF
      · exact .inr (.inl hF)
      · exact .inr (.inr (.inl hF))
      · exact .inr (.inr (.inr hF))
  · intro hE d e e' hs
    have use : ∀ {o}, o ∈ orders c → (o.2.length = 0 ∨ o.2.length + o.1.length = 4 ∨ o.1.length = 4) →
        SameOn d e e' (order o.1 o.2) := fun {o} ho hl => hs o <| hE.all o <| List.mem_filter.mpr ⟨ho, by
      rw [Bool.or_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, h]
      exact hl.imp id (Or.imp (congrArg (· + 1)) (congrArg (· + 1)))⟩
    have none_ : ∀ g : List (Leaf c), SameOn d e e' (order g []) := fun g => by
      have hs : ∀ l, l ∈ (Leaf.all c).filter (fun l => decide (l ∈ g)) ↔ l ∈ g := fun l =>
        ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2, fun h => List.mem_filter.mpr ⟨l.mem_all, decide_eq_true h⟩⟩
      exact before (fun l => (hs l).mp) (fun l => (hs l).mpr) (use (o := (_, []))
        ((mem_ordersOf (nodup_all c)).mpr ⟨filter_parts _ _, .nil, fun _ h => (List.not_mem_nil h).elim,
          .inl (Nat.zero_le _)⟩) (.inl rfl))
    -- After the result all but one of the fields that are left.
    have most : ∀ {g t : List (Leaf c)}, g.length ≤ 1 → t.Nodup → (∀ l ∈ t, l ∉ g) → t.length + g.length = 4 →
        SameOn d e e' (order g t) := fun {g t} hg ht hr hl => by
      have hr' := parts_length (nodup_all c) (short hg)
      obtain ⟨b, hb, hbt⟩ := another (g := g) (s := t) (by
        show _ < ((Leaf.all c).filter _).length
        rw [h] at hr'
        omega)
      exact use (o := (g, t)) ((mem_ordersOf (nodup_all c)).mpr ⟨short hg, ht, fun l hl => ⟨l.mem_all, hr l hl⟩,
        .inr ⟨b, b.mem_all, hb, hbt⟩⟩) (.inr (.inl hl))
    refine fun {_} t => parity_iff.mp (fun o ho => ?_) t
    obtain ⟨ho, hc⟩ := List.mem_filter.mp ho
    have len := rest_length h ho
    by_cases hl : o.2.length = 0 ∨ o.2.length + o.1.length = 4 ∨ o.1.length = 4
    · exact use ho hl
    obtain ⟨g, t⟩ := o
    obtain ⟨hg, ht, hr, _⟩ := (mem_ordersOf (nodup_all c)).mp ho
    have ht' := (mem_orders ho).2.2
    change (rest g).length + g.length = 5 at len
    change ¬ (t.length = 0 ∨ t.length + g.length = 4 ∨ g.length = 4) at hl
    change t.length ≤ 1 ∨ t.length < (rest g).length at ht'
    rw [Bool.or_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at hc
    change t.length = 0 ∨ (rest g).length ≤ 1 ∨ ((rest g).length - t.length) % 2 = 1 at hc
    rw [not_or, not_or] at hl
    obtain ⟨h₀, h₁, h₂⟩ := hl
    match t with
    | [] => exact none_ g
    | [a] =>
      -- One field before the result.
      have ha : a ∉ g := (hr a List.mem_cons_self).2
      have := List.length_pos_of_mem (mem_rest.mpr ha)
      change 1 = 0 ∨ (rest g).length ≤ 1 ∨ ((rest g).length - 1) % 2 = 1 at hc
      change ¬ 1 + g.length = 4 at h₁
      have hg₁ : g.length = 1 := by omega
      refine (mixed (g := g) (by omega) (none_ g) (fun l _ => none_ _) (fun {k l m} hk hl hm h₁ h₂ h₃ => ?_)
        fun {a m} ha hm ham => ?_).1 ha
      · refine most (Nat.le_of_eq hg₁) (List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim h₁
          fun h => h₂ (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨fun h => h₃ (List.mem_singleton.mp h),
            List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩⟩) (fun x hx => ?_) (congrArg (3 + ·) hg₁)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hk
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl
        · exact List.mem_singleton.mp hx ▸ hm
      · exact (hE.one g hg (Nat.le_of_eq hg₁) a a.mem_all m m.mem_all ⟨ha, hm, ham⟩).imp (hs _) (Or.imp (hs _) (hs _))
    | [a, b] =>
      -- No field before the result.
      change 2 = 0 ∨ (rest g).length ≤ 1 ∨ ((rest g).length - 2) % 2 = 1 at hc
      change ¬ 2 + g.length = 4 at h₁
      change 2 ≤ 1 ∨ 2 < (rest g).length at ht'
      have hg₀ : g.length = 0 := by omega
      cases List.eq_nil_of_length_eq_zero hg₀
      exact mixed_two (g := []) (Nat.le_of_eq len.symm) (none_ _) (fun l _ => none_ _)
        (fun ht hr hl => most (Nat.zero_le 1) ht hr hl)
        (fun {a m} ha hm ham => (hE.one [] hg (Nat.zero_le 1) a a.mem_all m m.mem_all ⟨ha, hm, ham⟩).imp (hs _)
          (Or.imp (hs _) (hs _)))
        (fun {a b m} _ _ _ hab ham hbm => (hE.two a a.mem_all b b.mem_all m m.mem_all ⟨hab, ham, hbm⟩).imp (hs _)
          (Or.imp (hs _) (Or.imp (hs _) (hs _))))
        List.not_mem_nil List.not_mem_nil fun e => (List.nodup_cons.mp ht).1 (List.mem_singleton.mpr e)
    | _ :: _ :: _ :: t =>
      exfalso
      rw [List.length_cons, List.length_cons, List.length_cons] at hc h₁ ht'
      omega

/-! ## How many -/

/-- The orders under the five labels, as numbers: another number for each order. -/
def code (o : Label 5) : Nat :=
  o.2.foldl (fun n i => 6 * n + (i.val + 1)) 0 * 32 + o.1.foldl (fun n i => n + 2 ^ i.val) 0

/-- No number twice, and none whose bit is set in `m`. -/
def distinct : Nat → List Nat → Bool
  | _, [] => true
  | m, x :: l => !m.testBit x && distinct (m ||| 1 <<< x) l

theorem distinct_nodup : ∀ {l : List Nat} {m : Nat}, distinct m l = true → l.Nodup ∧ ∀ x ∈ l, m.testBit x = false
  | [], _, _ => ⟨.nil, nofun⟩
  | x :: l, m, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hn, hl⟩ := distinct_nodup h₂
    have key : ∀ y ∈ l, m.testBit y = false ∧ y ≠ x := fun y hy => by
      have := hl y hy
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      refine ⟨this.1, fun e => ?_⟩
      have h := this.2
      rw [e, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at h
      cases h
    refine ⟨List.nodup_cons.mpr ⟨fun h => (key x h).2 rfl, hn⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Bool.not_eq_true' _ ▸ h₁
    · exact (key y hy).1

/-- A field `h` before the result, which is then followed by `a`, alone or with `m`. -/
def oneBlock (h a m : Fin 5) : List (Label 5) := [([h], [a]), ([h], [a, m]), ([h], [m, a])]
/-- The result and then `a` and `b`, alone or with `m`. -/
def twoBlock (a b m : Fin 5) : List (Label 5) := [([], [a, b]), ([], [a, b, m]), ([], [a, m, b]), ([], [m, a, b])]

/-- **397 disjoint blocks**: the 357 orders that are needed alone; for each field `h` before the result four blocks, in
which the other fields go round; and for each `a` and `b` one block, with the third field `a + 3 (b - a)`, counted
modulo five. With this choice each three fields in any order are in exactly one block. -/
def blocks : List (List (Label 5)) := (neededOf (every 5)).map ([·]) ++
  ((every 5).flatMap fun h => [(1, 2), (2, 3), (3, 4), (4, 1)].map fun p => oneBlock h (h + p.1) (h + p.2)) ++
  (every 5).flatMap fun a => [(1, 3), (2, 1), (3, 4), (4, 2)].map fun p => twoBlock a (a + p.1) (a + p.2)

theorem blocks_facts : blocks.flatten.Nodup ∧ blocks.length = 397 :=
  ⟨(List.pairwise_map.mp (distinct_nodup (m := 0) (by decide +kernel : distinct 0 (blocks.flatten.map code) = true)).1).imp
    fun h e => h (congrArg code e), by decide +kernel⟩

/-- A family over the labels that meets the criterion has at least 397 orders. -/
theorem size {F : List (Label 5)} (hE : Enough (every 5) F) : 397 ≤ F.length := by
  refine blocks_facts.2 ▸ hits blocks_facts.1 fun b hb => ?_
  have three : ∀ {x y z : Label 5}, x ∈ F ∨ y ∈ F ∨ z ∈ F → ∃ o ∈ [x, y, z], o ∈ F := fun {x y z} h => by
    rcases h with h | h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
    · exact ⟨z, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
      exact ⟨o, List.mem_cons_self, hE.all o ho⟩
    · obtain ⟨h, _, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have := (by decide +kernel : ∀ h : Fin 5, ∀ p ∈ [((1 : Fin 5), (2 : Fin 5)), (2, 3), (3, 4), (4, 1)],
        h + p.1 ∉ [h] ∧ h + p.2 ∉ [h] ∧ h + p.1 ≠ h + p.2) h p hp
      exact three (hE.one [h] (parts_single (List.mem_finRange h)) (Nat.le_refl 1) _ (List.mem_finRange _) _
        (List.mem_finRange _) this)
  · obtain ⟨a, _, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    have := (by decide +kernel : ∀ a : Fin 5, ∀ p ∈ [((1 : Fin 5), (3 : Fin 5)), (2, 1), (3, 4), (4, 2)],
      a ≠ a + p.1 ∧ a ≠ a + p.2 ∧ a + p.1 ≠ a + p.2) a p hp
    rcases hE.two a (List.mem_finRange _) _ (List.mem_finRange _) _ (List.mem_finRange _) this with h | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨o, ho, h⟩ := three h
      exact ⟨o, List.mem_cons_of_mem _ ho, h⟩

/-- **What decides needs at least 397 orders**, in every nesting of five bits. -/
theorem lower (h : Five c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ orders c) (hd : Decides F) : 397 ≤ F.length := by
  let π := Names.base h
  have inj : ∀ {l l' : Leaf c}, π.label l = π.label l' → l = l' := fun {l l'} h => by
    rw [← π.name_label l, h, π.name_label]
  have e : (Leaf.all c).map π.label = every 5 := by
    rw [← all_names h, List.map_map]
    exact (List.map_congr_left fun i _ => π.label_name i).trans (List.map_id _)
  have := size (e ▸ ((decides_iff h hF).mp hd).rename inj)
  rwa [List.length_map] at this

/-- The numbers of orders: 552 of step REP29, and 397 after step REP38. -/
theorem counts (h : Five c) : (orders c).length = 552 ∧ (chosen c).length = 397 := by
  constructor
  · rw [orders_names h, List.length_map]
    decide +kernel
  · have e : chosen c = (orders c).filter fun o => decide (o.2.length = 0) ||
        (decide (5 - o.1.length ≤ 1) || decide ((5 - o.1.length - o.2.length) % 2 = 1)) :=
      List.filter_congr fun o ho => by rw [Nat.eq_sub_of_add_eq (rest_length h ho)]
    rw [e, orders_names h, List.filter_map, List.length_map]
    have e' : ∀ f : Fin 5 → Leaf c, ((fun o : Order c => decide (o.2.length = 0) ||
        (decide (5 - o.1.length ≤ 1) || decide ((5 - o.1.length - o.2.length) % 2 = 1))) ∘ rename f) =
        fun o => decide (o.2.length = 0) ||
          (decide (5 - o.1.length ≤ 1) || decide ((5 - o.1.length - o.2.length) % 2 = 1)) := fun f =>
      funext fun o => by simp only [Function.comp, rename, List.length_map]
    rw [e']
    decide +kernel

/-- **397 is the least number.** Of the 552 orders, the 397 in `chosen` decide every client, and no family with fewer
does. -/
theorem least (h : Five c) : (Decides (chosen c) ∧ (chosen c).length = 397) ∧
    ∀ F : List (Order c), (∀ o ∈ F, o ∈ orders c) → Decides F → 397 ≤ F.length :=
  ⟨⟨fun _ _ _ hs => parity_iff.mp hs, (counts h).2⟩, fun _ hF hd => lower h hF hd⟩

/-- One field before the result and one after it; the result and then two fields, if their labels go up; and the result
and then three fields, if their labels go down. -/
def upDown : List (Label 5) :=
  ((every 5).flatMap fun h => ((every 5).filter fun a => !decide (a = h)).map fun a => ([h], [a])) ++
  ((every 5).flatMap fun a => ((every 5).filter fun b => decide (a.val < b.val)).map fun b => ([], [a, b])) ++
  (every 5).flatMap fun a => ((every 5).filter fun b => decide (b.val < a.val)).flatMap fun b =>
    ((every 5).filter fun m => decide (m.val < b.val)).map fun m => ([], [a, b, m])

/-- Another family over the labels meets the criterion. -/
theorem upDown_enough : Enough (every 5) (neededOf (every 5) ++ upDown) where
  all _ := List.mem_append_left _
  one g hg hl a ha m hm h := ((by decide +kernel : ∀ g ∈ parts (every 5), g.length ≤ 1 → ∀ a ∈ every 5, ∀ m ∈ every 5,
    a ∉ g ∧ m ∉ g ∧ a ≠ m → (g, [a]) ∈ upDown ∨ (g, [a, m]) ∈ upDown ∨ (g, [m, a]) ∈ upDown) g hg hl a ha m hm h).imp
      (List.mem_append_right _) (Or.imp (List.mem_append_right _) (List.mem_append_right _))
  two a ha b hb m hm h := ((by decide +kernel : ∀ a ∈ every 5, ∀ b ∈ every 5, ∀ m ∈ every 5, a ≠ b ∧ a ≠ m ∧ b ≠ m →
    ([], [a, b]) ∈ upDown ∨ ([], [a, b, m]) ∈ upDown ∨ ([], [a, m, b]) ∈ upDown ∨ ([], [m, a, b]) ∈ upDown)
      a ha b hb m hm h).imp (List.mem_append_right _) (Or.imp (List.mem_append_right _)
        (Or.imp (List.mem_append_right _) (List.mem_append_right _)))

theorem upDown_facts : (∀ o ∈ upDown, o ∈ labels) ∧ (neededOf (every 5) ++ upDown).length = 397 ∧
    ((neededOf (every 5) ++ upDown).filter fun o => decide (o.1.length = 0) && decide (o.2.length = 3)).length = 10 := by
  decide +kernel

/-- **The least family isn't unique.** This one also decides every client with 397 orders. Ten of them have three fields
after the result and none before, and `chosen` has no such order. -/
theorem another_least (h : Five c) : ∃ F : List (Order c), ((∀ o ∈ F, o ∈ orders c) ∧ Decides F ∧ F.length = 397) ∧
    (F.filter fun o => decide (o.1.length = 0) && decide (o.2.length = 3)).length = 10 ∧
      ∀ o ∈ chosen c, ¬ (o.1.length = 0 ∧ o.2.length = 3) := by
  obtain ⟨hm, hl, ht⟩ := upDown_facts
  let F := (neededOf (every 5) ++ upDown).map (rename (Names.base h).name)
  have hF : ∀ o ∈ F, o ∈ orders c := fun o ho => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ho
    rw [orders_names h]
    exact List.mem_map_of_mem ((List.mem_append.mp hs).elim (fun hs => (List.mem_filter.mp hs).1) (hm s))
  refine ⟨F, ⟨hF, (decides_iff h hF).mpr (all_names h ▸ upDown_enough.rename (Names.base h).inj), (List.length_map _).trans hl⟩, ?_,
    fun o ho hn => ?_⟩
  · rw [List.filter_map, List.length_map, ← ht]
    refine congrArg _ (List.filter_congr fun o _ => ?_)
    simp only [Function.comp, rename, List.length_map]
  · obtain ⟨ho, hc⟩ := List.mem_filter.mp ho
    have := rest_length h ho
    rw [hn.2, Nat.eq_sub_of_add_eq this, hn.1] at hc
    cases hc

/-! ## Few fields left, and broken controls -/

/-- **With one field left both of its orders stay, and with none left the one order stays.** So the number 397 is right
to count them: any family that decides has all of them. -/
theorem few_left (h : Five c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ orders c) (hd : Decides F) :
    ∀ o ∈ orders c, 4 ≤ o.1.length → o ∈ F := fun o ho hl => by
  refine ((decides_iff h hF).mp hd).all o (List.mem_filter.mpr ⟨ho, ?_⟩)
  have h₁ := rest_length h ho
  obtain ⟨ht, hr, _⟩ := mem_orders ho
  have h₂ : o.2.length ≤ (rest o.1).length := length_le_of_nodup ht fun l hl => mem_rest.mpr (hr l hl)
  rw [Bool.or_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, h]
  omega

/-- `chosen` without any one of its orders no longer decides. -/
theorem one_less (h : Five c) : ∀ o ∈ chosen c, ¬ Decides ((chosen c).filter fun q => !decide (q = o)) := fun o ho hd => by
  have h₁ := lower h (fun q hq => (List.mem_filter.mp (List.mem_filter.mp hq).1).1) hd
  have h₂ : ((chosen c).filter fun q => !decide (q = o)).length < (chosen c).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨o, ho, by rw [decide_eq_true rfl]; exact Bool.false_ne_true⟩
  rw [(counts h).2] at h₂
  exact Nat.not_le.mpr h₂ h₁

/-- No witness here tells the result and then `0` apart alone: the orders with `1` as well see this one too. -/
example : one0.agrees ([], [0]) = false ∧ one0.agrees ([], [0, 1]) = false ∧ one0.agrees ([], [0, 2]) = true := by
  decide +kernel

end Five

/-! ## Control: four fields -/

section Four

open Cleap.Tests.REP38Four (Four shapes needed)

/-- One for each of four labels. -/
def four {β : Type} (a b c d : β) : Fin 4 → β
  | 0 => a | 1 => b | 2 => c | 3 => d

/-- The witnesses of step REP38, in the new model. -/
def rep4 : Nat → Nat → Option ((n : Nat) × Wit 4 n)
  | 0, 0 => some ⟨1, [], fun _ => 0, fun _ => .wait 0, (.ask 0 no, no), by decide⟩
  | 0, 3 => some ⟨4, [], fun _ => 0, four (also 0 (.wait 1))
      (.see 0 (also 1 (also 3 (.wait 2))) (also 2 (also 3 (.wait 1)))) (also 1 (also 2 (shows 3))) (.wait 0), swap 3,
      by decide⟩
  | 1, 0 => some ⟨2, [0], fun _ => 1, four (.wait 1) (.wait 0) (.wait 0) (.wait 0), (.ask 1 no, no), by decide⟩
  | 1, 2 => some ⟨4, [0], fun _ => 3, four (.wait 3) (.see 0 (.wait 2) (.wait 1))
      (.see 1 (.wait 2) (also 2 (.out false))) (.wait 0), swap 3, by decide⟩
  | 2, 0 => some ⟨3, [0, 1], four 1 2 0 0, four (.wait 1) (.wait 2) (.wait 0) (.wait 0), (.ask 2 no, no), by decide⟩
  | 2, 1 => some ⟨3, [0, 1], four 1 2 0 0, four (.wait 1) (.wait 2) (shows 0) (.wait 0), swap 3, by decide⟩
  | 3, 0 => some ⟨4, [0, 1, 2], four 1 2 3 0, four (.wait 1) (.wait 2) (.wait 3) (.wait 0), (.ask 3 no, no), by decide⟩
  | 3, 1 => some ⟨4, [0, 1, 2], four 1 2 3 0, four (.wait 1) (.wait 2) (.wait 3) (shows 0), swap 3, by decide⟩
  | 4, 0 => some ⟨4, [0, 1, 2, 3], id, .wait, (no, .out true), by decide⟩
  | _, _ => none

theorem rep4_only {i j : Nat} {w : (n : Nat) × Wit 4 n} (h : rep4 i j = some w) :
    w.2.Only ([from_ i j].map (from_ 0 i, ·)) := by
  unfold rep4 at h
  split at h <;> cases h <;> decide +kernel

def four0 : Wit 4 3 := ⟨[], fun _ => 0, four (.see 0 (.wait 1) (also 1 (.wait 2))) (.wait 0) (also 1 (.wait 2))
  (also 1 (.wait 2)), swap 1, by decide⟩
theorem four0_only : four0.Only ([[0], [0, 1], [1, 0]].map ([], ·)) := Wit.only_swap 1 0 rfl rfl (by decide +kernel)

/-- **Step REP38's criterion for four fields, found again** with the definitions and theorems used for five. -/
theorem four_recovered {c : Ty} (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ orders c) (hd : Decides F) :
    REP38Four.Enough F := by
  refine ⟨fun o ho => ?_, fun a m ham => ?_⟩
  · have hr := shapes (M := fun c => ∀ o ∈ needed c, (rep4 o.1.length o.2.length).isSome = true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hr o ho)
    exact only h hF hd (List.mem_filter.mp (List.mem_filter.mp ho).1).1 (rep4_only hw)
  · obtain ⟨π, r, hπ⟩ := Names.start h (s := [a, m]) (List.nodup_cons.mpr
      ⟨fun h => ham (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩)
    have ha : π.name 0 = a := (List.cons.inj hπ).1
    have hm : π.name 1 = m := (List.cons.inj (List.cons.inj hπ).2).1
    subst ha hm
    obtain ⟨t, ht, hF⟩ := must hF hd π four0_only (a := []) (parts_take _ 0) List.mem_cons_self
      ((mem_ordersOf (nodup_all c)).mpr ⟨parts_take _ 0, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
        fun l _ => ⟨l.mem_all, List.not_mem_nil⟩, .inl (Nat.le_refl 1)⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact .inl hF
    · exact .inr (.inl hF)
    · exact .inr (.inr hF)

end Four

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP45Five.decides_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decides_iff
/-- info: 'Cleap.Tests.REP45Five.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least
/-- info: 'Cleap.Tests.REP45Five.another_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms another_least
/-- info: 'Cleap.Tests.REP45Five.few_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms few_left
/-- info: 'Cleap.Tests.REP45Five.one_less' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_less
/-- info: 'Cleap.Tests.REP45Five.four_recovered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_recovered

end Cleap.Tests.REP45Five
