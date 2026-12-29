import Cleap.Bridge.M150Sparse

/-!
# Cleap.Bridge.M176Compact: a derivation written without its zeros, and its exact expansion (step M176, an experiment)

doc/TASK-LEAN-AFTER-1314.md M176; doc/reports/REPORT-M176.md. No public command uses this. A line of a derivation has one number for each unknown, and nearly all are 0. Here a row is written as pairs of a position and a number, over a width that is said once.

* `rowOf`, `derivationOf`: the row and the derivation of step M23 that this stands for, or what is wrong with it.
* `rowOf_ok`: **the expansion is exact.** The row has the width, each number is at its position, and everywhere else is 0. `rowOf_ok_iff`: it succeeds just where every position is below the width and none is named twice.
* `derivationOf_packed`: every derivation of the width is written so. `derivationOf_ok`: the expansion keeps each line's rule, constant and place, and the end.
* `derivationOf_error`: the line that is named has the first flaw.
-/

namespace Cleap.Bridge.M176Compact

open Cleap.Bridge.M23Round
open Cleap.Bridge.M150Sparse (Terms Thin ThinLine ThinDerivation coeff expand pack pack_above expand_pack packRow packLine packed)

/-! ## A row -/

/-- What is wrong with a row. Positions are counted from 0. -/
inductive Flaw where
  /-- There is no such unknown. -/
  | outside (at_ : Nat)
  /-- The position is named twice. -/
  | twice (at_ : Nat)
  deriving DecidableEq, Repr

/-- The first flaw, from the left. `seen` has the positions before. -/
def flaw? (n : Nat) : List Nat → Terms → Option Flaw
  | _, [] => none
  | seen, (i, _) :: ts => if n ≤ i then some (.outside i) else if i ∈ seen then some (.twice i) else flaw? n (i :: seen) ts

/-- The positions of a row. -/
abbrev places (ts : Terms) : List Nat := ts.map (·.1)

/-- **All positions are below the width, and none is named twice.** -/
structure Fits (n : Nat) (ts : Terms) : Prop where
  below : ∀ i ∈ places ts, i < n
  once : (places ts).Nodup

theorem flaw?_none {n : Nat} : ∀ {ts : Terms} {seen : List Nat}, flaw? n seen ts = none ↔ Fits n ts ∧ ∀ i ∈ places ts, i ∉ seen
  | [], _ => ⟨fun _ => ⟨⟨nofun, List.nodup_nil⟩, nofun⟩, fun _ => rfl⟩
  | (i, c) :: ts, seen => by
    unfold flaw?
    by_cases hi : n ≤ i
    · rw [ite_eq_left hi]
      exact ⟨nofun, fun h => absurd (h.1.below i (List.mem_cons_self ..)) (Nat.not_lt.mpr hi)⟩
    rw [ite_eq_right hi]
    by_cases hs : i ∈ seen
    · rw [ite_eq_left hs]
      exact ⟨nofun, fun h => absurd hs (h.2 i (List.mem_cons_self ..))⟩
    rw [ite_eq_right hs, flaw?_none]
    constructor
    · intro ⟨h, hn⟩
      refine ⟨⟨fun j hj => ?_, List.nodup_cons.mpr ⟨fun hm => hn i hm (List.mem_cons_self ..), h.once⟩⟩, fun j hj => ?_⟩
      · cases List.mem_cons.mp hj with
        | inl e => exact e ▸ Nat.lt_of_not_le hi
        | inr hm => exact h.below j hm
      · cases List.mem_cons.mp hj with
        | inl e => exact e ▸ hs
        | inr hm => exact fun hx => hn j hm (List.mem_cons_of_mem _ hx)
    · intro ⟨h, hn⟩
      have ho := List.nodup_cons.mp h.once
      refine ⟨⟨fun j hj => h.below j (List.mem_cons_of_mem _ hj), ho.2⟩, fun j hj hx => ?_⟩
      cases List.mem_cons.mp hx with
      | inl e => exact ho.1 (e ▸ hj)
      | inr hm => exact hn j (List.mem_cons_of_mem _ hj) hm

/-- **The row that the pairs stand for**, or the first flaw. -/
def rowOf (n : Nat) (ts : Terms) : Except Flaw (List Int) := match flaw? n [] ts with
  | some f => .error f
  | none => .ok (expand n ts)

theorem rowOf_ok_iff {n : Nat} {ts : Terms} {cs : List Int} : rowOf n ts = .ok cs ↔ Fits n ts ∧ expand n ts = cs := by
  unfold rowOf
  have hf := @flaw?_none n ts []
  cases h : flaw? n [] ts with
  | none => exact ⟨fun e => ⟨(hf.mp h).1, Except.ok.inj e⟩, fun e => congrArg _ e.2⟩
  | some f => exact ⟨nofun, fun e => nomatch h.symm.trans (hf.mpr ⟨e.1, nofun⟩)⟩

/-- A row is refused just where it doesn't fit. -/
theorem rowOf_error_iff {n : Nat} {ts : Terms} : (∃ f, rowOf n ts = .error f) ↔ ¬ Fits n ts := by
  constructor
  · intro ⟨f, h⟩ hf
    exact nomatch h.symm.trans (rowOf_ok_iff.mpr ⟨hf, rfl⟩)
  · intro hn
    cases h : rowOf n ts with
    | error f => exact ⟨f, rfl⟩
    | ok cs => exact absurd (rowOf_ok_iff.mp h).1 hn

theorem coeff_none {j : Nat} : ∀ {ts : Terms}, j ∉ places ts → coeff j ts = 0
  | [], _ => rfl
  | (i, c) :: ts, h => by
    unfold coeff
    rw [ite_eq_right (show ¬ i = j from fun e => h (e ▸ List.mem_cons_self ..)), coeff_none fun hm => h (List.mem_cons_of_mem _ hm)]
    rfl

theorem coeff_only {j : Nat} {b : Int} : ∀ {ts : Terms}, (places ts).Nodup → (j, b) ∈ ts → coeff j ts = b
  | (i, c) :: ts, hn, h => by
    have hn := List.nodup_cons.mp hn
    unfold coeff
    cases List.mem_cons.mp h with
    | inl e =>
      cases e
      rw [ite_eq_left rfl, coeff_none hn.1]; exact Int.add_zero _
    | inr hm =>
      rw [ite_eq_right (show ¬ i = j from fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hm)), coeff_only hn.2 hm]
      exact Int.zero_add _

theorem expand_length (n : Nat) (ts : Terms) : (expand n ts).length = n := by
  unfold expand
  rw [List.length_map, List.length_range]

theorem expand_at {n j : Nat} (ts : Terms) (h : j < n) : (expand n ts)[j]? = some (coeff j ts) := by
  unfold expand
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

/-- **The expansion is exact.** -/
theorem rowOf_ok {n : Nat} {ts : Terms} {cs : List Int} (h : rowOf n ts = .ok cs) :
    cs.length = n ∧ (∀ j b, (j, b) ∈ ts → cs[j]? = some b) ∧ ∀ j, j < n → j ∉ places ts → cs[j]? = some 0 := by
  obtain ⟨hf, rfl⟩ := rowOf_ok_iff.mp h
  refine ⟨expand_length n ts, fun j b hm => ?_, fun j hj hn => ?_⟩
  · rw [expand_at ts (hf.below j (List.mem_map_of_mem (f := (·.1)) hm)), coeff_only hf.once hm]
  · rw [expand_at ts hj, coeff_none hn]

theorem pack_fits : ∀ (cs : List Int) (i : Nat), (∀ p ∈ pack i cs, i ≤ p.1 ∧ p.1 < i + cs.length) ∧ (places (pack i cs)).Nodup
  | [], _ => ⟨nofun, List.nodup_nil⟩
  | c :: cs, i => by
    have ⟨hb, hn⟩ := pack_fits cs (i + 1)
    have hb' : ∀ p ∈ pack (i + 1) cs, i ≤ p.1 ∧ p.1 < i + (c :: cs).length := fun p hp => by
      have ⟨h1, h2⟩ := hb p hp
      rw [List.length_cons]
      exact ⟨Nat.le_of_succ_le h1, by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h2⟩
    unfold pack
    by_cases hc : c = 0
    · rw [M150Sparse.put_zero hc]; exact ⟨hb', hn⟩
    rw [M150Sparse.put_other hc]
    refine ⟨fun p hp => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hn⟩⟩
    · cases List.mem_cons.mp hp with
      | inl e => cases e; rw [List.length_cons]; exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      | inr hm => exact hb' p hm
    · obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
      exact Nat.lt_irrefl _ (e ▸ pack_above p hp)

/-- **Every row can be written so.** -/
theorem rowOf_pack (cs : List Int) : rowOf cs.length (pack 0 cs) = .ok cs := by
  have ⟨hb, hn⟩ := pack_fits cs 0
  refine rowOf_ok_iff.mpr ⟨⟨fun i hi => ?_, hn⟩, expand_pack cs⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
  exact Nat.zero_add cs.length ▸ (hb p hp).2

/-! ## A derivation -/

/-- One by one: the two lists have the same length, and `R` holds of the entries at each place. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Each R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} (h : R a b) (hs : Each R as bs) : Each R (a :: as) (b :: bs)

/-- What is wrong with a derivation: the first line that has a flaw, counted from 0. -/
structure Bad where
  line : Nat
  flaw : Flaw
  deriving DecidableEq, Repr

def lineOf (n : Nat) (l : ThinLine) : Except Flaw Line := match rowOf n l.says.1 with
  | .ok cs => .ok ⟨l.how, (cs, l.says.2)⟩
  | .error f => .error f

/-- The lines from line `i` on. -/
def linesOf (n : Nat) : Nat → List ThinLine → Except Bad (List Line)
  | _, [] => .ok []
  | i, l :: ls => match lineOf n l with
    | .error f => .error ⟨i, f⟩
    | .ok l' => match linesOf n (i + 1) ls with
      | .error b => .error b
      | .ok ls' => .ok (l' :: ls')

/-- **The derivation that is meant**, or the first flaw. -/
def derivationOf (n : Nat) (T : ThinDerivation) : Except Bad Derivation := match linesOf n 0 T.lines with
  | .ok ls => .ok ⟨ls, T.last⟩
  | .error b => .error b

/-- Line `l` has the rule and the constant of `t`, and its row is the one that the pairs stand for. -/
structure Means (n : Nat) (t : ThinLine) (l : Line) : Prop where
  how : l.how = t.how
  constant : l.says.2 = t.says.2
  row : rowOf n t.says.1 = .ok l.says.1

theorem lineOf_ok {n : Nat} {t : ThinLine} {l : Line} : lineOf n t = .ok l ↔ Means n t l := by
  unfold lineOf
  constructor
  · intro h
    cases hr : rowOf n t.says.1 with
    | error f => rw [hr] at h; cases h
    | ok cs => rw [hr] at h; cases h; exact ⟨rfl, rfl, hr⟩
  · intro ⟨h1, h2, h3⟩
    rw [h3]
    obtain ⟨how, cs, k⟩ := l
    cases h1; cases h2; rfl

theorem linesOf_ok {n : Nat} : ∀ {ts : List ThinLine} {ls : List Line} {i : Nat}, linesOf n i ts = .ok ls ↔ Each (Means n) ts ls
  | [], ls, _ => ⟨fun h => Except.ok.inj h ▸ .nil, fun h => by cases h; rfl⟩
  | t :: ts, ls, i => by
    unfold linesOf
    constructor
    · intro h
      cases hl : lineOf n t with
      | error f => rw [hl] at h; cases h
      | ok l =>
        rw [hl] at h
        dsimp only at h
        cases hs : linesOf n (i + 1) ts with
        | error b => rw [hs] at h; cases h
        | ok ls' => rw [hs] at h; cases h; exact .cons (lineOf_ok.mp hl) (linesOf_ok.mp hs)
    · intro h
      cases h with
      | cons h hs => rw [lineOf_ok.mpr h, linesOf_ok.mpr hs]

/-- **Line by line, what is written is what is meant**, with the same end. -/
theorem derivationOf_ok {n : Nat} {T : ThinDerivation} {D : Derivation} :
    derivationOf n T = .ok D ↔ Each (Means n) T.lines D.lines ∧ D.last = T.last := by
  unfold derivationOf
  constructor
  · intro h
    cases hl : linesOf n 0 T.lines with
    | error b => rw [hl] at h; cases h
    | ok ls => rw [hl] at h; cases h; exact ⟨linesOf_ok.mp hl, rfl⟩
  · intro ⟨h, e⟩
    rw [linesOf_ok.mpr h]
    obtain ⟨ls, last⟩ := D
    cases e; rfl

theorem packed_means {n : Nat} : ∀ {ls : List Line}, (∀ l ∈ ls, l.says.1.length = n) → Each (Means n) (ls.map packLine) ls
  | [], _ => .nil
  | l :: _, h => .cons ⟨rfl, rfl, h l (List.mem_cons_self ..) ▸ rowOf_pack l.says.1⟩ (packed_means fun l' hl => h l' (List.mem_cons_of_mem _ hl))

/-- **Every derivation whose rows have the width can be written so**, by leaving its zeros out. -/
theorem derivationOf_packed {n : Nat} {D : Derivation} (h : ∀ l ∈ D.lines, l.says.1.length = n) : derivationOf n (packed D) = .ok D :=
  derivationOf_ok.mpr ⟨packed_means h, rfl⟩

theorem linesOf_error {n : Nat} {b : Bad} : ∀ {ts : List ThinLine} {i : Nat}, linesOf n i ts = .error b →
    ∃ before t after ls, ts = before ++ t :: after ∧ b.line = i + before.length ∧ Each (Means n) before ls ∧ rowOf n t.says.1 = .error b.flaw
  | [], _, h => nomatch h
  | t :: ts, i, h => by
    unfold linesOf at h
    cases hl : lineOf n t with
    | error f =>
      rw [hl] at h; cases h
      refine ⟨[], t, ts, [], rfl, rfl, .nil, ?_⟩
      unfold lineOf at hl
      cases hr : rowOf n t.says.1 with
      | ok cs => rw [hr] at hl; cases hl
      | error f' => rw [hr] at hl; cases hl; rfl
    | ok l =>
      rw [hl] at h
      dsimp only at h
      cases hs : linesOf n (i + 1) ts with
      | ok ls' => rw [hs] at h; cases h
      | error b' =>
        rw [hs] at h; cases h
        obtain ⟨before, t', after, ls, rfl, hb, hm, he⟩ := linesOf_error hs
        exact ⟨t :: before, t', after, l :: ls, rfl, by rw [hb, List.length_cons]; omega, .cons (lineOf_ok.mp hl) hm, he⟩

/-- **The flaw that is named is the first**: every line before stands for a line, and this one has it. -/
theorem derivationOf_error {n : Nat} {T : ThinDerivation} {b : Bad} (h : derivationOf n T = .error b) :
    ∃ before t after ls, T.lines = before ++ t :: after ∧ b.line = before.length ∧ Each (Means n) before ls ∧ rowOf n t.says.1 = .error b.flaw := by
  unfold derivationOf at h
  cases hl : linesOf n 0 T.lines with
  | ok ls => rw [hl] at h; cases h
  | error b' =>
    rw [hl] at h; cases h
    obtain ⟨before, t, after, ls, e, hb, r⟩ := linesOf_error hl
    exact ⟨before, t, after, ls, e, hb.trans (Nat.zero_add _), r⟩

end Cleap.Bridge.M176Compact
