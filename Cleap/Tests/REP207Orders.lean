import Cleap.Bridge.REP191Pair
import Cleap.Tests.REP150Six

/-!
# Cleap.Tests.REP207Orders: two lists with the same five fields (step REP207)

doc/trace/REP207.md; results in doc/reports/REPORT-REP207.md. If `p` and `q` have the same fields, `label p q` says in which order `q` has the
fields of `p`. So it is a permutation, here one of `0, 1, 2, 3, 4`.

* **`exchange`**: for any lists without a field twice, `label q p` is the inverse of `label p q`. `inverse`, `inverse_right`: for the 120 orders.
* `counted`: 120 orders. Exchange leaves 73 classes, since 26 orders are their own inverse, and reading backwards as well leaves 45.
* **`Has r`**: there is a table for six fields that lacks just `0, 1, 2, 3, 4` and `r`. **`Has.turn`**: then also for what `r` turns into.
* **`possible`**: this holds for the 14 orders of `survivors`. They come from five tables, which the kernel checks.
-/

namespace Cleap.Tests.REP207

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Two
open Absent (Word pos)
open REP150 (words lacksAll lacksAll_iff)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Exchange is inversion -/

section
variable {α : Type} [DecidableEq α] {p q : List α}

/-- With the same fields, a label is the place in `p`. -/
theorem label_same (h : ∀ x ∈ q, x ∈ p) : label p q = q.map (pos · p) := by
  unfold label
  have e : (q.filter fun y => !decide (y ∈ p)) = [] := by
    cases e : q.filter fun y => !decide (y ∈ p) with
    | nil => rfl
    | cons x l =>
      have m := List.mem_filter.mp (e ▸ List.mem_cons_self : x ∈ q.filter fun y => !decide (y ∈ p))
      have n := m.2
      rw [decide_eq_true (h x m.1)] at n; cases n
  rw [e, List.append_nil]

theorem pos_at {x : α} : ∀ {l : List α}, x ∈ l → l[pos x l]? = some x
  | y :: l, h => by
    show (y :: l)[if x = y then 0 else pos x l + 1]? = _
    by_cases e : x = y
    · rw [ite_eq_left e, e]; rfl
    · rw [ite_eq_right e]
      exact pos_at ((List.mem_cons.mp h).resolve_left e)

theorem at_pos {x : α} : ∀ {l : List α} {i : Nat}, l.Nodup → l[i]? = some x → pos x l = i
  | y :: l, 0, _, h => by
    show (if x = y then 0 else pos x l + 1) = 0
    rw [ite_eq_left (Option.some.inj h).symm]
  | y :: l, i + 1, n, h => by
    have h : l[i]? = some x := h
    have n := List.nodup_cons.mp n
    show (if x = y then 0 else pos x l + 1) = i + 1
    have ne : x ≠ y := fun e => n.1 (by rw [← e]; exact List.mem_of_getElem? h)
    rw [ite_eq_right ne, at_pos n.2 h]

/-- **When `p` and `q` change places, the order becomes its inverse**: `label p q` has `j` at the place `i` if and only if `label q p` has `i` at
the place `j`. Both lists have the same fields, and none twice. -/
theorem exchange (hp : p.Nodup) (hq : q.Nodup) (same : ∀ x, x ∈ p ↔ x ∈ q) (i j : Nat) :
    (label p q)[i]? = some j ↔ (label q p)[j]? = some i := by
  have half {p q : List α} (hq : q.Nodup) (same : ∀ x, x ∈ p ↔ x ∈ q) {i j : Nat} (h : (label p q)[i]? = some j) :
      (label q p)[j]? = some i := by
    rw [label_same fun x hx => (same x).mpr hx, List.getElem?_map] at h
    rw [label_same fun x hx => (same x).mp hx, List.getElem?_map]
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
    have m : x ∈ p := (same x).mpr (List.mem_of_getElem? hx)
    rw [← e, pos_at m]
    exact congrArg some (at_pos hq hx)
  exact ⟨half hq same, half hp fun x => (same x).symm⟩

/-- **The label says if the lists are the same one**, and not only if their fields are. -/
theorem same_word (hp : p.Nodup) (same : ∀ x ∈ q, x ∈ p) (l : q.length = p.length) : label p q = List.range p.length ↔ p = q := by
  rw [label_same same]
  constructor
  · intro h
    refine List.ext_getElem? fun i => ?_
    have e := congrArg (·[i]?) h
    simp only [List.getElem?_map] at e
    rcases Nat.lt_or_ge i p.length with hi | hi
    · rw [List.getElem?_range hi] at e
      obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp e
      rw [hx, ← e]
      exact pos_at (same x (List.mem_of_getElem? hx))
    · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (l ▸ hi)]
  · rintro rfl
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    rcases Nat.lt_or_ge i p.length with hi | hi
    · rw [List.getElem?_range hi, List.getElem?_eq_getElem hi]
      exact congrArg some (at_pos hp (List.getElem?_eq_getElem hi))
    · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (by rw [List.length_range]; exact hi)]; rfl
end

/-! ## The 120 orders -/

/-- The orders of `0, 1, 2, 3, 4`. -/
def orders : List Word := cases 5 5 5

/-- The inverse of an order, as `turns` has it for exchange. -/
def inverse (r : Word) : Word := label r (List.range 5)

/-- An order read backwards, where `p` is read backwards too. -/
def backwards (r : Word) : Word := label (List.range 5).reverse r.reverse

/-- **`inverse` is the inverse**, on both sides, and again one of the orders. Twice, it gives the order back. -/
theorem inverse_right : (orders.all fun r => orders.contains (inverse r) && Absent.same (inverse (inverse r)) r &&
    (List.range 5).all fun i => Nat.beq ((inverse r).getD (r.getD i 9) 9) i && Nat.beq (r.getD ((inverse r).getD i 9) 9) i) = true := by
  decide +kernel

/-- **Reading backwards** exchanges the names `x` and `4 - x`, and the order of this and exchange doesn't matter. -/
theorem backwards_right : (orders.all fun r => Absent.same (backwards r) (r.map (4 - ·)).reverse &&
    Absent.same (backwards (inverse r)) (inverse (backwards r)) &&
    Absent.same (turns 5 r).flatten [r, backwards r, inverse r, backwards (inverse r)].flatten) = true := by decide +kernel

/-- An order as a number, to choose one of each class. -/
def value (r : Word) : Nat := r.foldl (fun n x => 10 * n + x) 0

/-- How many classes there are, if an order is in one class with those of `f`. -/
def classes (f : Word → List Word) : Nat := (orders.filter fun r => (f r).all fun u => Nat.ble (value r) (value u)).length

/-- **120 orders.** Exchange leaves 73 classes, and 26 orders are their own inverse: `120 = 2 * 73 - 26`. Reading backwards leaves 64 classes,
and both together 45. -/
theorem counted : orders.length = 120 ∧ classes (fun r => [inverse r]) = 73 ∧
    (orders.filter fun r => Absent.same (inverse r) r).length = 26 ∧ classes (fun r => [backwards r]) = 64 ∧ classes (turns 5) = 45 := by
  decide +kernel

/-! ## The orders that are possible -/

/-- There is a table for six fields that lacks just `0, 1, 2, 3, 4` and `r`. -/
def Has (r : Word) : Prop := ∃ ws, Lacks ws [List.range 5, r] (List.range 6)

/-- **The tables turn as the lists do**: read backwards, with the two lists exchanged, or both. -/
theorem Has.turn {r u : Word} (hr : r ∈ orders) (hu : u ∈ turns 5 r) : Has r → Has u := fun ⟨_, S⟩ => by
  have ok : (orders.all fun r => decide (r.Nodup ∧ r.length = 5) && r.all (Nat.blt · 6)) = true := by decide +kernel
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)
  obtain ⟨hn, l⟩ := of_decide_eq_true a
  have or : ∀ x ∈ r, x ∈ List.range 6 := fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp b x hx))
  have oa : ∀ x ∈ List.range 5, x ∈ List.range 6 := by decide
  have na := Absent.range_nodup 5
  have back {l : Word} (o : ∀ x ∈ l, x ∈ List.range 6) : ∀ x ∈ l.reverse, x ∈ List.range 6 := fun x h => o x (List.mem_reverse.mp h)
  have go {p q : Word} {vs : List Word} (T : Lacks vs [p, q] (List.range 6)) (hp : p.Nodup) (hq : q.Nodup)
      (op : ∀ x ∈ p, x ∈ List.range 6) (oq : ∀ x ∈ q, x ∈ List.range 6) (l : p.length = 5) : Has (label p q) := by
    obtain ⟨⟨_, T⟩, _⟩ := to_label T (Absent.range_nodup 6) hp hq op oq
    rw [l] at T
    exact ⟨_, T⟩
  have e : turns 5 r = [r, backwards r, inverse r, label r.reverse (List.range 5).reverse] := by
    unfold turns; rw [l]; rfl
  rw [e] at hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨_, S⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact go S.mirror (Bij.nodup_back.mpr na) (Bij.nodup_back.mpr hn) (back oa) (back or) rfl
  rcases List.mem_cons.mp hu with rfl | hu
  · exact go S.swap hn na or oa l
  · obtain rfl := List.mem_singleton.mp hu
    exact go S.swap.mirror (Bij.nodup_back.mpr hn) (Bij.nodup_back.mpr na) (back or) (back oa) (List.length_reverse.trans l)

/-- A table for one order of each class that is possible, as the bits of its words. -/
def models : List (Word × Nat) := [
  ([0, 1, 4, 3, 2], 0x8c418c40040000100880c620020000080442844001000001002a202a21280002801510151094a101010a010a800a0000200254024005000010010042800280000880a400a0c620000c40520050631094040428042a0028000004620c6200200000c004010a000a0000220290028318800031014801418c42501010a010a000a00004318811880020000218c4011000100001884a022204620000c425011102310148400288028802a0000042110a1500900000210800a28048000010800050085000004202a102a202a20a000a200a200a80000108442854024000008420028a0120000042000140214000044240082022206315),
  ([0, 2, 1, 4, 3], 0xa2020000050222002090000002800410108104a10601021044411041400000880054205420000002a4425010a023102284000080020809420000011095101510090000508920005004000014a02800440551014802818c42281000050002940800280004405442514404000142208001401200005280a0011015020aa20aa00ac0048000144054004820000004120a0010008000020902211208000002804a804a800808c418c48028801500002940500020408000400a2800102000002202a212a2012000110151014a001022814a128024405400020854800080440000a101000040a0000088042942894480002802288290401),
  ([0, 4, 2, 3, 1], 0x100122012a112a1024000100112805080200040040940284000800840480060844000042024402a00810a104a1020002114000140054201420000010090a100a1000000210122018211000010809100a80200000528510091015029029028804880ac00000202201220a080000100a400a5024000000052808805000014a14402440540a40a40a2012202aa00000002500250120000040290029409000000014a02201400011015109451014014880a880a2880a80000000940894014000000011884a00a00000000842082a020006110431044450052202a2128a202a00001002402240850000080042212044000000214a014a05),
  ([1, 0, 3, 4, 2], 0x1109400100110000112a000080088000002310631200500004118831880080000208c418c480288015200a800a010a00000108000500850000008c418c48014000104620c620020000082310631200a200548028002804280001884a00080088000086310231011100004318811880020000218c408c404280445010a010a800a0000200254024005000010010042800280000042110a1500900000210a844a804a80280428042a0028000080095009001400004004010a000a0000220290028318800021844811418c42409014801488000000a084054404000000504200052000000028880a00220c620100c0048810a84480401),
  ([1, 3, 4, 0, 2], 0x44220000220822005000000011041100402114211081108040a048a0400000880050245020001002a4425010a023102284000140008242000800011095101510090000884850002040800014a02800440551094042808c408a1000020005104508080004425440544024000221214000810200005280a0011015010ac10ac00ac004800008844824082000000a00041204100000050015101208000002800a880a880808c418c4802880150000510520005004000011411000280200002202a212a2012000110151014a00102310631200a200540001422480014010000104044000a0080000880a884a880480001008914890401)]

theorem models_good : (models.all fun m => lacksAll m.2 6 [List.range 5, m.1]) = true := by decide +kernel

/-- The orders that are possible. -/
def survivors : List Word := [
  [0, 1, 4, 3, 2], [0, 2, 1, 4, 3], [0, 4, 2, 3, 1], [1, 0, 3, 2, 4], [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [1, 2, 0, 4, 3], [1, 3, 4, 0, 2],
  [2, 0, 1, 4, 3], [2, 1, 0, 3, 4], [2, 3, 0, 4, 1], [2, 4, 0, 1, 3], [3, 0, 4, 1, 2], [3, 1, 2, 0, 4]]

theorem survivors_from : (survivors.all fun u => models.any fun m => orders.contains m.1 && (turns 5 m.1).contains u) = true := by
  decide +kernel

/-- **Each of these 14 orders has a table.** -/
theorem possible : ∀ u ∈ survivors, Has u := fun u hu => by
  obtain ⟨m, hm, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp survivors_from u hu)
  obtain ⟨o, t⟩ := Bool.and_eq_true_iff.mp h
  exact Has.turn (List.contains_iff_mem.mp o) (List.contains_iff_mem.mp t) ⟨_, lacksAll_iff (List.all_eq_true.mp models_good m hm)⟩

/-- **Their classes**: the inverses and the orders read backwards are among them, there are five classes, and six orders are their own inverse. -/
theorem survivors_closed : (survivors.all fun r => (turns 5 r).all survivors.contains) = true ∧
    (survivors.filter fun r => (turns 5 r).all fun u => Nat.ble (value r) (value u)).length = 5 ∧
    (survivors.filter fun r => Absent.same (inverse r) r).length = 6 := by decide +kernel

end Cleap.Tests.REP207
