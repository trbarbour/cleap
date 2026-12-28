import Cleap.Tests.REP117Seven
import Cleap.Tests.REP119Places
import Cleap.Tests.REP127Single
import Cleap.Tests.REP128Six
import Cleap.Tests.REP131BPairs

/-!
# Cleap.Tests.REP129Join: seven fields need 6,399 orders (step REP129)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP129.md. If 1,959 tails were enough for seven fields, a table
would have two extra lists (step REP117). Each part without a field of one list alone lacks only the other list. Steps
REP121, REP127 and REP128 say which single lists a part can lack.

* **`Complete`**: that some lists of four, five and six fields are all that a part can lack. **`complete`**: the 3, 14 and 21
  lists are.
* **`covered`**: under this premise, any two extra lists are one of the `normal` pairs. **`covered_run`**: and with step
  REP119's premise their common fields are in one of its runs.
* `counts`: 310 pairs up to exchange and mirror image, and 220 with the runs. `fixed`: the pairs that an exchange or the mirror
  image keeps, which give the same counts.
* **`none_left`**, **`no_final`**: no pair is left. **`not_enough`**: no 1,959 tails are enough for seven fields.
  **`next_bound`**: seven fields need 6,399 orders. These have no premise.
* Controls. `omitted`: without one of the lists the premise is false, and pairs are lost. `wrong_end`: with a run that ends too
  early the counts differ.
-/

namespace Cleap.Tests.REP129

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Parts
open Absent (Word pos same same_iff)
open Rest (only common Final size sevenSizes)
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open REP126 (mem_any)
open REP131B (near mem_near fitsAll)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## The premise -/

/-- The lists that a part can lack, by their number of fields. -/
def lists : Nat → List Word
  | 4 => REP121.possible
  | 5 => REP127.five
  | 6 => REP128.six
  | _ => []

/-- **The premise**: a table for six fields that lacks a list of four fields or more, and has no other surplus, lacks one of
the lists `L`. -/
def Complete (L : Nat → List Word) : Prop :=
  ∀ ws v, Named 6 ws [v] → v.Nodup → (∀ x ∈ v, x ∈ List.range 6) → 4 ≤ v.length → v ∈ L v.length

theorem sure_six : Single.sure = sure 6 := by decide +kernel

/-- The two forms of a table for six fields are the same. -/
theorem ranked_iff {ws : List Word} {v : Word} : Single.Ranked ws v ↔ Named 6 ws [v] :=
  ⟨fun P => ⟨P.table, sure_six ▸ P.words⟩, fun N => ⟨N.table, sure_six ▸ N.words⟩⟩

/-- **The 3, 14 and 21 lists are all.** -/
theorem complete : Complete lists := fun ws v N hn ho h₄ => by
  have h₆ : v.length ≤ 6 := length_le_of_nodup hn ho
  have P := ranked_iff.mpr N
  have : v.length = 4 ∨ v.length = 5 ∨ v.length = 6 := by omega
  rcases this with e | e | e <;> rw [e]
  · exact REP121.ranked_four P hn ho e
  · exact REP127.ranked_five P hn ho e
  · exact REP128.ranked_six P hn ho e

/-! ## The pairs -/

/-- How many fields of `p` are in `q`. -/
def shared (p q : Word) : Nat := (p.filter fun x => q.any (Nat.beq x)).length

/-- **The normal pairs** of one size: each part without a field of one list alone lacks a list of `L`. -/
def normal (L : Nat → List Word) (s : Nat × Nat × Nat) : List (Word × Word) := (near (L s.1)).flatMap fun p =>
  ((near (L s.2.1)).filter fun q =>
    Nat.beq (shared p q) s.2.2 && (fitsAll (L s.2.1) p q && fitsAll (L s.1) q p)).map (p, ·)

/-- **No pair is forgotten.** Each of the two lists has a field that the other hasn't. -/
theorem covered {L : Nat → List Word} (C : Complete L) {ws : List Word} {p q : Word} (N : Named 7 ws [p, q])
    (hp : p.Nodup ∧ ∀ x ∈ p, x < 7) (hq : q.Nodup ∧ ∀ x ∈ q, x < 7) (lp : 4 ≤ p.length) (lq : 4 ≤ q.length) {a z : Nat}
    (ha : a ∈ p) (ha' : a ∉ q) (hz : z ∈ q) (hz' : z ∉ p) : (p, q) ∈ normal L (p.length, q.length, shared p q) := by
  have S : Named 7 ws [q, p] := ⟨N.table.swap, N.words⟩
  have part {ws : List Word} {p q : Word} (N : Named 7 ws [p, q]) (op : ∀ x ∈ p, x < 7) (hq : q.Nodup ∧ ∀ x ∈ q, x < 7)
      (lq : 4 ≤ q.length) {x : Nat} (hx : x ∈ p) (no : x ∉ q) : named 6 x q ∈ L q.length := by
    obtain ⟨⟨_, P⟩, h₁, h₂⟩ := N.alone op hq hx no
    have e : (named 6 x q).length = q.length := List.length_map _
    exact e ▸ C _ _ P h₁ h₂ (e ▸ lq)
  have fit {l : List Word} {p q : Word} (f : ∀ x ∈ p, x ∉ q → named 6 x q ∈ l) : fitsAll l p q = true :=
    List.all_eq_true.mpr fun x hx => by
      by_cases c : x ∈ q
      · rw [mem_any.mpr c]; rfl
      · rw [List.any_eq_true.mpr ⟨_, f x hx c, same_iff.mpr rfl⟩, Bool.or_true]
  refine List.mem_flatMap.mpr ⟨p, mem_near hp.2 (hq.2 z hz) hz' (part S hq.2 hp lp hz hz'), List.mem_map.mpr ⟨q,
    List.mem_filter.mpr ⟨mem_near hq.2 (hp.2 a ha) ha' (part N hp.2 hq lq ha ha'), ?_⟩, rfl⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _, Bool.and_eq_true_iff.mpr
    ⟨fit fun _ => part N hp.2 hq lq, fit fun _ => part S hq.2 hp lp⟩⟩

/-- Whether the common places are in one of the runs. -/
def inRun (runs : List (List Nat)) (p q : Word) : Bool :=
  runs.any fun r => p.all fun x => !q.any (Nat.beq x) || r.any (Nat.beq x)

/-- **And the runs of step REP119 forget none**, if its premise holds: all parts that have neither list are tight. -/
theorem covered_run {ws : List Word} {p q : Word} (N : Named 7 ws [p, q]) (hp : ∀ x ∈ p, x < 7)
    (T : Absent.Cut ws (List.range 7) p q) : inRun REP119.runs p q = true := by
  have R : Runs ws (Absent.Upto 6) := List.Pairwise.imp_of_mem (R := (· < ·)) (fun hx hy h => N.words _ (mem_sure.mpr (.inr (.inl
    ⟨_, _, h, List.mem_range.mp hy, rfl⟩)))) (by decide)
  obtain ⟨r, hr, h⟩ := REP119.faces_run R (T.faces (ms := p.filter fun x => q.any (Nat.beq x)) N.table.over
    (fun x hx => List.mem_range.mpr (hp x hx)) fun m hm => ⟨(List.mem_filter.mp hm).1, mem_any.mp (List.mem_filter.mp hm).2⟩)
  refine List.any_eq_true.mpr ⟨r, hr, List.all_eq_true.mpr fun x hx => ?_⟩
  cases c : q.any (Nat.beq x) with
  | false => rfl
  | true => exact mem_any.mpr (h x (List.mem_filter.mpr ⟨hx, c⟩))

/-! ## The counts -/

/-- A pair as a number. -/
def key (d : Word × Word) : Nat := (d.1 ++ d.2).foldl (fun n x => Nat.add (Nat.mul n 8) x) 0

/-- The mirror image of a pair. -/
def flip (d : Word × Word) : Word × Word := (back 7 d.1, back 7 d.2)

/-- The other forms of a pair: its mirror image, and with lists of the same length also both after an exchange. -/
def forms (d : Word × Word) : List (Word × Word) :=
  flip d :: bif Nat.beq d.1.length d.2.length then [(d.2, d.1), ((flip d).2, (flip d).1)] else []

/-- One pair of all that are the same up to exchange and mirror image. -/
def first (l : List (Word × Word)) : List (Word × Word) := l.filter fun d => (forms d).all fun e => Nat.ble (key d) (key e)

/-- The normal pairs with common places in a run. -/
def kept (runs : List (List Nat)) (s : Nat × Nat × Nat) : List (Word × Word) :=
  (normal lists s).filter fun d => inRun runs d.1 d.2

/-- **310 pairs, and 220 with the runs.** -/
theorem counts : sevenSizes.map (fun s => (first (normal lists s)).length) = [1, 1, 16, 15, 60, 49, 168] ∧
    sevenSizes.map (fun s => (first (kept REP119.runs s)).length) = [1, 1, 9, 13, 46, 24, 126] ∧
    [1, 1, 16, 15, 60, 49, 168].sum = 310 ∧ [1, 1, 9, 13, 46, 24, 126].sum = 220 := by decide +kernel

/-- How many pairs there are, and how many are their own mirror image, their own exchange, or their own mirror image after an
exchange. -/
def census (l : List (Word × Word)) : List Nat :=
  let own (f : Word × Word → Word × Word) := (l.filter fun d => same (f d).1 d.1 && same (f d).2 d.2).length
  [l.length, own flip, own fun d => (d.2, d.1), own fun d => ((flip d).2, (flip d).1)]

/-- **The fixed points**: no pair is its own mirror image or exchange, and a few are both together. So with lists of the same
length four times the count is the sum of these numbers, and otherwise twice the count is the number of pairs. -/
theorem fixed : sevenSizes.map (fun s => census (normal lists s)) = [[2, 0, 0, 2], [4, 0, 0, 0], [60, 0, 0, 4], [30, 0, 0, 0],
      [120, 0, 0, 0], [186, 0, 0, 10], [336, 0, 0, 0]] ∧
    sevenSizes.map (fun s => census (kept REP119.runs s)) = [[2, 0, 0, 2], [4, 0, 0, 0], [34, 0, 0, 2], [26, 0, 0, 0],
      [92, 0, 0, 0], [90, 0, 0, 6], [252, 0, 0, 0]] := by decide +kernel

/-! ## No pair is left -/

/-- Step REP131B's premises. -/
theorem five_all : REP131B.Five := fun _ _ N hn ho h₅ => REP127.ranked_five (ranked_iff.mpr N) hn ho h₅
theorem six_all : REP131B.Six := fun _ _ N hn ho h₆ => REP128.ranked_six (ranked_iff.mpr N) hn ho h₆

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **Two extra lists are impossible with seven fields.** -/
theorem no_final (hx : xs.Nodup) (h₇ : xs.length = 7) : ¬ Final ws xs p q := fun h => REP131B.no_final five_all six_all h hx h₇

end

/-- **No 1,959 tails are enough for seven fields.** -/
theorem not_enough {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) : ws.length ≠ 1959 := fun hl => by
  obtain ⟨_, _, D⟩ := REP117Seven.seven h hl
  exact no_final (List.nodup_finRange 7) (by decide) D

section
variable {c : Ty} {F : List (Order c)}

/-- **Seven fields need 6,399 orders.** -/
theorem next_bound (h : (Leaf.all c).length = 7) (hd : Decides F) : 6399 ≤ F.length :=
  REP117Seven.next_bound h (fun _ _ _ => no_final (List.nodup_finRange 7) (by decide)) hd

end

/-! ## Controls -/

/-- The lists without `0, 1, 4, 3, 5`. -/
def fewer (n : Nat) : List Word := (lists n).filter fun v => !same v [0, 1, 4, 3, 5]

/-- **Without one of the lists the premise is false, and pairs are lost.** -/
theorem omitted : ¬ Complete fewer ∧ (normal fewer (5, 4, 3)).length < (normal lists (5, 4, 3)).length := by
  refine ⟨fun C => ?_, by decide +kernel⟩
  obtain ⟨ws, P⟩ := (REP127.exactly (q := [0, 1, 4, 3, 5]) (by decide) (by decide) rfl).mpr (by decide)
  exact absurd (C ws _ (ranked_iff.mp P) (by decide) (by decide) (by decide)) (by decide)

/-- **With the run `1, 2, 3` for `1, 2, 3, 4` the counts differ.** -/
theorem wrong_end : sevenSizes.map (fun s => (first (kept [[0, 1, 2], [1, 2, 3], [2, 3, 4, 5], [4, 5, 6]] s)).length) ≠
    [1, 1, 9, 13, 46, 24, 126] := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP129.sure_six' depends on axioms: [propext] -/
#guard_msgs in #print axioms sure_six
/-- info: 'Cleap.Tests.REP129.ranked_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms ranked_iff
/-- info: 'Cleap.Tests.REP129.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms complete
/-- info: 'Cleap.Tests.REP129.covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covered
/-- info: 'Cleap.Tests.REP129.covered_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covered_run
/-- info: 'Cleap.Tests.REP129.counts' does not depend on any axioms -/
#guard_msgs in #print axioms counts
/-- info: 'Cleap.Tests.REP129.fixed' does not depend on any axioms -/
#guard_msgs in #print axioms fixed
/-- info: 'Cleap.Tests.REP129.five_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_all
/-- info: 'Cleap.Tests.REP129.six_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_all
/-- info: 'Cleap.Tests.REP129.no_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_final
/-- info: 'Cleap.Tests.REP129.not_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_enough
/-- info: 'Cleap.Tests.REP129.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms next_bound
/-- info: 'Cleap.Tests.REP129.omitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omitted
/-- info: 'Cleap.Tests.REP129.wrong_end' does not depend on any axioms -/
#guard_msgs in #print axioms wrong_end

end Cleap.Tests.REP129
