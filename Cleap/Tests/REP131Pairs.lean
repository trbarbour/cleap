import Cleap.Bridge.REP131Steps
import Cleap.Tests.REP126Four
import Cleap.Tests.REP131Search

/-!
# Cleap.Tests.REP131Pairs: extra lists of six and of four fields (step REP131)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP131.md. Seven fields, and two absent lists: `p` has six fields,
`q` four, and three are common. The report of step REP121 prints 21 lists of six fields, by places. A solver found no table
for six fields that lacks another one. That isn't proved here.

* `holds`: the claims about six fields that the kernel has checked, with those of step REP126.
* `six`: the 21 lists. `inputs`: the pairs that go with them and with step REP121, in both directions.
* `ways`: six ways to refute them. **`no_pair`**: a table lacks none of the pairs, whether or not the 21 lists are all.
* `Printed`: the premise that they are all. **`no_six_four`**: with it the size with six, four and three common fields is
  impossible. `sizes_left`: then three sizes are left of those of step REP126.
* Controls. `counts`: the pairs, and how many step REP119 leaves. `before`: how many the claims of step REP126 settle.
  `each_needed`, `lost`, `no_start`: all six ways are needed, the last step of a certificate, and the first steps of a way.
-/

namespace Cleap.Tests.REP131

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Parts
open Absent (Word pos same same_iff)
open Rest (only common Final size)
open REP110 (S₆ good₆ cut)
open REP126 (goes mem_any)

/-! ## The claims -/

theorem holds : ∀ d ∈ before4, d.Holds 6 := by
  have next {T : List Claim} {ps : List Proof} {cs : List (List Nat)} (hT : ∀ d ∈ T, d.Holds 6)
      (h : proved S₆ (S₆.masks 11) (S₆.rows 11) 6 T ps cs = true) : ∀ d ∈ ps.map (·.toClaim) ++ T, d.Holds 6 :=
    proved_next good₆ (by decide) rfl (by decide +kernel) hT h
  exact next (next (next (next REP126.holds proved0) proved1) proved2) proved3

/-! ## The pairs -/

/-- The 21 lists of the report of step REP121. -/
def six : List Word := [
  [0, 1, 2, 3, 4, 5], [0, 1, 2, 5, 3, 4], [1, 0, 2, 3, 5, 4], [1, 0, 3, 2, 5, 4], [1, 0, 5, 2, 3, 4], [1, 2, 0, 3, 4, 5],
  [1, 2, 3, 0, 5, 4], [1, 2, 5, 0, 3, 4], [2, 0, 4, 1, 5, 3], [2, 1, 0, 5, 4, 3], [3, 0, 4, 1, 5, 2], [3, 2, 4, 1, 5, 0],
  [3, 2, 5, 4, 1, 0], [4, 5, 2, 3, 0, 1], [4, 5, 3, 2, 0, 1], [5, 0, 4, 1, 3, 2], [5, 1, 3, 2, 4, 0], [5, 2, 4, 1, 3, 0],
  [5, 3, 4, 1, 2, 0], [5, 4, 1, 0, 3, 2], [5, 4, 3, 2, 1, 0]]

/-- The lists of six fields without the field `z`, each with the lists `q` that go with it: `q` has `z` and is possible in each
part without a field that only `p` has. -/
def inputs : List (List Word) := (List.range 7).flatMap fun z => six.flatMap fun v =>
  (REP126.lists.filter fun q => q.any (Nat.beq z) && goes (opened z v) q).map fun q => [opened z v, q]

/-- The first steps if `p` has no field at the place 3 and `q` is `3210`. -/
def start : List Step := [
  ⟨2, [0, 1, 4, 5, 3], true⟩, ⟨1, [0, 2, 4, 5, 3], true⟩, ⟨0, [1, 2, 4, 5, 3], true⟩, ⟨2, [5, 0, 1, 3], false⟩,
  ⟨6, [5, 0, 1, 2], false⟩, ⟨2, [0, 1, 3, 5, 6], true⟩, ⟨1, [0, 2, 3, 5, 6], true⟩, ⟨0, [1, 2, 3, 5, 6], true⟩,
  ⟨0, [5, 1, 2, 3], false⟩, ⟨2, [5, 6, 3, 1, 0], false⟩, ⟨0, [5, 6, 3, 2, 1], false⟩, ⟨4, [1, 0, 2, 6, 5], false⟩,
  ⟨6, [1, 0, 2, 5, 4], false⟩]

/-- Why the pairs are impossible. The first two ways are for 252 of them, the next three for `q = 3210` if `p` has no field at
the place 3: 19 of the 21 lists, and one each. The last is for `q = 3210` and any `p` without a field at the place 0. -/
def ways : List Way := [
  ⟨[⟨1, [4, 0, 3, 6, 5], true⟩], 2⟩, ⟨[⟨6, [0, 1, 2, 4, 5], true⟩], 3⟩,
  ⟨start ++ [⟨2, [0, 1, 4, 5, 6], true⟩, ⟨1, [0, 2, 4, 5, 6], true⟩, ⟨0, [1, 2, 4, 5, 6], true⟩, ⟨2, [4, 5, 6, 1], false⟩,
    ⟨0, [4, 5, 6, 2], false⟩, ⟨5, [4, 6, 2, 1, 0], false⟩, ⟨4, [5, 6, 2, 1, 0], false⟩, ⟨0, [6, 5, 4, 1, 2], false⟩], 3⟩,
  ⟨start ++ [⟨2, [0, 1, 4, 5, 6], true⟩, ⟨1, [0, 2, 4, 5, 6], true⟩, ⟨0, [1, 2, 4, 5, 6], true⟩, ⟨6, [4, 5, 2, 1, 0], false⟩,
    ⟨0, [4, 5, 6, 2], false⟩, ⟨4, [5, 6, 2, 1, 0], false⟩], 3⟩,
  ⟨start ++ [⟨1, [5, 0, 2, 3], false⟩, ⟨6, [0, 1, 2, 5, 4], true⟩, ⟨1, [0, 2, 4, 5, 6], true⟩, ⟨0, [1, 2, 4, 5, 6], true⟩,
    ⟨6, [4, 5, 2, 1, 0], false⟩, ⟨0, [4, 5, 6, 2], false⟩, ⟨0, [6, 5, 4, 1, 2], false⟩], 3⟩,
  ⟨[⟨1, [0, 2, 4, 5, 6], true⟩, ⟨6, [4, 5, 2, 1, 0], false⟩, ⟨1, [4, 5, 6, 2], false⟩], 3⟩]

/-- Whether one of the ways refutes the tables that lack some lists, or those that lack their mirror image. -/
def refused (T : List Claim) (ws : List Way) (gone : List Word) : Bool :=
  ws.any fun w => w.refutes 6 T gone || w.refutes 6 T (gone.map (back 7))

theorem refused_sound {T : List Claim} (hT : ∀ d ∈ T, d.Holds 6) {l : List Way} {gone : List Word}
    (h : refused T l gone = true) (ws : List Word) : ¬ Named 7 ws gone := fun N => by
  obtain ⟨w, _, h⟩ := List.any_eq_true.mp h
  exact (Bool.or_eq_true_iff.mp h).elim (Way.sound hT · ws N) (Way.sound hT · _ N.mirror)

theorem inputs_refused : inputs.all (refused before4 ways) = true := by decide +kernel

/-- **A table for seven fields lacks none of these pairs.** This has no premise. -/
theorem no_pair : ∀ g ∈ inputs, ∀ ws, ¬ Named 7 ws g := fun g hg =>
  refused_sound holds (List.all_eq_true.mp inputs_refused g hg)

/-! ## If the 21 lists are all -/

/-- **The premise**: a table for six fields that lacks one list of six fields lacks one of the 21. The solver says so, and it
isn't proved here. -/
def Printed : Prop := ∀ ws v, Named 6 ws [v] → v.Nodup → (∀ x ∈ v, x ∈ List.range 6) → v.length = 6 → v ∈ six

/-- **With names**: then no table lacks a list of six fields and one of four that has another field. -/
theorem no_named (all : Printed) {ws : List Word} {p q : Word} (N : Named 7 ws [p, q]) (hp : p.Nodup ∧ ∀ x ∈ p, x < 7)
    (hq : q.Nodup ∧ ∀ x ∈ q, x < 7) (lp : p.length = 6) (lq : q.length = 4) {a z : Nat} (ha : a ∈ p) (ha' : a ∉ q)
    (hz : z ∈ q) (hz' : z ∉ p) : False := by
  have fit {x : Nat} (hx : x ∈ p) (no : x ∉ q) : REP126.fits x q = true := by
    obtain ⟨⟨_, P⟩, h₁, h₂⟩ := N.alone hp.2 hq hx no
    exact List.any_eq_true.mpr ⟨_, REP126.part_possible P h₁ h₂ ((List.length_map _).trans lq), same_iff.mpr rfl⟩
  have S : Named 7 ws [q, p] := ⟨N.table.swap, N.words⟩
  obtain ⟨⟨_, P⟩, h₁, h₂⟩ := S.alone hq.2 hp hz hz'
  have mem := all _ _ P h₁ h₂ ((List.length_map _).trans lp)
  have e : opened z (named 6 z p) = p := opened_named (fun x hx => Nat.lt_succ_iff.mp (hp.2 x hx)) hz'
  refine no_pair [p, q] (List.mem_flatMap.mpr ⟨z, List.mem_range.mpr (hq.2 z hz), List.mem_flatMap.mpr ⟨_, mem,
    List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨?_, ?_⟩, by rw [e]⟩⟩⟩) ws N
  · refine List.mem_filter.mpr ⟨mem_seqs_of hq.1 (fun x hx => List.mem_range.mpr (hq.2 x hx)) (Nat.le_of_eq lq), ?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.symm ▸ lq, List.any_eq_true.mpr ⟨a, List.mem_range.mpr (hp.2 a ha), ?_⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨avoids.mpr ha', fit ha ha'⟩
  · refine Bool.and_eq_true_iff.mpr ⟨mem_any.mpr hz, e.symm ▸ List.all_eq_true.mpr fun x hx => ?_⟩
    by_cases c : x ∈ q
    · rw [mem_any.mpr c]; rfl
    · rw [fit hx c, Bool.or_true]

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **If the 21 lists are all, the two extra lists don't have six and four fields.** -/
theorem no_six_four (all : Printed) (h : Final ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) : size p q ≠ (6, 4, 3) := by
  intro e
  have lp : p.length = 6 := congrArg (·.1) e
  have lq : q.length = 4 := congrArg (·.2.1) e
  have lc : (common p q).length = 3 := congrArg (·.2.2) e
  have other {p q : List α} (c : (common p q).length < p.length) : ∃ a ∈ p, a ∉ q := by
    have := Rest.only_length (p := p) (q := q)
    match e : only p q with
    | [] => rw [e, List.length_nil] at this; omega
    | a :: _ => exact ⟨a, Rest.mem_only.mp (e ▸ List.mem_cons_self)⟩
  obtain ⟨a, ha, ha'⟩ := other (p := p) (q := q) (by omega)
  obtain ⟨b, hb, hb'⟩ := other (p := q) (q := p) (by have := Rest.common_swap h.hp.1 h.hq.1; omega)
  obtain ⟨ys, P, _, vs, N⟩ := named_of h.surplus hx h.empty h.distinct (fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨h.hp.1, h.hp.2, by omega, h.absent.1⟩
    · cases List.mem_singleton.mp hg
      exact ⟨h.hq.1, h.hq.2, by omega, h.absent.2⟩)
  have on {x : α} (h : x ∈ xs) : x ∈ ys := P.mem_iff.mpr h
  have list {w : List α} (hw : w.Nodup ∧ ∀ x ∈ w, x ∈ xs) :
      (w.map (pos · ys)).Nodup ∧ ∀ k ∈ w.map (pos · ys), k < 7 :=
    ⟨nodup_map hw.1 fun x hx y hy => Absent.pos_inj (on (hw.2 x hx)) (on (hw.2 y hy)), fun k hk => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact h₇ ▸ P.length_eq ▸ Single.pos_lt (on (hw.2 x hx))⟩
  have out {w : List α} (hw : ∀ x ∈ w, x ∈ xs) {x : α} (hx : x ∈ xs) (no : x ∉ w) : pos x ys ∉ w.map (pos · ys) := fun h => by
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    exact no (Absent.pos_inj (on (hw y hy)) (on hx) e ▸ hy)
  rw [h₇] at N
  exact no_named all N (list h.hp) (list h.hq) ((List.length_map _).trans lp) ((List.length_map _).trans lq)
    (List.mem_map_of_mem ha) (out h.hq.2 (h.hp.2 a ha) ha') (List.mem_map_of_mem hb) (out h.hp.2 (h.hq.2 b hb) hb')

/-- Then three sizes are left. -/
theorem sizes_left (all : Printed) (h : Final ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) :
    size p q ∈ [(5, 4, 2), (5, 4, 3), (5, 5, 3)] := by
  have no := no_six_four all h hx h₇
  have key : ∀ s ∈ [(5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)], s ≠ (6, 4, 3) → s ∈ [(5, 4, 2), (5, 4, 3), (5, 5, 3)] := by
    decide
  exact key _ (REP126.sizes_left h hx h₇) no

end

/-! ## Controls -/

/-- There are 336 pairs, so 168 up to the mirror image, as step REP121 counted. For 126 of these the common fields go with step
REP119: they are among `1234` or `2345`, or are `012` or `456`. -/
theorem counts : inputs.length = 336 ∧ (inputs.filter fun g => match g with
    | [p, q] => [[0, 1, 2], [1, 2, 3, 4], [2, 3, 4, 5], [4, 5, 6]].any fun r => p.all fun x => !q.any (Nat.beq x) || r.any (Nat.beq x)
    | _ => false).length = 252 ∧ (inputs.all fun g => inputs.any (sames (g.map (back 7)))) = true := by decide +kernel

/-- The claims of step REP126 are enough for 252 of the 336. -/
theorem before : (inputs.filter (refused REP126.before14 ways)).length = 252 := by decide +kernel

/-- **No way can be left out.** -/
theorem each_needed : ((List.range 6).all fun i => !inputs.all (refused before4 (ways.eraseIdx i))) = true := by
  decide +kernel

/-- **A certificate without its last step is refused.** -/
theorem lost : proved S₆ (S₆.masks 11) (S₆.rows 11) 6 before3 claims3 (cut (certs3.dropLast.dropLast ++ [0]) []) = false := by
  decide +kernel

/-- **A way without its first steps is refused**: `start` is needed. -/
theorem no_start : (ways.any fun w => Nat.blt 13 w.steps.length &&
    inputs.any (refused before4 [⟨w.steps.drop 13, w.last⟩])) = false := by decide +kernel

end Cleap.Tests.REP131

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.part_impossible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.part_impossible
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.leads_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.leads_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.Way.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.Way.sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.Named.alone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.Named.alone
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.opened_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.opened_named
/-- info: 'Cleap.Tests.REP131.holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.holds
/-- info: 'Cleap.Tests.REP131.refused_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.refused_sound
/-- info: 'Cleap.Tests.REP131.inputs_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.inputs_refused
/-- info: 'Cleap.Tests.REP131.no_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.no_pair
/-- info: 'Cleap.Tests.REP131.no_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.no_named
/-- info: 'Cleap.Tests.REP131.no_six_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.no_six_four
/-- info: 'Cleap.Tests.REP131.sizes_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.sizes_left
/-- info: 'Cleap.Tests.REP131.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.counts
/-- info: 'Cleap.Tests.REP131.before' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.before
/-- info: 'Cleap.Tests.REP131.each_needed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.each_needed
/-- info: 'Cleap.Tests.REP131.lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.lost
/-- info: 'Cleap.Tests.REP131.no_start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.no_start
/-- info: 'Cleap.Tests.REP131.proved0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.proved0
/-- info: 'Cleap.Tests.REP131.proved1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.proved1
/-- info: 'Cleap.Tests.REP131.proved2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.proved2
/-- info: 'Cleap.Tests.REP131.proved3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131.proved3
