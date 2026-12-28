import Cleap.Tests.REP131Pairs
import Cleap.Tests.REP131BOne
import Cleap.Tests.REP131BTwo

/-!
# Cleap.Tests.REP131BPairs: no two extra lists at all, if the lists for one part are complete (step REP131B)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP131B.md. A table for seven fields with 1,959 tails would have two
absent lists in one of seven sizes (step REP117). Steps REP126 and REP131 are about four of them. The other three have five
fields in one list, and four or five in the other.

* `holds`: the claims about six fields that the kernel has checked, with those of the two steps before.
* `ends`, `refused`: a claim about one part refutes a table if one claim is enough for each of its words. The parts for that
  are looked for, so there are no ways to write down. **`refused_sound`**.
* `five`: the 14 lists of five fields that the report of step REP121 prints. `inputs`: the pairs that go with them.
  **`no_pair`**: a table lacks none of the pairs, whether or not the 14 lists are all.
* `Five`, `Six`: the premises that the printed lists are all. Steps REP127 and REP128 are to prove them.
* **`no_final`**: with these two premises no two lists are left, so seven fields have no 1,959 tails that are enough.
* Controls. `counts`: the pairs. `each_needed`, `words_needed`: the fourteen claims, and the words of other parts. `lost`: a
  certificate without its last step is refused.
-/

namespace Cleap.Tests.REP131B

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Parts
open Absent (Word pos same same_iff)
open Rest (only common Final size)
open REP110 (S₆ good₆ cut)
open REP121 (possible)
open REP126 (mem_any part_possible)

/-! ## The claims -/

theorem holds : ∀ d ∈ before6, d.Holds 6 := by
  have next {T : List Claim} {ps : List Proof} {cs : List (List Nat)} (hT : ∀ d ∈ T, d.Holds 6)
      (h : proved S₆ (S₆.masks 11) (S₆.rows 11) 6 T ps cs = true) : ∀ d ∈ ps.map (·.toClaim) ++ T, d.Holds 6 :=
    proved_next good₆ (by decide) rfl (by decide +kernel) hT h
  exact next (next (next (next (next (next REP131.holds proved0) proved1) proved2) proved3) proved4) proved5

/-- The claims about parts that are impossible: those of this step without the first five and the piece of a long one. -/
def main : List Claim := before6.take 12

/-- The claims about a single word, and their mirror images. -/
def single : List Claim :=
  let l := before6.filter fun c => Nat.beq (c.known.length + c.no.length) 1 && c.over 6
  l ++ l.map (·.back 6)

theorem single_hold : ∀ d ∈ single, d.Holds 6 := fun d hd => by
  have key {c : Claim} (h : c ∈ before6.filter fun c => Nat.beq (c.known.length + c.no.length) 1 && c.over 6) :
      c.Holds 6 ∧ c.over 6 = true := by
    obtain ⟨a, b⟩ := List.mem_filter.mp h
    exact ⟨holds c a, (Bool.and_eq_true_iff.mp b).2⟩
  rcases List.mem_append.mp hd with h | h
  · exact (key h).1
  · obtain ⟨c, h', rfl⟩ := List.mem_map.mp h
    exact (key h').1.mirror (key h').2

/-- The claims that say at last that a part is impossible: those of this step, and two of step REP126 about a single word. -/
def finals : List Claim := [{ gone := [], known := [[0, 1, 2, 3, 4]], wide := true },
  { gone := [], known := [[1, 0, 3, 5, 2]], wide := true }] ++ main

theorem finals_hold : ∀ d ∈ finals, d.Holds 6 := by
  have two : ([{ gone := [], known := [[0, 1, 2, 3, 4]], wide := true }, { gone := [], known := [[1, 0, 3, 5, 2]], wide := true }] :
    List Claim).all (follows 6 before6) = true := by decide +kernel
  exact fun d hd => (List.mem_append.mp hd).elim (fun h => follows_sound holds (List.all_eq_true.mp two d h))
    fun h => holds d (List.mem_of_mem_take h)

/-! ## Words from other parts -/

/-- Whether some part of a table that lacks `gone` has the word, or can't have it, by one claim of `T`. -/
def known (T : List Claim) (gone : List Word) (there : Bool) (w : Word) : Bool := (List.range 7).any fun a =>
  !w.any (Nat.beq a) && T.any (bif there then within_part 6 a gone [] [w] else within_part 6 a gone [w] []).covers

/-- Whether the claim `c` refutes the tables that lack `gone`: some part lacks its lists, and one claim of `T` for each of its
words says that the table has it, or hasn't. -/
def ends (T : List Claim) (gone : List Word) (c : Claim) : Bool := (List.range 7).any fun z =>
  (within_part 6 z gone (c.known.map (opened z)) (c.no.map (opened z))).covers c &&
    ((c.known.map (opened z)).all (known T gone true) && (c.no.map (opened z)).all (known T gone false))

/-- Whether one of the claims `F` refutes the tables that lack some lists, or those that lack their mirror image. -/
def refused (T F : List Claim) (gone : List Word) : Bool :=
  gone.all (·.all (Nat.ble · 6)) && F.any fun c => ends T gone c || ends T (gone.map (back 7)) c

section
variable {T F : List Claim} (hT : ∀ d ∈ T, d.Holds 6) (hF : ∀ d ∈ F, d.Holds 6)
include hT

theorem covered {gone ws : List Word} (N : Named 7 ws gone) {z : Nat} (hz : z < 7) {k o : List Word} (K : ∀ v ∈ k, v ∈ ws)
    (O : ∀ v ∈ o, v ∉ ws) (h : T.any (within_part 6 z gone k o).covers = true) (l : ∀ g ∈ gone, ∀ x ∈ g, x ≤ 6) : False :=
  part_impossible hT N l (Nat.lt_succ_iff.mp hz) K O (by
    obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨d, hd, by rw [h]; rfl⟩)

theorem known_sound {gone ws : List Word} (N : Named 7 ws gone) (l : ∀ g ∈ gone, ∀ x ∈ g, x ≤ 6) {w : Word} {there : Bool}
    (h : known T gone there w = true) : (there = true → w ∈ ws) ∧ (there = false → w ∉ ws) := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  have h := (Bool.and_eq_true_iff.mp h).2
  have ha := List.mem_range.mp ha
  refine ⟨fun e => Decidable.byContradiction fun c => ?_, fun e c => ?_⟩ <;> subst e
  · exact covered hT N ha (k := []) (o := [w]) (List.forall_mem_nil _) (List.forall_mem_singleton.mpr c) h l
  · exact covered hT N ha (k := [w]) (o := []) (List.forall_mem_singleton.mpr c) (List.forall_mem_nil _) h l

include hF

theorem ends_sound {gone : List Word} (l : ∀ g ∈ gone, ∀ x ∈ g, x ≤ 6) {c : Claim} (hc : c ∈ F) (h : ends T gone c = true)
    (ws : List Word) : ¬ Named 7 ws gone := fun N => by
  obtain ⟨z, hz, h⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.mp h₂
  exact covered hF N (List.mem_range.mp hz) (fun v hv => (known_sound hT N l (List.all_eq_true.mp h₂ v hv)).1 rfl)
    (fun v hv => (known_sound hT N l (List.all_eq_true.mp h₃ v hv)).2 rfl) (List.any_eq_true.mpr ⟨c, hc, h₁⟩) l

theorem refused_sound {gone : List Word} (h : refused T F gone = true) (ws : List Word) : ¬ Named 7 ws gone := fun N => by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have l : ∀ g ∈ gone, ∀ x ∈ g, x ≤ 6 := fun g hg x hx =>
    Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h₁ g hg) x hx)
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h₂
  refine (Bool.or_eq_true_iff.mp h).elim (ends_sound hT hF l hc · ws N) (ends_sound hT hF (fun g hg x hx => ?_) hc · _ N.mirror)
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact Nat.lt_succ_iff.mp (turn_lt (Nat.lt_succ_iff.mpr (l g' hg' y (List.mem_reverse.mp hy))))

end

/-! ## The pairs -/

/-- The 14 lists of five fields of the report of step REP121. -/
def five : List Word := [
  [0, 1, 4, 3, 5], [0, 2, 1, 3, 4], [0, 2, 1, 4, 5], [0, 2, 4, 5, 3], [1, 2, 4, 3, 5], [2, 0, 1, 3, 5], [3, 2, 5, 0, 1],
  [3, 4, 0, 1, 2], [3, 4, 5, 0, 1], [3, 4, 5, 1, 2], [4, 3, 2, 1, 0], [4, 5, 0, 1, 2], [4, 5, 0, 3, 2], [5, 4, 3, 2, 1]]

/-- Each word once. -/
def once : List Word → List Word
  | [] => []
  | v :: l => bif l.any (same v) then once l else v :: once l

theorem mem_once {v : Word} : ∀ {l : List Word}, v ∈ l → v ∈ once l
  | w :: l, h => by
    unfold once
    cases c : l.any (same w) with
    | true =>
      obtain ⟨x, hx, e⟩ := List.any_eq_true.mp c
      exact mem_once ((List.mem_cons.mp h).elim (fun e' => e' ▸ same_iff.mp e ▸ hx) id)
    | false => exact List.mem_cons.mpr ((List.mem_cons.mp h).imp id mem_once)

/-- Some lists of a part, at each place in a table for seven fields. -/
def near (l : List Word) : List Word := once ((List.range 7).flatMap fun z => l.map (opened z))

theorem mem_near {l : List Word} {q : Word} (hq : ∀ x ∈ q, x < 7) {z : Nat} (hz : z < 7) (no : z ∉ q)
    (h : named 6 z q ∈ l) : q ∈ near l :=
  mem_once (List.mem_flatMap.mpr ⟨z, List.mem_range.mpr hz, List.mem_map.mpr ⟨_, h,
    opened_named (fun x hx => Nat.lt_succ_iff.mp (hq x hx)) no⟩⟩)

/-- Whether `q` is one of `l` in each part without a field that only `p` has. -/
def fitsAll (l : List Word) (p q : Word) : Bool := p.all fun z => q.any (Nat.beq z) || l.any (same (named 6 z q))

/-- The lists of four and of five fields for one part. -/
def short : List Word := possible ++ five

/-- The pairs that go with these lists: five fields in the first, four or five in the second, and at most three common. -/
def inputs : List (List Word) := (near five).flatMap fun p => ((near short).filter fun q =>
  Nat.ble (p.filter fun x => q.any (Nat.beq x)).length 3 && (fitsAll short p q && fitsAll five q p)).map ([p, ·])

theorem inputs_refused : inputs.all (refused single finals) = true := by decide +kernel

/-- **A table for seven fields lacks none of these pairs.** This has no premise. -/
theorem no_pair : ∀ g ∈ inputs, ∀ ws, ¬ Named 7 ws g := fun g hg =>
  refused_sound single_hold finals_hold (List.all_eq_true.mp inputs_refused g hg)

/-! ## If the printed lists are all -/

/-- **The first premise**: a table for six fields that lacks one list of five fields lacks one of the 14. -/
def Five : Prop := ∀ ws v, Named 6 ws [v] → v.Nodup → (∀ x ∈ v, x ∈ List.range 6) → v.length = 5 → v ∈ five

/-- **The second premise**: one that lacks a list of six fields lacks one of the 21. -/
abbrev Six : Prop := REP131.Printed

/-- **With names**: no table lacks a list of five fields and one of four or five, with at most three common. -/
theorem no_named (all : Five) {ws : List Word} {p q : Word} (N : Named 7 ws [p, q]) (hp : p.Nodup ∧ ∀ x ∈ p, x < 7)
    (hq : q.Nodup ∧ ∀ x ∈ q, x < 7) (lp : p.length = 5) (lq : q.length = 4 ∨ q.length = 5)
    (few : (p.filter fun x => q.any (Nat.beq x)).length ≤ 3) {a z : Nat} (ha : a ∈ p) (ha' : a ∉ q)
    (hz : z ∈ q) (hz' : z ∉ p) : False := by
  have S : Named 7 ws [q, p] := ⟨N.table.swap, N.words⟩
  have fq {x : Nat} (hx : x ∈ p) (no : x ∉ q) : named 6 x q ∈ short := by
    obtain ⟨⟨_, P⟩, h₁, h₂⟩ := N.alone hp.2 hq hx no
    exact List.mem_append.mpr (lq.imp (fun e => part_possible P h₁ h₂ ((List.length_map _).trans e))
      fun e => all _ _ P h₁ h₂ ((List.length_map _).trans e))
  have fp {x : Nat} (hx : x ∈ q) (no : x ∉ p) : named 6 x p ∈ five := by
    obtain ⟨⟨_, P⟩, h₁, h₂⟩ := S.alone hq.2 hp hx no
    exact all _ _ P h₁ h₂ ((List.length_map _).trans lp)
  have fit {l : List Word} {p q : Word} (f : ∀ x ∈ p, x ∉ q → named 6 x q ∈ l) : fitsAll l p q = true :=
    List.all_eq_true.mpr fun x hx => by
      by_cases c : x ∈ q
      · rw [mem_any.mpr c]; rfl
      · rw [List.any_eq_true.mpr ⟨_, f x hx c, same_iff.mpr rfl⟩, Bool.or_true]
  refine no_pair [p, q] (List.mem_flatMap.mpr ⟨p, mem_near hp.2 (hq.2 z hz) hz' (fp hz hz'), List.mem_map.mpr ⟨q,
    List.mem_filter.mpr ⟨mem_near hq.2 (hp.2 a ha) ha' (fq ha ha'), ?_⟩, rfl⟩⟩) ws N
  exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr few, Bool.and_eq_true_iff.mpr ⟨fit fun _ => fq, fit fun _ => fp⟩⟩

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **If the printed lists are all, no two extra lists are possible.** So seven fields have no 1,959 tails that are enough. -/
theorem no_final (h₅ : Five) (h₆ : Six) (h : Final ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) : False := by
  have key : p.length = 5 ∧ (q.length = 4 ∨ q.length = 5) ∧ (common p q).length ≤ 3 := by
    have all : ∀ s ∈ [(5, 4, 2), (5, 4, 3), (5, 5, 3)], s.1 = 5 ∧ (s.2.1 = 4 ∨ s.2.1 = 5) ∧ s.2.2 ≤ 3 := by decide
    exact all _ (REP131.sizes_left h₆ h hx h₇)
  obtain ⟨lp, lq, lc⟩ := key
  have ge : 4 ≤ q.length := by omega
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
      exact ⟨h.hq.1, h.hq.2, ge, h.absent.2⟩)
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
  refine no_named h₅ N (list h.hp) (list h.hq) ((List.length_map _).trans lp) (lq.imp (List.length_map _).trans
    (List.length_map _).trans) ?_ (List.mem_map_of_mem ha) (out h.hq.2 (h.hp.2 a ha) ha') (List.mem_map_of_mem hb)
    (out h.hp.2 (h.hq.2 b hb) hb')
  rw [List.filter_map, List.length_map]
  refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr fun x hx => ?_))) lc
  refine Bool.eq_iff_iff.mpr ⟨fun c => decide_eq_true ?_, fun c => mem_any.mpr (List.mem_map_of_mem (of_decide_eq_true c))⟩
  exact Decidable.byContradiction fun no => out h.hq.2 (h.hp.2 x hx) no (mem_any.mp c)

end

/-! ## Controls -/

/-- There are 336 pairs. -/
theorem counts : inputs.length = 336 := by decide +kernel

/-- **None of the fourteen last claims can be left out**: for each, a pair is only refuted by it. -/
theorem each_needed : (([11, 7, 0, 120, 21, 144, 121, 114, 18, 15, 9, 63, 1, 4].zip (List.range 14)).all fun d =>
    ((inputs.drop d.1).take 1).any fun g => !refused single (finals.eraseIdx d.2) g) = true := by decide +kernel

/-- Without the words of other parts no pair is refuted. -/
theorem words_needed : inputs.any (refused [] finals) = false := by decide +kernel

/-- **A certificate without its last step is refused.** -/
theorem lost : proved S₆ (S₆.masks 11) (S₆.rows 11) 6 before5 claims5 (cut (certs5.dropLast.dropLast ++ [0]) []) = false := by
  decide +kernel

end Cleap.Tests.REP131B

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP131B.proved0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.proved0
/-- info: 'Cleap.Tests.REP131B.proved1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.proved1
/-- info: 'Cleap.Tests.REP131B.proved2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.proved2
/-- info: 'Cleap.Tests.REP131B.proved3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.proved3
/-- info: 'Cleap.Tests.REP131B.proved4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.proved4
/-- info: 'Cleap.Tests.REP131B.proved5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.proved5
/-- info: 'Cleap.Tests.REP131B.holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.holds
/-- info: 'Cleap.Tests.REP131B.single_hold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.single_hold
/-- info: 'Cleap.Tests.REP131B.finals_hold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.finals_hold
/-- info: 'Cleap.Tests.REP131B.covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.covered
/-- info: 'Cleap.Tests.REP131B.known_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.known_sound
/-- info: 'Cleap.Tests.REP131B.ends_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.ends_sound
/-- info: 'Cleap.Tests.REP131B.refused_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.refused_sound
/-- info: 'Cleap.Tests.REP131B.mem_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.mem_once
/-- info: 'Cleap.Tests.REP131B.mem_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.mem_near
/-- info: 'Cleap.Tests.REP131B.inputs_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.inputs_refused
/-- info: 'Cleap.Tests.REP131B.no_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.no_pair
/-- info: 'Cleap.Tests.REP131B.no_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.no_named
/-- info: 'Cleap.Tests.REP131B.no_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.no_final
/-- info: 'Cleap.Tests.REP131B.counts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.counts
/-- info: 'Cleap.Tests.REP131B.each_needed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.each_needed
/-- info: 'Cleap.Tests.REP131B.words_needed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.words_needed
/-- info: 'Cleap.Tests.REP131B.lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP131B.lost
