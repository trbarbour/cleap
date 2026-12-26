import Cleap.Bridge.REP67Agrees
import Cleap.Tests.REP31Links
import Cleap.Tests.REP67Queries

/-!
# Cleap.Tests.REP67Client: a client that counts for generated queries (step REP67)

doc/TASK-LEAN-AFTER-811.md, "REP67"; `Cleap/Bridge/REP67Agrees.lean`; doc/reports/REPORT-REP67.md. The queries are in
`Cleap/Tests/REP67Queries.lean`, and this module imports them.

1. For each query a source text, and the proof that the generated program is its translation, at every fuel and supply. For
   `orElse` and `bound` the proof is uniform in the bit from outside.
2. The counts, at every place, positive fuel and budget from a bound on. The numbers come from the source. **No premise is about
   a run, and no run is computed for them.**
3. What fails: a result that isn't read, a match in the wrong place, a source with one draw too many, and a budget too small.
   Here runs are computed, to show the wrong numbers.
-/

namespace Cleap.Tests.REP67Client

open Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP67
open Cleap.Tests.REP31Links Cleap.Tests.REP67Queries
open KicsLean (ID Program Supply searchAt)

/-! ## The sources -/

def yes {Γ : Nat} : Raw Γ := .lit true
def no {Γ : Nat} : Raw Γ := .lit false
def coin {Γ : Nat} : Raw Γ := .or no yes
/-- `let x := free; let y := free; body`, where `y` is variable 0 and `x` is variable 1. -/
def bits2 (body : Raw 2) : Raw 0 := .bind .free (.bind .free body)

def equalR : Raw 0 := bits2 (.post (.eq (.var 1) (.var 0)) (.var 0))
/-- Where `x` was read, the generator has already replaced it by its value, so here too. -/
def selfR : Raw 0 := .bind coin (.test (.var 0) (.test yes no yes) no)
def twoR : Raw 0 := .bind coin (.bind coin (.test (.var 1) (.test (.var 0) no yes) (.var 0)))
def misplacedR : Raw 0 := bits2 (.test (.var 1) (.var 0) (.var 0))
def replacedR : Raw 0 := bits2 (.var 0)
/-- The sources of the queries with an input are functions of that input. -/
def orElseR (b : Bool) : Raw 0 := .bind coin (.bind .free (.test (.var 1) (.var 0) (.lit b)))
def boundR (b : Bool) : Raw 0 := bits2 (.post (.eq (.var 1) (.lit b)) (.test (.var 0) (.var 1) no))

/-! ## The generated programs are their translations -/

/-- A bit from outside, as the generated programs take it. -/
def given (b : Bool) : Bool.L := Bool.L.ofRef (.ofBool b)

abbrev Agree (q : Program Bool.L) (r : Raw 0) : Prop := Agrees Bool.L.refIso q r

theorem equalOpen_agrees : Agree equalOpen.L equalR := fun n s => by
  refine (ensure_ref _ n _).trans ?_
  rw [Bool.L.toRef_ofRef]; rfl

/-- **The last match is in the source too**: `equalRead` is `equalOpen` with a last step that reads the result. -/
theorem equalRead_agrees : Agree equalRead.L equalR.read := fun n s => by
  refine ((isTest equalRead.M1.G) n _ _ _).trans ?_
  rw [ensure_ref, Bool.L.toRef_ofRef]; rfl

theorem self_agrees : Agree selfDiffers.L selfR := fun n s => by
  refine ((isTest selfDiffers.M1.G) n _ _ _).trans ?_
  rw [isTest selfDiffers.M2.G, choose_ref n 0 s nobody]; rfl

theorem two_agrees : Agree twoDiffer.L twoR := fun n s => by
  refine ((isTest twoDiffer.M1.G) n _ _ _).trans ?_
  rw [isTest twoDiffer.M2.G, choose_ref n 0 s nobody, choose_ref n 1 s nobody]; rfl

theorem misplaced_agrees : Agree misplaced.L misplacedR := fun n _ => (isTest misplaced.M1.G) n _ _ _

theorem replaced_agrees : Agree replaced.L replacedR.read := fun n _ => (isTest replaced.M1.G) n _ _ _

/-- **Uniform in the bit from outside**, and in the fuel and the supply. -/
theorem orElse_agrees (b : Bool) : Agree (fun n s => orElse.L n s (given b)) (orElseR b).read := fun n s => by
  refine ((isTest orElse.M2.G) n _ _ _).trans ?_
  rw [isTest orElse.M1.G, choose_ref n 0 s nobody, given, Bool.L.toRef_ofRef]; rfl

theorem bound_agrees (b : Bool) : Agree (fun n s => bound.L n s (given b)) (boundR b).read := fun n s => by
  refine ((isTest bound.M2.G) n _ _ _).trans ?_
  rw [ensure_ref, isTest bound.M1.G, Bool.L.toRef_ofRef]; cases b <;> rfl

/-! ## The counts, without a run -/

/-- The world of the query's draws, written by hand: a bit for each of the first two places. -/
def two (s : Supply) : World := [(Supply.idAt 0 s, 2), (Supply.idAt 1 s, 2)]
def one (s : Supply) : World := [(Supply.idAt 0 s, 2)]

/-- What the client sees: the assignments that the answers `v` of a round stand for. -/
abbrev counted (W : Supply → World) (q : Program Bool.L) (s : Supply) (n budget : Nat) (v : Bool) : Nat :=
  total Bool.L.refIso (W s) (started q s) n budget v

/-- **Two equal bits, read at the end**: each value in one of the four ways. -/
theorem equal_count (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted two equalRead.L s (n + 1) budget v = 1 :=
  (equalRead_agrees.count s n hb v).trans (by revert v; decide +kernel)

/-- **One draw read twice**: a bit never differs from itself. -/
theorem self_count (s : Supply) (n : Nat) {budget : Nat} (hb : 3 ≤ budget) (v : Bool) :
    counted one selfDiffers.L s (n + 1) budget v = if v then 0 else 2 :=
  (self_agrees.count_settled rfl s n hb v).trans (by revert v; decide +kernel)

/-- **Two draws**: they differ in two of the four ways. -/
theorem two_count (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted two twoDiffer.L s (n + 1) budget v = 2 :=
  (two_agrees.count_settled rfl s n hb v).trans (by revert v; decide +kernel)

/-- **The match on the result**, with a draw that nothing reads. It counts all the same: two ways for each value. -/
theorem replaced_count (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted two replaced.L s (n + 1) budget v = 2 :=
  (replaced_agrees.count s n hb v).trans (by revert v; decide +kernel)

/-- **Uniform in the input**: the bit from outside comes out in three of the four ways, and the other bit in one. -/
theorem orElse_count (b : Bool) (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted two (fun n s => orElse.L n s (given b)) s (n + 1) budget v = if v = b then 3 else 1 :=
  ((orElse_agrees b).count s n (by cases b <;> exact hb) v).trans (by revert v; revert b; decide +kernel)

/-- The same for a guard on the input: `x` is `b`, so `x and y` is true in one way if `b` is, and otherwise in none. -/
theorem bound_count (b : Bool) (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted two (fun n s => bound.L n s (given b)) s (n + 1) budget v = if v then (if b then 1 else 0) else (if b then 1 else 2) :=
  ((bound_agrees b).count s n (by cases b <;> exact hb) v).trans (by revert v; revert b; decide +kernel)

/-- **The answers are bits**, so the client's reader invents nothing: each value is the term `false` or `true` itself. -/
theorem orElse_closed (b : Bool) (s : Supply) (n budget : Nat) :
    ∀ a ∈ (searchAt (started (fun n s => orElse.L n s (given b)) s) n budget).answers, a.value = .false ∨ a.value = .true := by
  intro a ha
  have h := (orElse_agrees b).closed (Raw.read_settled _) s n budget a ha
  cases e : bitOf Bool.L.refIso a <;> rw [e] at h
  · exact .inl h
  · exact .inr h

/-! ## What fails -/

/-- **Without the last match** the program agrees with its source just as well. But nothing reads the result, the check on the
source says so, and the client counts an open answer as `false`: 2 and 0 where the source has 1 and 1. -/
theorem open_count : equalR.settled = false ∧ (∀ v, equalR.ways v = 1) ∧
    counted two equalOpen.L .root 1 7 true = 0 ∧ counted two equalOpen.L .root 1 7 false = 2 := by decide +kernel

/-- **A match in the wrong place.** `misplaced` ends with a match, and agrees with its source. The match reads `x` and the
result is `y`, so the count is wrong in the same way: 4 and 0 where the source has 2 and 2. -/
theorem misplaced_count : misplacedR.settled = false ∧ (∀ v, misplacedR.ways v = 2) ∧
    counted two misplaced.L .root 1 7 true = 0 ∧ counted two misplaced.L .root 1 7 false = 4 := by decide +kernel

/-- Whether a term is one of the two bits. -/
def isBit : Bool.L → Bool
  | .false | .true => true
  | _ => false

/-- So it agrees with no source whose last step reads the result, whatever that source is. -/
theorem misplaced_never (r : Raw 0) : ¬ Agree misplaced.L r.read := fun h => by
  have c : ∀ a ∈ (searchAt (started misplaced.L .root) 1 7).answers, isBit a.value = true := fun a ha => by
    rw [h.closed r.read_settled .root 1 7 a ha]; cases bitOf Bool.L.refIso a <;> rfl
  exact absurd (List.all_eq_true.mpr c) (by decide +kernel)

/-- **The proof of agreement can't be left out.** The source with two draws is a good source, but not that of the query with one:
its count would say that a bit differs from itself in two ways. -/
theorem wrong_source : ¬ Agree selfDiffers.L twoR := fun h => by
  have c := h.count_settled rfl .root 0 (Nat.le_refl _) true
  revert c; decide +kernel

/-- **A world with a draw too many** doubles the count of the shared draw. -/
theorem wrong_world : counted two selfDiffers.L .root 1 7 false = 4 ∧ counted one selfDiffers.L .root 1 7 false = 2 := by
  decide +kernel

/-- **The bound is needed, and so is fuel**: with four nodes one way of `orElse true` is missing, and without fuel `equalRead`
has no answers. -/
theorem too_small : counted two (fun n s => orElse.L n s (given true)) .root 1 4 true = 2 ∧
    counted two equalRead.L .root 0 7 true = 0 ∧ counted two equalRead.L .root 0 7 false = 0 := by decide +kernel

/-- **A check from outside**: the runs, computed at one place, give the numbers of the theorems. Nothing above uses this. -/
theorem runs : (∀ v, counted two equalRead.L .root 1 7 v = 1) ∧
    (∀ v, counted one selfDiffers.L .root 1 3 v = if v then 0 else 2) ∧ (∀ v, counted two twoDiffer.L .root 1 7 v = 2) ∧
    (∀ v, counted two replaced.L .root 1 7 v = 2) ∧
    (∀ b v, counted two (fun n s => orElse.L n s (given b)) .root 1 7 v = if v = b then 3 else 1) := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP67.searchAt_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.REP67.searchAt_ref
/-- info: 'Cleap.REP67.Agrees.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP67.Agrees.count
/-- info: 'Cleap.REP67.Agrees.count_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP67.Agrees.count_settled
/-- info: 'Cleap.REP67.Agrees.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP67.Agrees.closed
/-- info: 'Cleap.REP67.Agrees.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP67.Agrees.enough
/-- info: 'Cleap.Tests.REP67Client.equalRead_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms equalRead_agrees
/-- info: 'Cleap.Tests.REP67Client.orElse_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms orElse_agrees
/-- info: 'Cleap.Tests.REP67Client.bound_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound_agrees
/-- info: 'Cleap.Tests.REP67Client.equal_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms equal_count
/-- info: 'Cleap.Tests.REP67Client.self_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms self_count
/-- info: 'Cleap.Tests.REP67Client.two_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_count
/-- info: 'Cleap.Tests.REP67Client.replaced_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms replaced_count
/-- info: 'Cleap.Tests.REP67Client.orElse_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms orElse_count
/-- info: 'Cleap.Tests.REP67Client.bound_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound_count
/-- info: 'Cleap.Tests.REP67Client.orElse_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms orElse_closed
/-- info: 'Cleap.Tests.REP67Client.misplaced_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms misplaced_never
/-- info: 'Cleap.Tests.REP67Client.wrong_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wrong_source

end Cleap.Tests.REP67Client
