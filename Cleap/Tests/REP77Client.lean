import Cleap.Bridge.REP77Source
import Cleap.Tests.REP59Nested

/-!
# Cleap.Tests.REP77Client: counts whose world comes from the source (step REP77)

doc/TASK-LEAN-AFTER-867.md, "REP77"; `Cleap/Bridge/REP77Source.lean`; doc/reports/REPORT-REP77.md. The types are those of steps
REP51 and REP59: `outer` has six values, `two` has five, and `opt empty` is `none | some (e : Empty)`, with one.

1. An empty nested type, and a sibling with values. The counts hold for every budget at which the client says `exact`.
2. A world with an entry left out, a stale name, a wrong type. The client of step REP69 calls wrong numbers exact, and the check
   against the source finds the fault first.
3. A cut before a malformed path: the raw cut, the exact count and the evidence for the whole traversal are three answers.
4. The cost where every type has values.
-/

namespace Cleap.Tests.REP77Client

open Cleap.REP24 (round occurrences)
open Cleap.REP31 (bit)
open Cleap.REP41 (Ty)
open Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP77 Cleap.Tests.REP51Nested Cleap.Tests.REP59Nested
open KicsLean (searchAt)

/-! ## The sources -/

/-- `match x with | none => p | some _ => q`, where `q` has the field as its first name. -/
abbrev onOpt {Γ : Ctx} {t : Ty .type} (x : Cleap.REP41.Var Γ (opt t)) (p : Src Γ none) (q : Src (t :: Γ) none) : Src Γ none :=
  .case x (.arm p (.arm q .done))
/-- `match c with | none => p | two _ _ => q`. -/
abbrev onTwo {Γ : Ctx} (x : Cleap.REP41.Var Γ two) (p : Src Γ none) (q : Src (bitTy :: bitTy :: Γ) none) : Src Γ none :=
  .case x (.arm p (.arm q .done))
abbrev onBit {Γ : Ctx} (x : Cleap.REP41.Var Γ bitTy) (p q : Src Γ none) : Src Γ none := .case x (.arm p (.arm q .done))

/-- `let x : Option Empty := free; match x with | none => true | some _ => false`. -/
def hollowS : Src [opt empty] none := onOpt .z (.ret true) (.ret false)
/-- `match y with | none => true | some c => match c with | none => false | two _ _ => true`. -/
def innerS {Γ : Ctx} (y : Cleap.REP41.Var Γ outer) : Src Γ none := onOpt y (.ret true) (onTwo .z (.ret false) (.ret true))
def oneS : Src [outer] none := innerS .z
/-- `match x with | none => true | some _ => (the last one, for y)`: the search asks for `y` below the empty type only. -/
def belowS : Src [opt empty, outer] none := onOpt .z (.ret true) (innerS (.s (.s .z)))
/-- `none | bad (e : Empty) | good (b : Bool)`. -/
def three : Ty .type := .data (.alt .nil (.alt (.field empty .nil) (.alt (.field bitTy .nil) .none)))
/-- `match x with | none => true | bad _ => false | good b => b`. -/
def siblingS : Src [three] none :=
  .case .z (.arm (.ret true) (.arm (.ret false) (.arm (onBit .z (.ret false) (.ret true)) .done)))
/-- An unknown that nobody reads, and its type has no value. -/
def idleS : Src [outer, empty] none := innerS .z
/-- A shared field and an equality: `match x with | none => false | some c => (c =:= y) &> true`. -/
def equalS : Src [outer, two] none := onOpt .z (.ret false) (.same .z (.s (.s .z)) (.ret true))
/-- `x` is read again below its own `some c`, and the arm for `none` uses `c`. The search never gets there. -/
def againS : Src [outer] none := onOpt .z (.ret true) (onOpt (.s .z) (onTwo .z (.ret false) (.ret false)) (onTwo .z (.ret false)
  (.ret true)))

/-- What an accepted client says. -/
structure Said where
  /-- The runtime's own flag. -/
  cut : Bool
  exact : Bool
  /-- The counts of `true` and `false`. -/
  counts : Nat × Nat
  nodes : Nat
  deriving DecidableEq

def says {Γ : Ctx} (p : Src Γ none) (budget : Nat) : Option Said :=
  match counted p (world 0 Γ) budget with
  | .ok c => some ⟨c.reply.flags.budgetCut, c.exact, (c.low true, c.low false), c.reply.nodes⟩
  | .error _ => none
def fault {Γ : Ctx} (p : Src Γ none) (W : World) (budget : Nat) : Option Fault :=
  match counted p W budget with
  | .ok _ => none
  | .error f => some f
/-- What the client of step REP69 says in a world that it is given: `exact`, and the counts. -/
def believes {Γ : Ctx} (p : Src Γ none) (W : World) (budget : Nat) : Bool × Nat × Nat :=
  let c := count W bit p.program 0 budget
  (c.exact, c.low true, c.low false)

/-! ## An empty nested type, and a sibling with values -/

/-- **Below the empty type the search stops**, with the raw flag set. **With an inhabited sibling it must go on**: after two nodes
of `siblingS` the next path has weight 0, but one of weight 2 waits behind it. -/
theorem rows : says hollowS 60 = some ⟨true, true, (1, 0), 2⟩ ∧ says belowS 60 = some ⟨true, true, (6, 0), 2⟩ ∧
    says siblingS 2 = some ⟨true, false, (1, 0), 2⟩ ∧ says siblingS 60 = some ⟨false, true, (2, 1), 6⟩ ∧
    says oneS 60 = some ⟨false, true, (5, 1), 5⟩ := by decide +kernel

/-- An idle unknown of an empty type: no input exists, and nothing is searched. An equality, and an arm that is never reached. -/
theorem more_rows : says idleS 60 = some ⟨true, true, (0, 0), 0⟩ ∧ says equalS 60 = some ⟨false, true, (5, 5), 4⟩ ∧
    says againS 60 = some ⟨false, true, (5, 1), 5⟩ := by decide +kernel

/-- The sources' own counts, from their meaning on ordinary values. No search is in this. -/
theorem source_counts : (∀ v, hollowS.ways v = if v then 1 else 0) ∧ (∀ v, belowS.ways v = if v then 6 else 0) ∧
    (∀ v, siblingS.ways v = if v then 2 else 1) ∧ (∀ v, oneS.ways v = if v then 5 else 1) ∧ (∀ v, idleS.ways v = 0) ∧
    (∀ v, equalS.ways v = 5) ∧ (∀ v, againS.ways v = if v then 5 else 1) := by decide +kernel

/-- **By the theorem, for every budget**: whatever list of unknowns is accepted, if the client then says `exact`, its counts are 6
and 0. The proof names no path and no type. -/
theorem below_exact {W : World} {budget : Nat} {c : Count} (h : counted belowS W budget = .ok c) (he : c.exact = true)
    (v : Bool) : c.low v = if v then 6 else 0 :=
  (counted_exact belowS h he v).1.trans (source_counts.2.1 v)
theorem sibling_exact {W : World} {budget : Nat} {c : Count} (h : counted siblingS W budget = .ok c) (he : c.exact = true)
    (v : Bool) : c.low v = if v then 2 else 1 :=
  (counted_exact siblingS h he v).1.trans (source_counts.2.2.1 v)

/-! ## Worlds that aren't the source's -/

/-- `oneS` has one unknown, `[0]`. The name `[7]` is left over from another query. -/
def stale : World := [([0], outer), ([7], two)]
def staleEmpty : World := [([0], outer), ([7], empty)]

/-- **Each of these worlds gives wrong numbers, and the client of step REP69 calls them exact.** In order: `y` left out below the
empty type (6 and 0 are right); an idle unknown of an empty type left out (0 and 0); a stale name with five values, and one with
none (5 and 1); the only unknown under a stale name; a wrong type for it. -/
theorem believed : believes belowS [([0], opt empty)] 60 = (true, 1, 0) ∧ believes idleS [([0], outer)] 60 = (true, 5, 1) ∧
    believes oneS stale 60 = (true, 25, 5) ∧ believes oneS staleEmpty 60 = (true, 0, 0) ∧
    believes oneS [([7], outer)] 60 = (true, 12, 6) ∧ believes oneS [([0], opt bitTy)] 60 = (true, 2, 1) := by decide +kernel

/-- **The check against the source refuses them**, and names the entry. -/
theorem refused : fault belowS [([0], opt empty)] 60 = some (.missing [1] outer) ∧
    fault idleS [([0], outer)] 60 = some (.missing [1] empty) ∧ fault oneS stale 60 = some (.extra [7] two) ∧
    fault oneS staleEmpty 60 = some (.extra [7] empty) ∧ fault oneS [([7], outer)] 60 = some (.missing [0] outer) ∧
    fault oneS [([0], opt bitTy)] 60 = some (.missing [0] outer) ∧
    fault oneS [([0], outer), ([0], outer)] 60 = some .order := by decide +kernel

/-- **By the theorem, at every budget**, although at two nodes nothing waits any more in the short world. So weight 0 hides
nothing. -/
theorem omission_found (budget : Nat) : (waiting [([0], opt empty)] belowS.term 2 = 0) ∧
    ∃ e ∈ world 0 [opt empty, outer], e ∉ [([0], opt empty)] ∧
      counted belowS [([0], opt empty)] budget = .error (.missing e.1 e.2) :=
  ⟨by decide +kernel, missing_refused belowS (e := ([1], outer)) (by decide) (by decide) budget⟩

/-- **A check of the term can't replace the source.** It walks through every arm, and finds the first omission. It accepts the
world without the idle unknown, and the one with a stale name, since each fits the term. -/
theorem term_only : fitsAll [([0], opt empty)] belowS.term [] = false ∧ fitsAll [([0], outer)] idleS.term [] = true ∧
    fitsAll stale oneS.term [] = true ∧ fitsAll staleEmpty oneS.term [] = true := by decide +kernel

/-- **And it refuses good terms.** In `againS` one arm uses a field that the matches around it exclude. The search never gets
there, and the evidence from the source covers it. -/
theorem again_whole : fitsAll (world 0 [outer]) againS.term [] = false ∧ Whole (world 0 [outer]) againS.term :=
  ⟨by decide +kernel, againS.whole⟩

/-! ## A cut before a malformed path -/

/-- `match x with | none => true | some _ => match y with | false => true | true => false`, as a bare term. The unknown `y` is of
type `outer`, so this match has the wrong arities. No `Src` has such a term. -/
def bent : Ref := caseOpt x .true (caseBit y .true .false)
/-- `x` has an empty type inside, or it has not. -/
def hollowed : World := [([0], opt empty), ([1], outer)]
def filled : World := [([0], outer), ([1], outer)]

/-- For a bare term: the raw cut flag, `exact`, whether every arm fits, the client's counts, and the right ones. -/
def answers (W : World) (t : Ref) : (Bool × Bool × Bool) × (Nat × Nat) × Nat × Nat :=
  let c := count W bit (run t) 0 60
  ((c.reply.flags.budgetCut, c.exact, fitsAll W t []), (c.low true, c.low false), valued W t true, valued W t false)

/-- **Three answers that don't follow from each other.** The first line is a good term. In the second the search is cut before the
malformed path: the count is exact and also right, but nothing vouches for the rest. In the third the path isn't cut off. The
client still says `exact`, and one of its numbers is wrong. -/
theorem three_answers : answers hollowed below = ((true, true, true), (6, 0), 6, 0) ∧
    answers hollowed bent = ((true, true, false), (6, 0), 6, 0) ∧
    answers filled bent = ((false, true, false), (11, 25), 11, 0) := by decide +kernel

/-- **The evidence for the whole traversal fails** for the malformed term, although each path up to the cut fits. -/
theorem bent_not_whole : ¬ Whole hollowed bent ∧ ∀ k, k ≤ 2 → ∀ D ∈ (round bent k).2, Linked hollowed D := by
  refine ⟨fun h => absurd (h 2 [(y, .ctor 1 0), (x, .ctor 1 1)] (by decide +kernel)) (by decide), fun k hk => ?_⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

/-- For a source it holds in every case, cut or not, exact or not. -/
theorem sibling_whole {W : World} {budget : Nat} {c : Count} (h : counted siblingS W budget = .ok c) : Whole W siblingS.term :=
  counted_whole siblingS h

/-! ## The cost where every type has values -/

/-- `n` unknown bits, all of them read. -/
def bits (n : Nat) : Ctx := List.replicate n bitTy
def readAll {Γ : Ctx} : List (Cleap.REP41.Var Γ bitTy) → Src Γ none
  | [] => .ret true
  | x :: l => onBit x (readAll l) (readAll l)
def names : (n : Nat) → List (Cleap.REP41.Var (bits n) bitTy)
  | 0 => []
  | n + 1 => .z :: (names n).map .s

/-- The nodes, the weighed paths, and the looks into them. -/
def cost {Γ : Ctx} (p : Src Γ none) (budget : Nat) : Nat × Nat × Nat :=
  let c := count (world 0 Γ) bit p.program 0 budget
  (c.reply.nodes, c.sizes, c.looks)

/-- **Nothing is saved**, and each node costs a weighing with a look for each unknown at least. The check of the world compares
names only once, before the search. -/
theorem overhead : cost oneS 60 = (5, 5, 10) ∧ cost (readAll (names 2)) 60 = (7, 7, 14) ∧
    cost (readAll (names 4)) 60 = (31, 31, 124) ∧ (searchAt (readAll (names 4)).program 0 60).nodes = 31 := by decide +kernel

/-- **By the theorem, at every budget**: the reply is the runtime's. -/
theorem no_gain {W : World} {budget : Nat} {c : Count} (h : counted (readAll (names 4)) W budget = .ok c) :
    c.reply = searchAt (readAll (names 4)).program 0 budget := by
  refine counted_full _ h ?_
  rw [(counted_ok _ h).1]; decide

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP77.Src.hands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.Src.hands
/-- info: 'Cleap.REP77.Src.whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.Src.whole
/-- info: 'Cleap.REP77.Src.typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.Src.typed
/-- info: 'Cleap.REP77.Src.lift_sem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.Src.lift_sem
/-- info: 'Cleap.REP77.Src.valued' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.Src.valued
/-- info: 'Cleap.REP77.audit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.audit_iff
/-- info: 'Cleap.REP77.missing_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.missing_refused
/-- info: 'Cleap.REP77.extra_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.extra_refused
/-- info: 'Cleap.REP77.counted_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.counted_raw
/-- info: 'Cleap.REP77.counted_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.counted_exact
/-- info: 'Cleap.REP77.counted_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.counted_whole
/-- info: 'Cleap.REP77.counted_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.counted_full
/-- info: 'Cleap.REP77.fitsAll_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP77.fitsAll_whole
/-- info: 'Cleap.Tests.REP77Client.below_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms below_exact
/-- info: 'Cleap.Tests.REP77Client.sibling_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sibling_exact
/-- info: 'Cleap.Tests.REP77Client.omission_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omission_found
/-- info: 'Cleap.Tests.REP77Client.again_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms again_whole
/-- info: 'Cleap.Tests.REP77Client.bent_not_whole' depends on axioms: [propext] -/
#guard_msgs in #print axioms bent_not_whole
/-- info: 'Cleap.Tests.REP77Client.sibling_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sibling_whole
/-- info: 'Cleap.Tests.REP77Client.no_gain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_gain

end Cleap.Tests.REP77Client
