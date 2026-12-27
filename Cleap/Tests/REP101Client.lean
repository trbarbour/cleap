import Cleap.Bridge.REP76Agree
import Cleap.Bridge.REP101Routes
import Cleap.Tests.REP101Queries

/-!
# Cleap.Tests.REP101Client: one query for both steps, and where they part (step REP101)

doc/TASK-LEAN-AFTER-976.md, "REP101"; `Cleap/Bridge/REP101Routes.lean`; doc/reports/REPORT-REP101.md. The queries are in
`Cleap/Tests/REP101Queries.lean`, and this module imports them.

1. `swapped`: a generated query in the common fragment whose labels the generator changes. Both counts, and one theorem for them.
2. **The controls**: reversed labels, worlds that aren't the text's, another last demand, and a result that nothing reads.
3. `inside`: a label of an unknown changes, so the text is outside. The missing constructor is a local `free`. With the unknowns
   declared in front by hand, in the generator's order, the same theorem applies.
-/

namespace Cleap.Tests.REP101Client

open Cleap.REP24 (occurrences)
open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)
open Cleap.REP41 (Var)
open Cleap.REP51 (bitTy)
open Cleap.REP67 (total started)
open Cleap.REP69 (count)
open Cleap.REP76 (Follows ofTm reads ways nodes isTest ensure_ref)
open Cleap.REP77 (Src world Fault)
open Cleap.REP85 (Late)
open Cleap.REP91 Cleap.REP101
open Cleap.Tests.REP101Queries
open KicsLean (ID DecisionMap Program searchAt)

/-! ## The generated programs -/

abbrev swappedS := textOf (source% swapped)
abbrev demandedS := textOf (source% demanded)
abbrev unreadS := textOf (source% unread)
abbrev insideS := textOf (source% inside)

theorem swapped_follows : LateFollows swapped.L swappedS := ⟨_, rfl, fun n s => by
  refine ((isTest swapped.M1.G) n _ _ _).trans ?_
  rw [ensure_ref, ensure_ref, Bool.L.toRef_ofRef, Bool.L.toRef_ofRef, isTest swapped.M2.G]; rfl⟩

theorem demanded_follows : LateFollows demanded.L demandedS := ⟨_, rfl, fun n s => by
  refine (ensure_ref _ n _).trans ?_
  rw [isTest demanded.M1.G, ensure_ref, ensure_ref, Bool.L.toRef_ofRef, Bool.L.toRef_ofRef, isTest demanded.M2.G]; rfl⟩

theorem unread_follows : LateFollows unread.L unreadS := ⟨_, rfl, fun n s => by
  refine ((isTest unread.M1.G) n _ _ _).trans ?_
  rw [ensure_ref, ensure_ref, Bool.L.toRef_ofRef, Bool.L.toRef_ofRef]; rfl⟩

theorem inside_follows : LateFollows inside.L insideS := ⟨_, rfl, fun n s => by
  refine ((isTest inside.M1.G) n _ _ _).trans ?_
  rw [isTest inside.M3.G, isTest inside.M2.G]; rfl⟩

/-- Step REP76's reader refuses all four, since the numbers aren't in the order of the text. -/
theorem refused_before : (ofTm (source% swapped)).isNone ∧ (ofTm (source% demanded)).isNone ∧ (ofTm (source% unread)).isNone ∧
    (ofTm (source% inside)).isNone := by decide

/-! ## Both steps for `swapped` -/

/-- Where the generator puts the labels 0, 1, … of the text. -/
def moved (o : Option (Raw 0)) : List Nat := o.elim [] fun r => (List.range r.given.size).map r.given.move.to
/-- The labels of the unknowns, in the order of the text. -/
def unknowns (o : Option (Raw 0)) : List Nat := o.elim [] fun r => r.given.label.draws.map Prod.fst

/-- **An actual change of labels in the common fragment**: 4 and 5 are exchanged. They belong to the equalities. The unknowns are
0 to 3. -/
theorem swapped_labels : (joined swappedS).isSome ∧ moved swappedS = [0, 1, 2, 3, 5, 4] ∧ unknowns swappedS = [0, 1, 2, 3] := by
  decide +kernel

/-- What the client says: `exact` with the counts of `true` and `false`, or why it refuses. -/
inductive Said
  | counted (exact : Bool) (yes no : Nat)
  | refused (e : Refusal)
  deriving DecidableEq

def said (q : Program _root_.Bool.L) (o : Option (Raw 0)) (W : Cleap.REP51.World) (n budget : Nat) : Said :=
  match countQuery q o W n budget with
  | .ok c => .counted c.exact (c.low true) (c.low false)
  | .error e => .refused e

def four : Cleap.REP51.World := world 0 (Cleap.REP91.bits 4)

/-- **By the theorem**: whatever list of unknowns is accepted, at every positive fuel and budget, an exact count is 6 and 2. -/
theorem swapped_exact {W : Cleap.REP51.World} {n budget : Nat} {c : Cleap.REP69.Count}
    (h : countQuery swapped.L swappedS W n budget = .ok c) (he : c.exact = true) (v : Bool) : c.low v = if v then 6 else 2 :=
  (lateQuery_exact swapped_follows rfl h he v).trans (by revert v; decide)

/-- **By the theorem**, step REP85's count for the same query, in the world of the generator's labels, is the same number. -/
theorem swapped_total {n budget : Nat} {c : Cleap.REP69.Count} (h : countQuery swapped.L swappedS four n budget = .ok c)
    (he : c.exact = true) {b : Nat} (hb : 31 ≤ b) (v : Bool) :
    total _root_.Bool.L.refIso ((swappedS.getD .free).given.lateWorld .top) (started swapped.L .root) (n + 1) b v = c.low v := by
  obtain ⟨r, e, hr⟩ := swapped_follows
  cases e
  exact lateQuery_total hr rfl h he hb v

/-- The runs give these numbers. Nothing above uses this. -/
theorem swapped_runs : said swapped.L swappedS four 0 60 = .counted true 6 2 ∧
    said demanded.L demandedS four 0 60 = .counted true 6 0 ∧
    (ways swappedS true, ways swappedS false) = (6, 2) ∧ (ways demandedS true, ways demandedS false) = (6, 0) := by decide +kernel

/-! ## The controls -/

/-- The names of the guards that a term meets, on the way `ks` through its choices. -/
def guards : List Nat → Ref → List ID
  | k :: ks, .choice _ _ alts => guards ks (alts k)
  | ks, .guard g _ x => g :: guards ks x
  | _, _ => []

/-- **Reversed labels.** With the labels in the order of the text the two equalities have each other's names. So the program
doesn't follow the text in step REP76's sense, which REP91 asks for. A probe can't tell, and the counts are right. -/
theorem reversed : ¬ Follows swapped.L swappedS ∧ ∀ n, Alike (refer swapped.L n .root)
    ((swappedS.getD .free).given.run n .root) := by
  constructor
  · intro ⟨r, e, h⟩
    cases e
    have := congrArg (guards [1]) (h 1 .root)
    revert this; decide +kernel
  · intro n
    obtain ⟨r, e, h⟩ := swapped_follows
    cases e
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp swapped_labels.1
    have := (late_guards .top n _ (fun x => x.elim0) 0 hq).alike
    rw [show (fun x : Fin 0 => KicsLean.Bool.L.hole (x.elim0 : ID)) = Cleap.REP31.nobody from funext fun x => x.elim0] at this
    exact fun D => (congrArg (KicsLean.Bool.L.probe D) (h n .root)).trans (this D)

/-- **Worlds that aren't the text's** are refused: an unknown left out, the name of an equality, and another order. -/
theorem wrong_world : said swapped.L swappedS (world 0 (Cleap.REP91.bits 3)) 0 60 = .refused (.world (.missing [3] bitTy)) ∧
    said swapped.L swappedS (four ++ [([4], bitTy)]) 0 60 = .refused (.world (.extra [4] bitTy)) ∧
    said swapped.L swappedS four.reverse 0 60 = .refused (.world .order) := by decide +kernel

/-- **A wrong last demand.** The query that asks for `true` only, with the text of the one that asks for a bit. The client
accepts it, since it doesn't compare the program with the text, and `false` is counted 0 times instead of 2. No proof of
agreement exists, so the theorem never applies. -/
theorem wrong_demand : said demanded.L swappedS four 0 60 = .counted true 6 0 ∧ ¬ LateFollows demanded.L swappedS := by
  refine ⟨by decide +kernel, fun ⟨r, e, h⟩ => ?_⟩
  cases e
  have := congrArg (fun t => (searchAt (fun _ _ => t) 0 60).answers.map bit) (h 1 .root)
  revert this; decide +kernel

/-- **A result that nothing reads.** The reader's check fails, and the text has no typed text. The agreement holds all the same,
so agreement can't replace the check. An answer that is an unknown reads as `false`: 4 and 4, called exact, instead of 6 and 2. -/
theorem unread_result : reads unreadS = false ∧ said unread.L unreadS four 0 60 = .refused .text ∧ LateFollows unread.L unreadS ∧
    (let c := count four bit (refer unread.L) 1 60;
      ((c.exact, c.low true, c.low false), ways unreadS true, ways unreadS false)) = ((true, 4, 4), 6, 2) :=
  ⟨by decide, by decide +kernel, unread_follows, by decide +kernel⟩

/-! ## A label of an unknown that changes -/

/-- **The generator exchanges the labels of `y` and `z`**, and the text has no typed text. By `draws_stay` this is so whenever a
label of an unknown moves. -/
theorem inside_labels : moved insideS = [0, 2, 1] ∧ unknowns insideS = [0, 1, 2] ∧ joined insideS = none ∧
    reads insideS = true := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide⟩
  cases h : joined insideS with
  | none => rfl
  | some q =>
    obtain ⟨r, e, h⟩ := joined_some h
    cases e
    exact absurd (draws_stay h (1, 2) (by decide +kernel)) (by decide +kernel)

/-- `match x with | true => (match y with | true => true | false => false) | false => (match z with | _ => true)`, where the
unknowns are declared in front. `y` and `z` are given by their places. -/
def hoisted (y z : Var (Cleap.REP91.bits 3) bitTy) : Typed :=
  ⟨3, onBit .z (onBit y (.ret true) (.ret false)) (onBit z (.ret true) (.ret true))⟩

/-- **The generator's order**: `x`, `z`, `y`. -/
def late : Typed := hoisted (.s (.s .z)) (.s .z)
/-- The order of the text: `x`, `y`, `z`. -/
def early : Typed := hoisted (.s .z) (.s (.s .z))

/-- **By hand the join works.** With the unknowns in front, in the generator's order, a probe can't tell the typed text from the
generated query. -/
theorem inside_alike (n : Nat) : Alike (refer inside.L (n + 1) .root) late.2.term := by
  obtain ⟨r, e, h⟩ := inside_follows
  cases e
  refine fun D => (congrArg (KicsLean.Bool.L.probe D) (h (n + 1) .root)).trans ?_
  revert D
  refine Alike.choice fun k => ?_
  match k with
  | 0 | 1 =>
    cases n <;> exact Alike.choice fun
      | 0 => fun _ => rfl
      | 1 => fun _ => rfl
      | _ + 2 => fun _ => rfl
  | _ + 2 => exact fun _ => rfl

/-- **So the count is right**, at every positive fuel and budget: 6 and 2, as in the text of the query. -/
theorem inside_exact (n budget : Nat)
    (he : (count (world 0 (Cleap.REP91.bits 3)) bit (refer inside.L) (n + 1) budget).exact = true) (v : Bool) :
    (count (world 0 (Cleap.REP91.bits 3)) bit (refer inside.L) (n + 1) budget).low v = ways insideS v :=
  (typed_exact (p := late) (inside_alike n) he v).trans (by revert v; decide +kernel)

/-- What an observer sees who keeps the names. -/
def trace (P : Program Ref) : List DecisionMap := (searchAt P 1 60).answers.map (·.map)

/-- **In the order of the text** the names are wrong. The answers have other maps, and a probe can tell. The numbers don't show
it: the three unknowns have the same type, so the world is the same list. -/
theorem inside_reversed : trace (refer inside.L) = trace late.2.program ∧ trace (refer inside.L) ≠ trace early.2.program ∧
    ¬ Alike (refer inside.L 1 .root) early.2.term ∧ ∀ v, early.2.ways v = late.2.ways v := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_, by decide +kernel⟩
  have e : trace (refer inside.L) = trace early.2.program := by
    unfold trace searchAt; rw [h.bfs]; rfl
  revert e; decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP101.late_alike' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms late_alike
/-- info: 'Cleap.REP101.draws_stay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms draws_stay
/-- info: 'Cleap.REP101.lateQuery_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lateQuery_total
/-- info: 'Cleap.Tests.REP101Client.swapped_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swapped_exact
/-- info: 'Cleap.Tests.REP101Client.inside_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inside_exact

end Cleap.Tests.REP101Client
