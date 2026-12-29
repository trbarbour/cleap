import Cleap.Bridge.REP166Read
import Cleap.Tests.REP156Client
import Cleap.Tests.REP166Queries

/-!
# Cleap.Tests.REP166Client: texts read from the definitions, and the proofs that go with them (step REP166)

doc/TASK-LEAN-AFTER-1379.md, "REP166"; `Cleap/Bridge/REP166Read.lean`; doc/reports/REPORT-REP166.md.

1. **The seven programs of step REP156**: the reader finds the texts that were written by hand, and the proofs.
2. **More queries**: reversed equalities, incompatible bindings, known bits, names, pairs that are built or opened twice.
3. **Counts** by plain functions that don't know the texts, against the paths of the texts.
4. **Fuels and budgets.**
5. The controls: the text of another query, and definitions outside the fragment.
-/

namespace Cleap.Tests.REP166Client

open Cleap.REP51 (size bitTy)
open Cleap.REP59 (mass)
open Cleap.REP77 (world)
open Cleap.REP144 (depth failures)
open Cleap.REP156 Cleap.REP166
open Cleap.Tests.REP156Client (twiceQ openedQ conflictQ exchangedQ chainQ v0 v1 v2 alike says)
open Cleap.Tests.REP144Queries Cleap.Tests.REP156Queries Cleap.Tests.REP166Queries

/-! ## The seven programs of step REP156 -/

/-- **The reader finds each text that step REP156 wrote by hand.** -/
theorem same_texts : pairs% twice = twiceQ ∧ pairs% opened = openedQ ∧ pairs% conflict = conflictQ [] ∧
    pairs% exchanged = exchangedQ ∧ pairs% wide = conflictQ (List.replicate 8 pairTy) ∧ pairs% clash = chainQ false ∧
    pairs% live = chainQ true := 
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **And it proves that the programs follow them.** -/
theorem twice_follows : Follows twice.L (pairs% twice) := pair_agreement% twice
theorem opened_follows : Follows opened.L (pairs% opened) := pair_agreement% opened
theorem conflict_follows : Follows conflict.L (pairs% conflict) := pair_agreement% conflict
theorem exchanged_follows : Follows exchanged.L (pairs% exchanged) := pair_agreement% exchanged
theorem wide_follows : Follows wide.L (pairs% wide) := pair_agreement% wide
theorem clash_follows : Follows clash.L (pairs% clash) := pair_agreement% clash
theorem live_follows : Follows live.L (pairs% live) := pair_agreement% live

/-! ## More queries -/

theorem reversed_follows : Follows reversed.L (pairs% reversed) := pair_agreement% reversed
theorem incompatible_follows : Follows incompatible.L (pairs% incompatible) := pair_agreement% incompatible
theorem seen_follows : Follows seen.L (pairs% seen) := pair_agreement% seen
theorem named_follows : Follows named.L (pairs% named) := pair_agreement% named
theorem unread_follows : Follows unread.L (pairs% unread) := pair_agreement% unread
theorem built_follows : Follows built.L (pairs% built) := pair_agreement% built

/-- **Both directions of an equality of places are kept**, and a known bit goes to the right. -/
theorem reversed_text : pairs% reversed =
    .is (.fst v1) true (.same (.snd v1) (.fst v1) (.same (.bit v0) (.snd v1) (.test (.bit v0) (.ret true) (.ret false)))) := rfl

/-- **Labels that leave nothing in the text.** In the branch for `false` two equalities can't be reached, and in the other one
two are about known bits or lie in a branch that isn't taken. The text passes over 3 labels, and then over 1. -/
theorem seen_text : pairs% seen =
    .test (.bit v0) (skip v0 3 (.same (.bit v2) (.bit v1) (skip v0 1 (.is (.bit v1) true (.ret true))))) .fail := rfl

/-! ## Counts by plain functions -/

/-- What the queries say, as functions of their unknowns. They are written from the definitions, without a text or a program. -/
def when (c : Bool) (v : Option Bool) : Option Bool := if c then v else none
def twiceF (p : Bool × Bool) : Option Bool := if p.1 then when p.2 (some true) else when (p.1 == p.2) (some false)
def openedF (p : Bool × Bool) : Option Bool := when (p.1 == p.2) (some p.1)
def conflictF (c : Bool) (p : Bool × Bool) : Option Bool := if c then some p.2 else when (p.1 == p.2 && p.1 && !p.2) (some true)
def chainF (last c : Bool) (p q r : Bool × Bool) : Option Bool :=
  if c then some p.2 else when (p.1 == q.1 && q.1 == r.1 && p.1 && r.1 == last) (some true)
def reversedF (x : Bool) (p : Bool × Bool) : Option Bool := when (true == p.1 && p.2 == p.1 && x == p.2) (some x)
def incompatibleF (c : Bool) (p : Bool × Bool) : Option Bool :=
  if c then when (p.1 && !p.1) (some true) else when p.2 (some false)
def seenF (x y z : Bool) : Option Bool :=
  if x then when (z == y) (if x then when (y == x) (some true) else when (y == z) (some false)) else when (x && y == z) (some true)
def namedF (p q : Bool × Bool) : Option Bool := when (p.1 == q.2 && q.1 == p.1 && q.1 == q.2) (some q.2)
def builtF (p : Bool × Bool) (x : Bool) : Option Bool :=
  if p.1 then when (p.1 == p.2 && p.1 && x) (some true) else if x then none else when (p.1 == p.2) (some x)

def unreadF (x : Bool) (p q : Bool × Bool) : Option Bool := when (p.1 == x && q.2 == x) (some x)

abbrev bits : List Bool := [false, true]
abbrev duos : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- How many answers there are, and how many are `true`, `false` and none. -/
def tally (l : List (Option Bool)) : Nat × Nat × Nat × Nat :=
  (l.length, l.count (some true), l.count (some false), l.count none)

/-- The assignments, the ways to `true` and `false`, and **the failures by the paths** of a text. -/
def paths {Γ : REP77.Ctx} (b : Query Γ) : Nat × Nat × Nat × Nat :=
  (size (world 0 Γ) [], b.src.ways true, b.src.ways false, mass (world 0 Γ) (failures b.src))

/-- **The counts agree for the programs of step REP156**, listed assignment by assignment. `twice` has two unknowns that nobody
reads, with 8 values together. -/
theorem old_counts :
    paths (pairs% twice) = tally ((List.range 8).flatMap fun _ => duos.map twiceF) ∧
    paths (pairs% opened) = tally (duos.map openedF) ∧
    paths (pairs% conflict) = tally (bits.flatMap fun c => duos.map (conflictF c)) ∧
    paths (pairs% exchanged) = tally (bits.flatMap fun c => duos.map (conflictF c)) ∧
    paths (pairs% clash) = tally (bits.flatMap fun c => duos.flatMap fun p => duos.flatMap fun q => duos.map (chainF false c p q)) ∧
    paths (pairs% live) = tally (bits.flatMap fun c => duos.flatMap fun p => duos.flatMap fun q => duos.map (chainF true c p q)) := by
  decide +kernel

/-- **And for the others.** -/
theorem new_counts :
    paths (pairs% reversed) = tally (bits.flatMap fun x => duos.map (reversedF x)) ∧
    paths (pairs% incompatible) = tally (bits.flatMap fun c => duos.map (incompatibleF c)) ∧
    paths (pairs% seen) = tally (bits.flatMap fun x => bits.flatMap fun y => bits.map (seenF x y)) ∧
    paths (pairs% named) = tally (duos.flatMap fun p => duos.map (namedF p)) ∧
    paths (pairs% built) = tally (duos.flatMap fun p => bits.map (builtF p)) ∧
    paths (pairs% unread) = tally (bits.flatMap fun x => duos.flatMap fun p => duos.flatMap fun q => duos.map fun _ => unreadF x p q) := by
  decide +kernel

/-- The numbers themselves. No failure is lost, and `incompatible` has no way to `true`. -/
theorem new_numbers : paths (pairs% reversed) = (8, 1, 0, 7) ∧ paths (pairs% incompatible) = (8, 0, 2, 6) ∧
    paths (pairs% seen) = (8, 1, 0, 7) ∧ paths (pairs% named) = (16, 2, 2, 12) ∧ paths (pairs% built) = (8, 1, 1, 6) ∧
    paths (pairs% unread) = (128, 16, 16, 96) := by
  decide +kernel

/-! ## Fuels and budgets -/

/-- **The two fuels.** The generator's cuts every match at 0 and nothing from 1 on. That of the text cuts nothing from its depth on,
and then both agree on all 8 assignments of `built` and all 16 of `named`. At fuel 0 half of `named` agrees, since it fails before
the first match. -/
theorem fuel_rows : depth (pairs% built).src = 6 ∧ depth (pairs% named).src = 5 ∧
    [0, 1, 2].map (fun n => [0, 5, 6, 7].map (alike built_follows n)) = [[8, 4, 0, 0], [0, 4, 8, 8], [0, 4, 8, 8]] ∧
    [0, 1, 2].map (fun n => [0, 4, 5, 6].map (alike named_follows n)) = [[8, 12, 8, 8], [0, 12, 16, 16], [0, 12, 16, 16]] := by
  decide +kernel

/-- **A cut match** at fuel 0, and none at fuel 1. Then **a spent budget** at fuel 1: 5, 6 and 7 nodes. The 12 failures are taken off
in each row. -/
theorem budget_rows : [0, 1].map (says named_follows · 200) =
      [⟨true, false, (0, 4), (0, 4), false⟩, ⟨false, false, (2, 2), (2, 2), true⟩] ∧
    [5, 6, 7].map (says named_follows 1 ·) =
      [⟨false, true, (0, 4), (0, 4), false⟩, ⟨false, true, (0, 2), (2, 4), false⟩,
        ⟨false, false, (2, 2), (2, 2), true⟩] := by decide +kernel

/-! ## The controls -/

/-- error: pair_agreement%: the text has an equality with `true` here, with the label 2:
  Query.is (Place.fst REP41.Var.z.s) true
    (Query.same (Place.fst REP41.Var.z.s) (Place.snd REP41.Var.z.s)
      (Query.is (Place.snd REP41.Var.z.s) false (Query.ret true)))
and the generated program has
  KicsLean.ensure.L n✝
    (Bool.L.ofRef
        (KicsLean.unify (Supply.site 2 s✝) (KicsLean.NonDet.hole (Supply.idAt 1 s✝)).fstO
          (KicsLean.NonDet.hole (Supply.idAt 1 s✝)).sndO)).toRef
    (KicsLean.ensure.L n✝
      (Bool.L.ofRef
          (KicsLean.unify (Supply.site 3 s✝) (KicsLean.NonDet.hole (Supply.idAt 1 s✝)).fstO Bool.L.true)).toRef
      (KicsLean.ensure.L n✝
        (Bool.L.ofRef
            (KicsLean.unify (Supply.site 4 s✝) (KicsLean.NonDet.hole (Supply.idAt 1 s✝)).sndO Bool.L.false)).toRef
        Bool.L.true)) -/
#guard_msgs in example := pair_agreement% conflict for exchanged
/-- error: pair_agreement%: the text has an equality with `true` here, with the label 7:
  Query.is (Place.fst REP41.Var.z.s.s.s) true (Query.ret true)
and the generated program has
  KicsLean.ensure.L n✝
    (Bool.L.ofRef (KicsLean.unify (Supply.site 7 s✝) (KicsLean.NonDet.hole (Supply.idAt 3 s✝)).fstO Bool.L.false)).toRef
    Bool.L.true -/
#guard_msgs in example := pair_agreement% clash for live
/-- error: pair_agreement%: `Cleap.Tests.REP166Queries.joined.M1.L` is a match on a pair joined with the match on a bit right below it. It needs fuel 2, and in the text any match needs only fuel 1, so the program doesn't follow the text -/
#guard_msgs in example := pair_agreement% joined

/-- What the first alternatives of a program lead to. -/
def isCut : KicsLean.Bool.L → Bool
  | .cut => true
  | .choice _ _ alts => isCut (alts 0)
  | _ => false

/-- **A joined match doesn't follow the text**, although the text is right about the values. At fuel 1 the program is cut where the
text has an answer. At fuel 2 it isn't. -/
theorem joined_refused : ¬ Follows joined.L (pairs% joined) := fun h => by
  have := congrArg isCut (h 1 KicsLean.Supply.root)
  exact absurd this (by decide +kernel)
theorem joined_fuels : [1, 2].map (fun n => isCut (joined.L n KicsLean.Supply.root).toRef) = [true, false] := by decide +kernel

/-- error: pairs%: the answer is an unknown bit, and not `true` or `false`:
  p.snd -/
#guard_msgs in example := pairs% openAnswer
/-- error: pairs%: the answer is a choice `<|>`, which is not in the fragment:
  Logic.choice 22 true fun x => false -/
#guard_msgs in example := pairs% choosing
/-- error: pairs%: the value of `y` is an unknown that isn't drawn at the start, which is not in the fragment:
  Logic.free -/
#guard_msgs in example := pairs% late
/-- error: pairs%: what is matched on is a use of `Cleap.Tests.REP166Queries.flip`, which is not in the fragment:
  LogicSkel.Cleap.Tests.REP166Queries.flip x -/
#guard_msgs in example := pairs% calling
/-- error: pairs%: `Cleap.Tests.REP166Queries.flip` has parameters -/
#guard_msgs in example := pairs% flip
/-- error: pairs%: the unknown `_o` is neither a bit nor a pair of bits, its type is
  Bool × Bool × Bool -/
#guard_msgs in example := pairs% other
/-- error: pairs%: an equality of two known bits takes a label, and there is no unknown bit whose equality could take it in the text -/
#guard_msgs in example := pairs% noBit
/-- error: pairs%: `nothing` is not a `@[logic]` definition -/
#guard_msgs in example := pairs% nothing

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP166Client.same_texts' does not depend on any axioms -/
#guard_msgs in #print axioms same_texts
/-- info: 'Cleap.Tests.REP166Client.wide_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wide_follows
/-- info: 'Cleap.Tests.REP166Client.seen_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seen_follows
/-- info: 'Cleap.Tests.REP166Client.built_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms built_follows
/-- info: 'Cleap.Tests.REP166Client.new_counts' does not depend on any axioms -/
#guard_msgs in #print axioms new_counts
/-- info: 'Cleap.Tests.REP166Client.budget_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms budget_rows

end Cleap.Tests.REP166Client
