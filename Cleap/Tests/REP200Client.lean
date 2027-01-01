import Cleap.Bridge.REP200Read
import Cleap.Tests.REP190Client
import Cleap.Tests.REP167Client
import Cleap.Tests.REP200Queries

/-!
# Cleap.Tests.REP200Client: texts with two fuels, read from definitions (step REP200)

doc/TASK-LEAN-AFTER-1570.md, "REP200"; `Cleap/Bridge/REP200Read.lean`; doc/reports/REPORT-REP200.md.

1. **`callingDeep`**: the reader gives step REP190's text, which was written by hand, and the proof for it.
2. **Pairs** that are there, also in a pair, and a called definition with a `let` in front of its match.
3. The definitions of steps REP157 and REP167 have their older texts.
4. **One fuel short**, for bits that are there and unknown ones. An unknown pair takes one unit more, and has no text here.
5. What is refused, and that nothing stays behind.
-/

namespace Cleap.Tests.REP200Client

open Cleap.REP190
open Cleap.Tests.REP157Queries Cleap.Tests.REP167Queries Cleap.Tests.REP178Queries Cleap.Tests.REP200Queries
open Cleap.Tests.REP190Client (deepT world)
open Cleap.REP76 (Own)
open KicsLean (ID Supply Valuation Sem)

/-! ## The caller of step REP190 -/

/-- **The text written by hand is the one that the reader gives.** -/
theorem deep_read : (fuels% callingDeep) = deepT := rfl

/-- **And the proof needs no hand either**: at every fuel and place, for all trees as inputs. -/
theorem deep_follows : Follows (m := 1) (fun n s x e => callingDeep.L n s x (e 0)) (fuels% callingDeep) := fuels_agreement% callingDeep

/-! ## Pairs -/

theorem pairDeep_follows : Follows (m := 1) (fun n s x e => pairDeep.L n s x (e 0)) (fuels% pairDeep) := fuels_agreement% pairDeep
theorem pairLead_follows : Follows (m := 1) (fun n s x e => pairLead.L n s x (e 0)) (fuels% pairLead) := fuels_agreement% pairLead
theorem pairThree_follows : Follows (m := 2) (fun n s x e => pairThree.L n s (e 0) x (e 1)) (fuels% pairThree) :=
  fuels_agreement% pairThree

/-- **Opening a pair that is there leaves nothing in the text.** So `pairDeep` has the text of `callingDeep`. -/
theorem pair_same : (fuels% pairDeep) = (fuels% callingDeep) := rfl

/-- A `let` in front of the called match: it begins with all the fuel, and its branches end there. -/
theorem lead_text : (fuels% pairLead) = { base := .var 0, step := .bind .free (.post (.var 0) (.bind (.self rfl fun _ => 1)
    (.inside (.enter (.test (.var 2) (.test (.var 0) (.leave (.lit true)) (.leave (.lit false))) (.leave (.lit false))))))) } := rfl

/-- The fuel that the matches of a step take, for the joined match and for its caller. Nothing is taken from a caller here. -/
theorem lead_costs : [(fuels% pairDeep).step.costs, (fuels% pairLead).step.costs, (fuels% pairThree).step.costs, (fuels% pairThree).base.costs] =
    [(2, 0), (2, 0), (1, 0), (2, 0)] := by decide +kernel

/-! ## Older texts -/

/-- **What step REP167 reads has its older text**, with each match on its own. -/
theorem older : (fuels% walk) = .old (recursion% walk) ∧ (fuels% both) = .old (recursion% both) ∧ (fuels% gated) = .old (recursion% gated) ∧
    (fuels% swap) = .old (recursion% swap) ∧ (fuels% feed) = .old (recursion% feed) ∧ (fuels% alone) = .old (recursion% alone) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem swap_follows : Follows (m := 2) (fun n s x e => swap.L n s (e 0) x (e 1)) (fuels% swap) := fuels_agreement% swap
theorem feed_follows : Follows (m := 1) (fun n s x e => feed.L n s x (e 0)) (fuels% feed) := fuels_agreement% feed
theorem alone_follows : Follows (m := 0) (fun n s x _ => alone.L n s x) (fuels% alone) := fuels_agreement% alone

/-- `recursion_agreement%` refuses `calling`, whose called definition is a joined match. -/
theorem calling_follows : Follows (m := 1) (fun n s x e => calling.L n s x (e 0)) (fuels% calling) := fuels_agreement% calling

/-! ## One fuel short -/

/-- What a program says at the fuels 0 to 5, for the number `d`, there or unknown, and the bit `b`. All bits are `true`. -/
def row (q : REP157.Gen 1) (d : Nat) (open' : Bool) (b : Own) : List (Sem Bool) := (List.range 6).map fun n =>
  KicsLean.Bool.L.sem (world d) (q n Supply.root (if open' then .hole (.prog [8]) else REP157.numeral d) fun _ => b).toRef

/-- How many of the fuels are too small. -/
def short (l : List (Sem Bool)) : Nat := (l.takeWhile (· == .cut)).length

abbrev deepL : REP157.Gen 1 := fun n s x e => pairDeep.L n s x (e 0)
abbrev leadL : REP157.Gen 1 := fun n s x e => pairLead.L n s x (e 0)

/-- **With unknown components each program is cut below the fuel of its text, and right from there on**: 2 for a number that is there,
and for the unknown numbers 1 and 2 the fuels 3 and 4. -/
theorem one_short : [deepL, leadL].map (fun q => [short (row q 1 false (.hole (.prog [7]))), short (row q 1 true (.hole (.prog [7]))),
      short (row q 2 true (.hole (.prog [7])))]) = [[2, 3, 4], [2, 3, 4]] ∧
    [fuels% pairDeep, fuels% pairLead].map (fun r => [r.there 1, r.found 1, r.found 2]) = [[2, 3, 4], [2, 3, 4]] ∧
    row deepL 1 false (.hole (.prog [7])) = [.cut, .cut, .value true, .value true, .value true, .value true] := by decide +kernel

/-- **What the program says of an unknown number**, for every fuel, place and assignment. -/
theorem unknown {σ : Valuation} (hσ : KicsLean.Coherent σ) {i : ID} {d : Nat} (hd : KicsLean.N.L.decode (σ i) = some d) (n : Nat)
    (s : Supply) (b : Own) {v : Option Bool} (hb : KicsLean.Bool.L.sem σ b.toRef = .ofOption v) :
    REP157.Says ((fuels% pairDeep).found d ≤ n) (KicsLean.Bool.L.sem σ (pairDeep.L n s (.hole i) b).toRef)
      ((fuels% pairDeep).mean (REP157.drawn σ) d s fun _ => v) :=
  pairDeep_follows.unknown hσ hd n s (e := fun _ => b) fun _ => hb

/-- **An unknown pair is another thing.** `branch` needs three units for it, and two for a pair of unknown bits. A text of step REP190 has no place
for the third one. So the reader refuses `pairUnknown`. -/
theorem unknown_pair :
    (List.range 5).map (fun n => KicsLean.Bool.L.sem (REP37.val fun p => if p = [7] then .app 0 [.app 1 [], .app 1 []] else .app 1 [])
      (branch.L n (.hole (.prog [7]))).toRef) = [.cut, .cut, .cut, .value true, .value true] ∧
    (List.range 5).map (fun n => KicsLean.Bool.L.sem (REP37.val fun _ => .app 1 [])
      (branch.L n (.mk (.hole (.prog [7])) (.hole (.prog [8])))).toRef) = [.cut, .cut, .value true, .value true, .value true] := by
  decide +kernel

/-! ## What is refused -/

/-- error: fuels_agreement%: the text has the call of the definition itself here, with the label 1:
  Text.self ⋯ fun x => 1
and the generated program has
  e 0 -/
#guard_msgs in example := fuels_agreement% pairDeep for pairSwapped
/-- error: fuels_agreement%: the text has the joined match of `Cleap.Tests.REP178Queries.leadBranch` here, with the label 2:
  ((Text.var 2).test ((Text.var 0).test (Text.lit true).leave (Text.lit false).leave)
        (Text.lit false).leave).enter.inside
and the generated program has
  branch.L n (Prod.L.mk (e 0) x) -/
#guard_msgs in example := fuels_agreement% pairDeep for pairLead
/-- error: fuels_agreement%: the text has the joined match of `Cleap.Tests.REP167Queries.direct` here, with the label 2:
  ((Text.var 2).test (Text.var 0) (Text.lit false)).inside
and the generated program has
  deep.L n (e 0) x -/
#guard_msgs in example := fuels_agreement% callingDeep for calling
/-- error: fuels_agreement%: `Cleap.Tests.REP200Queries.pairDeep` has 1 bits as arguments, and `Cleap.Tests.REP200Queries.pairThree` has 2 -/
#guard_msgs in example := fuels_agreement% pairDeep for pairThree
/-- error: fuels%: the name `p` isn't a bit, its type is
  Bool × Bool -/
#guard_msgs in example := fuels% pairUnknown
/-- error: fuels%: an argument that is neither a bit nor a pair written as `(a, b)`:
  Logic.free -/
#guard_msgs in example := fuels% pairDrawn
/-- error: joined%: a use of `Cleap.Tests.REP178Queries.deep` is not in the fragment:
  LogicSkel.Cleap.Tests.REP178Queries.deep d c -/
#guard_msgs in example := fuels% callsOther
/-- error: joined%: the parameter `n` isn't made of bits and pairs:
  Std.N -/
#guard_msgs in example := fuels% callsNumber
/-- error: fuels%: an equality `=:=` is not in the fragment:
  Logic.unify x b -/
#guard_msgs in example := fuels% equal
/-- error: fuels%: a use of `Cleap.Tests.REP167Queries.alone` is not in the fragment:
  LogicSkel.Cleap.Tests.REP167Queries.alone k -/
#guard_msgs in example := fuels% nested
/-- error: fuels%: `nothing` is not a `@[logic]` definition -/
#guard_msgs in example := fuels% nothing
/-- error: fuels_agreement%: `Cleap.Tests.REP167Queries.quiet` has no draw, so its program takes no place for labels. There is no rule for that -/
#guard_msgs in example := fuels_agreement% quiet

/-- **The components matter**: the program of `pairSwapped` isn't the text of `pairDeep`. For the number 2, let the second draw be `false`, so the
inner call fails. With `b = false` the text says `false`, since it reads `b` first. The program reads the inner call first, and fails. -/
theorem swapped_fails : ¬ Follows (m := 1) (fun n s x e => pairSwapped.L n s x (e 0)) (fuels% pairDeep) := by
  intro h
  have := congrArg (KicsLean.Bool.L.sem (REP37.val fun p => if p.length = 1 then .app 1 [] else .app 0 []))
    (h 2 Supply.root (.succ (.succ .zero)) fun _ => .false)
  exact absurd this (by decide +kernel)

open Lean in
/-- **A refusal leaves nothing behind.** The declarations of this file are counted before and after each one, also where the prover stops in the
middle. -/
elab "nothing_stays" : command => Elab.Command.liftTermElabM do
  let count := return (← getEnv).constants.map₂.toList.length
  let before ← count
  let tries : List (Elab.Term.TermElabM Expr) := [
    Cleap.REP200.agreement `Cleap.Tests.REP200Queries.pairDeep `Cleap.Tests.REP200Queries.pairSwapped,
    Cleap.REP200.agreement `Cleap.Tests.REP200Queries.pairDeep `Cleap.Tests.REP200Queries.pairLead,
    Cleap.REP200.agreement `Cleap.Tests.REP178Queries.callingDeep `Cleap.Tests.REP167Queries.calling,
    Cleap.REP200.agreement `Cleap.Tests.REP200Queries.pairUnknown `Cleap.Tests.REP200Queries.pairUnknown,
    Cleap.REP200.agreement `Cleap.Tests.REP200Queries.callsOther `Cleap.Tests.REP200Queries.callsOther]
  for t in tries do
    let failed ← try discard t; pure false catch _ => pure true
    unless failed && (← count) == before do throwError "something stayed"
  logInfo m!"{tries.length} refused, nothing stays"

/-- info: 5 refused, nothing stays -/
#guard_msgs in nothing_stays

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP190.Text.placed_run' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Text.placed_run
/-- info: 'Cleap.REP190.Writes.fused' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Writes.fused
/-- info: 'Cleap.Tests.REP200Client.deep_read' depends on axioms: [propext] -/
#guard_msgs in #print axioms deep_read
/-- info: 'Cleap.Tests.REP200Client.deep_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deep_follows
/-- info: 'Cleap.Tests.REP200Client.pairThree_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairThree_follows
/-- info: 'Cleap.Tests.REP200Client.one_short' depends on axioms: [propext] -/
#guard_msgs in #print axioms one_short
/-- info: 'Cleap.Tests.REP200Client.unknown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unknown
/-- info: 'Cleap.Tests.REP200Client.swapped_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms swapped_fails

end Cleap.Tests.REP200Client
