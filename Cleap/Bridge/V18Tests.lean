import Cleap.Bridge.AuditAll
import Cleap.Bridge.V10Tests
import Cleap.Bridge.V18KeyForge

/-!
# Cleap.Bridge.V18Tests: a validator guided by the emitted record (step V18)

doc/TASK-V18.md. The validator (`Cleap.Meta.PairGen.validateBody`, the pure half
`Cleap.Bridge.Regions.validate`, proved sound: E1) reads a unit's body before inlining and matches
each occurrence once against the lifter's record (R1).

* **T1**: R3's four refusals, by the validator alone: `mutTwo`, `mutConst`, a digit alias
  (`mutDigit`) and a swapped receiver (`mutSwap`, and a swapped callee `mutCallee`, here), each
  against the record of the shape it imitates; the intended bodies against their own records are
  accepted.
* **T2**: every supported lift in this environment, validator against the production checks; the
  disagreements pinned per module (`#record_parallel M`); `#record_parallel_rest` fails on a
  disagreement in any module without a pin here.
* **T3**: a stale record (its recorded hash is not the current body's): refused on consumption.
* **T4**: two modules that each write a record under one declaration name (`V18KeyBase`,
  `V18KeyForge`), imported together: refused, the modules named in a fixed order; a failure
  injected after the lifter's work leaves no key, and the retry writes one.
* **E2, T5**: the emitter's standalone lambdas, tied to the body on consumption and walked
  independently; a closure's captured datum apart from its supply.
* **T6**: V17's results, unchanged (restated here).
-/

namespace Cleap.Bridge.V18Tests

open Lean Meta Elab Command
open Cleap.Bridge.Regions
open Cleap.Meta.PairGen (Verdict validateBody validateDecl productionVerdict findRecordIn recordOfRun
  bodyDeclOf)
open Cleap.Bridge.V10Tests
open KicsLean (Supply)
open Cleap.Std (N)

/-! ## T1: R3's four refusals, by the validator alone -/

/-- The record of unit `u`, from the lifter's records, by its key. -/
def recordOf (u : Name) : MetaM Record := do
  let D := bodyDeclOf (← getEnv) u
  match ← Cleap.Meta.PairGen.findRecord D with
  | .error v => throwError m!"no record for `{u}`: {repr v}"
  | .ok (k, rec) =>
    match recordOfRun k.unit rec with
    | .ok r => return r
    | .error c => throwError m!"no record for `{u}`: {c.text}"

open KicsLean.NonDet in
/-- **A swapped receiver**: `addC`'s level with its two sub-supplies exchanged, the allocation at
`site 0 s` and the recursive call at `site 1 s`. The same uses, at exchanged places. -/
def mutSwap.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' => Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => (mutSwap.G k lvl (Cleap.Supply.site 1 s) y x').succ)
      fun _ => N.L.zero
  | .choice i ars alts => choice i ars fun j => mutSwap.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutSwap.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A swapped callee**: `addTwo`'s level with its sub-supply `site 0 s` handed to `addC`'s lift,
not to the level itself. -/
def mutCallee.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := V7Tests.addC.L lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutCallee.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutCallee.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **An allocation at a closed supply** (review of PR 254): `addTwo`'s level with its recorded uses
kept and a second choice allocated at the closed supply `[]`, which no scope owns. -/
def mutClosed.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutClosed.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ =>
      Cleap.choice2 (Cleap.Supply.idAt 0 []) (fun _ => r.succ.succ) fun _ => r
  | .choice i ars alts => choice i ars fun j => mutClosed.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutClosed.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A call at the whole supply outside a forwarding position** (review of PR 254): `addTwo`'s
level with its recorded uses kept and one more recursive call at `s` itself, used in an
alternative. Its region overlaps every recorded one. -/
def mutWhole.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutWhole.G k lvl (Cleap.Supply.site 0 s) y x'
    have q := mutWhole.G k lvl s y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => q.succ
  | .choice i ars alts => choice i ars fun j => mutWhole.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutWhole.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A call at a closed supply** (review of PR 254): `addTwo`'s level with its recorded uses kept
and one more recursive call at the closed supply `[]` (of type `List Nat`, where a `Supply` is
expected), used in an alternative. -/
def mutNil.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutNil.G k lvl (Cleap.Supply.site 0 s) y x'
    have q := mutNil.G k lvl [] y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => q.succ
  | .choice i ars alts => choice i ars fun j => mutNil.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutNil.G k lvl s y x')
  | .cut => cut

/-- A function named `narrow` that is no lifted type's registered narrowing. -/
def Fake.L.narrow (_i : Nat) (x : N.L) : N.L := x

open KicsLean.NonDet in
/-- **A call at the whole supply under a function merely named `narrow`** (review of PR 254):
`addTwo`'s level with its recorded uses kept and one more recursive call at `s`, handed to
`Fake.L.narrow`, which is not a registered narrowing, so not a forwarding position. -/
def mutFakeNarrow.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutFakeNarrow.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => Fake.L.narrow 0 (mutFakeNarrow.G k lvl s y x')
  | .choice i ars alts => choice i ars fun j => mutFakeNarrow.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutFakeNarrow.G k lvl s y x')
  | .cut => cut

/-! ### Forwarding is local to the administrative alternatives (Astra's review of PR 254, §5) -/

open KicsLean.NonDet in
/-- **The real administrative alternatives**: `addTwo`'s level written by hand, unchanged. Accepted. -/
def handTwo.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := handTwo.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => handTwo.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (handTwo.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A guard inside an ordinary branch**: `addTwo`'s uses kept, and a guarded recursive call at the whole supply bound in the constructor branch (Codex's example on PR 254). -/
def mutGuardIn.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutGuardIn.G k lvl (Cleap.Supply.site 0 s) y x'
    have q := guard (.prog []) (.bind []) (mutGuardIn.G k lvl s y x')
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => q.succ
  | .choice i ars alts => choice i ars fun j => mutGuardIn.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutGuardIn.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A nested binding in the choice alternative**: the forwarded call bound by `have` before it is returned. -/
def mutNestedBind.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutNestedBind.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => have q := mutNestedBind.G k lvl s y (alts j); q
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutNestedBind.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A sibling call in the guard alternative**: a second whole-supply call as an argument of the forwarded one. -/
def mutSibling.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutSibling.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutSibling.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutSibling.G k lvl s (mutSibling.G k lvl s y x') x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A changed forwarded argument in the choice alternative**: `y.succ` for `y`. -/
def mutChangedArg.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutChangedArg.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutChangedArg.G k lvl s y.succ (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutChangedArg.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A changed argument in the narrowing's continuation**: `k s y.succ` for `k s y`. -/
def mutNarrowArg.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutNarrowArg.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutNarrowArg.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y.succ)
  | .guard g c x' => guard g c (mutNarrowArg.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A choice inside an ordinary branch**: a whole-supply call under `NonDet.choice` bound in the constructor branch. -/
def mutChoiceIn.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutChoiceIn.G k lvl (Cleap.Supply.site 0 s) y x'
    have q := choice (.prog []) [] fun _ => mutChoiceIn.G k lvl s y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => q.succ
  | .choice i ars alts => choice i ars fun j => mutChoiceIn.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutChoiceIn.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A narrowing inside an ordinary branch**: the continuation at the whole supply under the registered narrowing, bound in the constructor branch. -/
def mutNarrowIn.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutNarrowIn.G k lvl (Cleap.Supply.site 0 s) y x'
    have q := N.L.narrow (.prog []) (k s y)
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => q.succ
  | .choice i ars alts => choice i ars fun j => mutNarrowIn.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutNarrowIn.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A nested binding in the guard alternative.** -/
def mutGuardBind.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutGuardBind.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutGuardBind.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (have q := mutGuardBind.G k lvl s y x'; q)
  | .cut => cut

open KicsLean.NonDet in
/-- **A nested binding in the narrowing alternative.** -/
def mutNarrowBind.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutNarrowBind.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutNarrowBind.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (have q := k s y; q)
  | .guard g c x' => guard g c (mutNarrowBind.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A sibling call in the choice alternative.** -/
def mutChoiceSibling.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutChoiceSibling.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutChoiceSibling.G k lvl s (mutChoiceSibling.G k lvl s y (alts j)) (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutChoiceSibling.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A sibling call in the narrowing alternative.** -/
def mutNarrowSibling.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutNarrowSibling.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutNarrowSibling.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s (k s y y))
  | .guard g c x' => guard g c (mutNarrowSibling.G k lvl s y x')
  | .cut => cut

open KicsLean.NonDet in
/-- **A changed forwarded argument in the guard alternative**: `y.succ` for `y`. -/
def mutGuardArg.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutGuardArg.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutGuardArg.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutGuardArg.G k lvl s y.succ x')
  | .cut => cut

open KicsLean.NonDet in
/-- **An allocation hidden in an administrative wrapper's other argument** (review of PR 254):
`addTwo`'s level with the choice alternative's identifier replaced by a closed-supply allocation. -/
def mutAdminAlloc.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := mutAdminAlloc.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice _ ars alts => choice (Cleap.Supply.idAt 0 []) ars fun j => mutAdminAlloc.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutAdminAlloc.G k lvl s y x')
  | .cut => cut

/-- **A returned lambda that allocates at its captured supply** (review of PR 254): `retShared`'s
choice moved inside the returned lambda, still drawn at the unit's supply `s`, so every application
allocates at the same place. -/
def retMut.L (_lvl : Nat) (s : Supply) (x : N.L) : Supply → N.L → N.L :=
  fun _ _ => Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => x) fun _ => N.L.zero

/-- The verdict on a body against the record of unit `u`. -/
def against (D : Name) (u : Name) : MetaM Verdict := do
  validateBody D (← recordOf u)

/--
info: [Cleap.Meta.PairGen.Verdict.accept,
 Cleap.Meta.PairGen.Verdict.accept,
 Cleap.Meta.PairGen.Verdict.accept,
 Cleap.Meta.PairGen.Verdict.accept]
-/
#guard_msgs in
#eval return [← against ``addTwo.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``V7Tests.addC.G `Cleap.Bridge.V7Tests.addC, ← against ``addD.G `Cleap.Bridge.V10Tests.addD,
  -- `addC` and `addTwo` have one history (V17's T5): the validator accepts either body against the
  -- other's record; only the key tells them apart (V18.3)
  ← against ``V7Tests.addC.G `Cleap.Bridge.V10Tests.addTwo]

-- **T1, `mutTwo`**: two occurrences at `site 0 s`, one in the record.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[1] allocation, [0] the level, [0] the level]"
-/
#guard_msgs in #eval against ``mutTwo.G `Cleap.Bridge.V10Tests.addTwo

-- **T1, `mutConst`**: its uses are `addTwo`'s (V17: one history), but the recursive call is inside
-- a function value handed to `dup`, which may run it twice.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the use at [0] in the unit's body is inside a function value handed to `Cleap.Bridge.V10Tests.dup`, whose calls of it are not modelled"
-/
#guard_msgs in #eval against ``mutConst.G `Cleap.Bridge.V10Tests.addTwo

-- **T1, a digit alias**: `let j := 0; … site j s`.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the validator cannot read the body: a site whose digit is not a literal (a digit alias):\n  Cleap.Supply.site j s"
-/
#guard_msgs in #eval against ``mutDigit.G `Cleap.Bridge.V10Tests.addTwo

-- **T1, a swapped receiver**: the allocation and the recursive call at exchanged sites.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] allocation, [1] the level]"
-/
#guard_msgs in #eval against ``mutSwap.G `Cleap.Bridge.V7Tests.addC

-- **T1, a swapped callee**: the sub-supply handed to another function than the record says.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] `Cleap.Bridge.V7Tests.addC.L`, [1] allocation]"
-/
#guard_msgs in #eval against ``mutCallee.G `Cleap.Bridge.V10Tests.addTwo

-- An allocation at a closed supply, and a call at the whole supply outside a forwarding position,
-- each beside all of `addTwo`'s recorded uses: refused.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the validator cannot read the body: an allocation at a supply not built from a scope's by literal sites:\n  Cleap.Supply.idAt 0 []"
-/
#guard_msgs in #eval against ``mutClosed.G `Cleap.Bridge.V10Tests.addTwo

/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [] the level, [1] allocation]"
-/
#guard_msgs in #eval against ``mutWhole.G `Cleap.Bridge.V10Tests.addTwo

/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the validator cannot read the body: a supply not built from a scope's by literal sites is handed to `Cleap.Bridge.V18Tests.mutNil.G`:\n  []"
-/
#guard_msgs in #eval against ``mutNil.G `Cleap.Bridge.V10Tests.addTwo

/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [1] allocation, [] the level]"
-/
#guard_msgs in #eval against ``mutFakeNarrow.G `Cleap.Bridge.V10Tests.addTwo

-- Forwarding (Astra's review §5): the real administrative alternatives are accepted; a guard in an
-- ordinary branch, a nested binding, a sibling call and changed forwarded arguments are refused.
/-- info: Cleap.Meta.PairGen.Verdict.accept -/
#guard_msgs in #eval against ``handTwo.G `Cleap.Bridge.V10Tests.addTwo

/--
info: [Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [] the level, [1] allocation]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [1] allocation, [] the level]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [1] allocation, [] the level, [] the level]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [1] allocation, [] the level]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [] in the unit's body is inside a function value handed to `Cleap.Std.N.L.narrow`, whose calls of it are not modelled"]
-/
#guard_msgs in #eval return [← against ``mutGuardIn.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutNestedBind.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutSibling.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutChangedArg.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutNarrowArg.G `Cleap.Bridge.V10Tests.addTwo]

-- The same four for each of guard, choice and the registered narrowing (I6 T4): inside an ordinary
-- branch, under a nested binding, beside a sibling call, with a changed forwarded argument.
/--
info: [Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [] the level, [1] allocation]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [] in the unit's body is inside a function value handed to `Cleap.Std.N.L.narrow`, whose calls of it are not modelled",
 Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [1] allocation, [] the level]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [] in the unit's body is inside a function value bound by `let q`, which may be applied more than once",
 Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [1] allocation, [] the level, [] the level]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [] in the unit's body is inside a function value handed to `Cleap.Std.N.L.narrow`, whose calls of it are not modelled",
 Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] the level, [1] allocation, [] the level]"]
-/
#guard_msgs in #eval return [← against ``mutChoiceIn.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutNarrowIn.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutGuardBind.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutNarrowBind.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutChoiceSibling.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutNarrowSibling.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutGuardArg.G `Cleap.Bridge.V10Tests.addTwo]

-- An administrative wrapper whose other argument allocates is not administrative: read, refused.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the validator cannot read the body: an allocation at a supply not built from a scope's by literal sites:\n  Cleap.Supply.idAt 0 []"
-/
#guard_msgs in #eval against ``mutAdminAlloc.G `Cleap.Bridge.V10Tests.addTwo

-- Only the invocation's entry match has administrative alternatives: `handTwo`'s own body, with
-- its match moved under `id` (so no longer the whole right side), has its re-entries read as
-- whole-supply calls, and is refused. (A nested match on a declaration argument cannot be
-- written by hand with the forwarded arguments unchanged: Lean finds no termination measure.)
/--
info: some
  "the use at [] in the unit's body is inside a function value handed to `Cleap.Std.N.L.narrow`, whose calls of it are not modelled"
-/
#guard_msgs in #eval do
  let os ← Cleap.Meta.PairGen.readOccs ``handTwo.G (wrap := fun b => mkAppM ``id #[b])
  return validate (← recordOf `Cleap.Bridge.V10Tests.addTwo) os

-- A returned lambda captures its enclosing scopes as crossed: `retShared` itself is accepted, and
-- the same allocation moved inside the returned lambda is refused.
/--
info: [Cleap.Meta.PairGen.Verdict.accept,
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a lifted lambda, which may be applied more than once"]
-/
#guard_msgs in #eval return [← against ``Cleap.Bridge.V18Lams.retShared.L `Cleap.Bridge.V18Lams.retShared,
  ← against ``retMut.L `Cleap.Bridge.V18Lams.retShared]

-- A recorded consumer is the generated unit's own `.L` or `.G`, not any name under its namespace.
/-- info: [true, false] -/
#guard_msgs in #eval
  let cx : Cleap.Meta.PairGen.ReadCtx :=
    { decl := Name.anonymous, conts := #[], params := #[], consumers := #["List.filter.M1".toName],
      lhs := #[], base := FVarId.mk Name.anonymous }
  [Cleap.Meta.PairGen.recordedConsumer cx (mkConst ``List.filter.M1.L),
   Cleap.Meta.PairGen.recordedConsumer cx (mkConst "List.filter.M1.dup".toName)]

-- The other mutants of V13 and V15, by the validator alone, against `addTwo`'s record.
/--
info: [Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[1] allocation, [0] the level, [0] the level]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a function value bound by `let g`, which may be applied more than once",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a function value handed to `Cleap.Bridge.V10Tests.dup`, whose calls of it are not modelled",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a function value handed to `Cleap.Bridge.V10Tests.dup`, whose calls of it are not modelled",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a function value handed to `Cleap.Bridge.V10Tests.dup`, whose calls of it are not modelled"]
-/
#guard_msgs in
#eval return [← against ``mutAlias.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutClosure.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutHelper.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutHelperApp.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutWrap.G `Cleap.Bridge.V10Tests.addTwo]

/-! ## T2: every supported lift, validator against the production checks, per module -/

/-- What one module's records give: bodies read, and the lines of the disagreements. -/
structure ModuleReport where
  bodies : Nat := 0
  levels : Nat := 0
  accepted : Nat := 0
  refused : Nat := 0
  lines : Array String := #[]

/-- The verdict as a short phrase, with its reason. -/
def verdictLine : Verdict → String
  | .accept => "accepts"
  | .refuse why => s!"refuses ({why})"
  | .noRecord c => s!"has no record ({c.text})"

/-- **T2 for module `M`**: every body whose record module `M` wrote. For a level (`u.G`) both the
validator and the production checks (`recCallFault`, `sharedRecSupply`) run, and a disagreement,
or a validator without a record where production accepts, is listed with both verdicts (R2, R3).
For a body with no level the production checks do not apply; a validator refusal is listed. -/
def moduleReport (M : Name) : MetaM ModuleReport := do
  let st := Cleap.Meta.recordKeyExt.getState (← getEnv)
  let ds := (st.toList.filter fun (_, ks) => ks.any (·.module == M)).map (·.1)
  let ds := ds.toArray.qsort (·.toString < ·.toString)
  let mut r : ModuleReport := {}
  for D in ds do
    let v ← validateDecl D
    r := { r with bodies := r.bodies + 1 }
    match v with
    | .accept => r := { r with accepted := r.accepted + 1 }
    | .refuse _ => r := { r with refused := r.refused + 1 }
    | .noRecord _ => pure ()
    if D.getString! == "G" then
      r := { r with levels := r.levels + 1 }
      let p ← Cleap.Meta.PairGen.withoutG3Exception (productionVerdict D)
      let gap := match v, p with
        | .noRecord _, .accept => true
        | _, _ => v.disagrees p
      if gap then
        r := { r with lines := r.lines.push s!"{D}: the validator {verdictLine v}; production {verdictLine p}" }
    else if let .refuse why := v then
      r := { r with lines := r.lines.push s!"{D} (no level): the validator refuses ({why})" }
  return r

/-- The marker that module `M` has a pin here. -/
def coveredName (M : Name) : Name := `Cleap.Bridge.V18Tests.covered ++ M

/-- The modules that wrote a record key in this environment. -/
def recordModules : MetaM (List Name) := do
  let st := Cleap.Meta.recordKeyExt.getState (← getEnv)
  let mods := st.toList.foldl (fun acc (_, ks) => ks.foldl (fun acc k => acc.insert k.module) acc) NameSet.empty
  return mods.toList.toArray.qsort (·.toString < ·.toString) |>.toList

/-- **T2, one module's pin**: prints the disagreements of the records module `M` wrote, and marks
it pinned. Only a module with a disagreement has a pin, so adding a module, or a lift without a
disagreement, moves no pin (the integration rules of `doc/CHECKS.md`: no checked-in text states a
fact about the whole tree). -/
elab "#record_parallel " m:ident : command => do
  let M := m.getId
  liftTermElabM do
    let r ← moduleReport M
    if r.lines.isEmpty then
      throwError m!"{M}: no disagreement; a module without one has no pin here"
    logInfo (String.intercalate "\n" (s!"{M}:" :: r.lines.toList))
    addDecl (.defnDecl (← mkDefinitionValInferringUnsafe (coveredName M) [] (mkConst ``Unit)
      (mkConst ``Unit.unit) .abbrev))

/-- **T2, the rest**: every module with records and no pin here has no disagreement. A new
disagreement anywhere in the environment fails here, naming the body and both verdicts. -/
elab "#record_parallel_rest" : command => liftTermElabM do
  let env ← getEnv
  let mut bad : Array String := #[]
  for M in ← recordModules do
    unless env.contains (coveredName M) do
      bad := bad ++ (← moduleReport M).lines
  unless bad.isEmpty do
    throwError m!"disagreements in modules with no pin of T2 here:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"no disagreement in the modules with records and no pin here"

/-! ### The pins (T2)

One pin per module with a disagreement: each disagreement with both verdicts, each level where
production accepts and the validator has no record, and each body without a level that the validator
refuses. Every other module with records is checked by `#record_parallel_rest`. -/

/--
info: Cleap.Bridge.V10Tests:
Cleap.Bridge.V10Tests.headApp.G: the validator has no record (unknown receiver `head_1`); production accepts
Cleap.Bridge.V10Tests.lamRec.G: the validator accepts; production refuses (#logic_pairing: `Cleap.Bridge.V10Tests.lamRec.G` has a function containing a recursive call handed to `Cleap.Bridge.V10Tests.twiceF.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V10Tests.lamRec.G.eq_def` would stand for several calls; refused (step V13 G3))
-/
#guard_msgs in
#record_parallel Cleap.Bridge.V10Tests

/--
info: Cleap.Bridge.V18KeyBase:
Cleap.Bridge.V18KeyBase.keyed.G: the validator refuses (`Cleap.Bridge.V18KeyBase.keyed.G` has 2 records, written by [Cleap.Bridge.V18KeyBase, Cleap.Bridge.V18KeyForge]: no record is chosen by import order, so all are refused); production accepts
-/
#guard_msgs in
#record_parallel Cleap.Bridge.V18KeyBase

/--
info: Cleap.Bridge.V18KeyForge:
Cleap.Bridge.V18KeyBase.keyed.G: the validator refuses (`Cleap.Bridge.V18KeyBase.keyed.G` has 2 records, written by [Cleap.Bridge.V18KeyBase, Cleap.Bridge.V18KeyForge]: no record is chosen by import order, so all are refused); production accepts
-/
#guard_msgs in
#record_parallel Cleap.Bridge.V18KeyForge

/--
info: Cleap.Bridge.V23Lams:
Cleap.Bridge.V23Lams.inside.G: the validator accepts; production refuses (#logic_pairing: `Cleap.Bridge.V23Lams.inside.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.inside.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.inside.G.eq_def` would stand for several calls; refused (step V13 G3))
Cleap.Bridge.V23Lams.listFirst.G: the validator accepts; production refuses (#logic_pairing: `Cleap.Bridge.V23Lams.listFirst.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.listFirst.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.listFirst.G.eq_def` would stand for several calls; refused (step V13 G3))
Cleap.Bridge.V23Lams.nested.G: the validator accepts; production refuses (#logic_pairing: `Cleap.Bridge.V23Lams.nested.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.nested.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.nested.G.eq_def` would stand for several calls; refused (step V13 G3))
Cleap.Bridge.V23Lams.redex.G: the validator accepts; production refuses (#logic_pairing: `Cleap.Bridge.V23Lams.redex.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.redex.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.redex.G.eq_def` would stand for several calls; refused (step V13 G3))
Cleap.Bridge.V23Lams.reject.G: the validator accepts; production refuses (#logic_pairing: `Cleap.Bridge.V23Lams.reject.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.reject.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.reject.G.eq_def` would stand for several calls; refused (step V13 G3))
Cleap.Bridge.V23Lams.takeOrStop.G: the validator accepts; production refuses (#logic_pairing: `Cleap.Bridge.V23Lams.takeOrStop.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.takeOrStop.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.takeOrStop.G.eq_def` would stand for several calls; refused (step V13 G3))
-/
#guard_msgs in
#record_parallel Cleap.Bridge.V23Lams

/--
info: Cleap.Tests.Admissible:
Cleap.Tests.Admissible.apps.G: the validator has no record (unknown receiver `head_1`); production accepts
Cleap.Tests.Admissible.queryChoice.L (no level): the validator refuses (the use at [0] in the unit's body is inside a function value handed to `List.L.cons`, whose calls of it are not modelled)
-/
#guard_msgs in
#record_parallel Cleap.Tests.Admissible

/--
info: Cleap.Tests.RegressCore:
List.filter.G: the validator accepts; production refuses (#logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3))
List.zipWith.G: the validator accepts; production refuses (#logic_pairing: `List.zipWith.G` has a function containing a recursive call handed to `@List.zipWith.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.zipWith.G.eq_def` would stand for several calls; refused (step V13 G3))
-/
#guard_msgs in
#record_parallel Cleap.Tests.RegressCore

-- `Cleap.Tests.RegressFuns` has no pin since step V19.2: `foldl.G`, which had no record (a
-- parameter applied past its first arrow), is validated, and production accepts it too.

/-- info: no disagreement in the modules with records and no pin here -/
#guard_msgs in
#record_parallel_rest

/-! ## T3: a stale record -/

/-- The key of `addTwo`'s record with another hash: the record of a body that has since changed. -/
def staleKey : MetaM Cleap.Meta.RecordKey := do
  let some ks := (Cleap.Meta.recordKeyExt.getState (← getEnv)).find? ``addTwo.G | throwError "no key"
  let some k := ks[0]? | throwError "no key"
  return { k with hash := k.hash + 1 }

/-- The verdict of a lookup, for pins. -/
def lookupText (r : Except Verdict (Cleap.Meta.RecordKey × Cleap.Meta.LiftSummary)) : String :=
  match r with
  | .ok (k, _) => s!"found the record of `{k.unit}`"
  | .error v => verdictLine v

/-- info: "found the record of `Cleap.Bridge.V10Tests.addTwo`" -/
#guard_msgs in
#eval return lookupText (← Cleap.Meta.PairGen.findRecord ``addTwo.G)

-- **T3**: the same key with the hash of another body is refused on consumption.
/-- info: "refuses (the record of `Cleap.Bridge.V10Tests.addTwo.G` (written by `Cleap.Bridge.V10Tests`) is stale: it was made for a body with hash 1753251902, and the declaration's body now has hash 1753251901)" -/
#guard_msgs in
#eval return lookupText (← findRecordIn ``addTwo.G #[← staleKey])

/-! ## T4: two modules, one declaration name; a failure injected after emission -/

-- **T4**: `V18KeyBase` (the lifter) and `V18KeyForge` each wrote a key under `keyed.G`.
/-- info: "refuses (`Cleap.Bridge.V18KeyBase.keyed.G` has 2 records, written by [Cleap.Bridge.V18KeyBase, Cleap.Bridge.V18KeyForge]: no record is chosen by import order, so all are refused)" -/
#guard_msgs in
#eval return verdictLine (← validateDecl ``Cleap.Bridge.V18KeyBase.keyed.G)

-- **T4, rollback**: a kernel failure injected after the lifter's work leaves no declaration and no
-- key; the retry under the same names (a dry run, so this module adds no lift of its own) succeeds.
/-- info: rollback: command `Cleap.Meta.elabLogicDef`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 52 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Meta.elabLogicDef in
@[logic] def v18roll : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (v18roll x y) <|> y

-- **T4, one key per lift**: the lifter of `keyed` wrote exactly one key (the second is the forge's).
/-- info: 1 -/
#guard_msgs in
#eval return ((((Cleap.Meta.recordKeyExt.getState (← getEnv)).find? ``Cleap.Bridge.V18KeyBase.keyed.G).getD #[]).filter
  fun (k : Cleap.Meta.RecordKey) => k.module == `Cleap.Bridge.V18KeyBase).size

/-! ## V18.4: standalone lambdas from the emitter (E2, T5) -/

/-- The supply's position among a standalone lambda's parameters. -/
def supplyIdx (n : Name) : MetaM Nat := do
  forallTelescope (← getConstInfo n).type fun xs _ => do
    let some i ← xs.findIdxM? fun x => return (← inferType x).isConstOf ``KicsLean.Supply | return 0
    return i

open Cleap.Meta.PairGen (lamTie) in
-- **E2, the tie on consumption**: each emitted standalone lambda of V16's and V17's fixtures is,
-- syntactically, the lambda read again from the unit's current body.
/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval return [← lamTie `Cleap.Bridge.V10Tests.useTwice 0, ← lamTie `Cleap.Bridge.V10Tests.usePartial 0,
  ← lamTie `Cleap.Bridge.V10Tests.lamRec 0, ← lamTie `Cleap.Bridge.V10Tests.lamCoins 0,
  ← lamTie `Cleap.Bridge.V10Tests.useShared 0]

-- **E2, walked independently**: the walker reads each emitted standalone lambda as a definition of
-- its own and finds the record's history (V17's link, now without hand-written copies).
/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval return [← emittedHistory useTwice.lam0.summary ``useTwice.lam0.fn (← supplyIdx ``useTwice.lam0.fn) none,
  ← emittedHistory usePartial.lam0.summary ``usePartial.lam0.fn (← supplyIdx ``usePartial.lam0.fn) none,
  ← emittedHistory lamRec.lam0.summary ``lamRec.lam0.fn (← supplyIdx ``lamRec.lam0.fn) none,
  ← emittedHistory lamCoins.lam0.summary ``lamCoins.lam0.fn (← supplyIdx ``lamCoins.lam0.fn) none,
  ← emittedHistory useShared.lam0.summary ``useShared.lam0.fn (← supplyIdx ``useShared.lam0.fn) none]

-- **E2, against V17's hand-written copies**: the emitted lambdas are V17's copies, up to binder names.
/-- info: [true, true, true, true] -/
#guard_msgs in
#eval return [((← getConstInfo ``useTwice.lam0.fn).value!.eqv (← getConstInfo ``useTwiceLam).value!),
  ((← getConstInfo ``usePartial.lam0.fn).value!.eqv (← getConstInfo ``usePartialLam).value!),
  ((← getConstInfo ``lamRec.lam0.fn).value!.eqv (← getConstInfo ``lamRecLam).value!),
  ((← getConstInfo ``lamCoins.lam0.fn).value!.eqv (← getConstInfo ``lamCoinsLam).value!)]

-- **Lambda groups and numbering** (review of PR 254): a lambda of two arguments is one recorded
-- lambda, whose sites come from its last supply; a lambda given to an under-applied call is
-- numbered before the closure, as it is read. Both bodies are accepted against their records,
-- and each emitted standalone lambda is the record's, tied to the body.
/-- info: ["accepts", "accepts", "accepts"] -/
#guard_msgs in
#eval return [verdictLine (← validateDecl (Cleap.Meta.PairGen.bodyDeclOf (← getEnv) `Cleap.Bridge.V18Lams.useTwoArg)),
  verdictLine (← validateDecl (Cleap.Meta.PairGen.bodyDeclOf (← getEnv) `Cleap.Bridge.V18Lams.useComposed)),
  verdictLine (← validateDecl (Cleap.Meta.PairGen.bodyDeclOf (← getEnv) `Cleap.Bridge.V18Lams.useCtorClosure))]

open Cleap.Meta.PairGen (lamTie) in
/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval return [← lamTie `Cleap.Bridge.V18Lams.useTwoArg 0, ← lamTie `Cleap.Bridge.V18Lams.useComposed 0,
  ← lamTie `Cleap.Bridge.V18Lams.useComposed 1, ← lamTie `Cleap.Bridge.V18Lams.useCtorClosure 0,
  ← lamTie `Cleap.Bridge.V18Lams.useCtorClosure 1]

/-- info: Cleap.Bridge.V18Lams.useComposed.lam0.fn (s : Supply) (y : N.L) : N.L -/
#guard_msgs in
#check Cleap.Bridge.V18Lams.useComposed.lam0.fn

/-- info: Cleap.Bridge.V18Lams.useComposed.lam1.fn : Nat → (a_1 : Supply → N.L → N.L) → Supply → (x : N.L) → N.L -/
#guard_msgs in
#check Cleap.Bridge.V18Lams.useComposed.lam1.fn

/--
info: ([{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.alloc }],
 [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.alloc }],
 [{ ident := [0],
    path := [],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V18Lams.compose.L") }])
-/
#guard_msgs in
#eval return (Cleap.Bridge.V18Lams.useTwoArg.lam0.summary, Cleap.Bridge.V18Lams.useComposed.lam0.summary,
  Cleap.Bridge.V18Lams.useComposed.lam1.summary)

-- **T5, captured data apart from captured supply (R8)**: `useShared`'s lambda takes the captured
-- `c` as a parameter (one datum, bound once outside the lambda) and a supply of its own.
/-- info: Cleap.Bridge.V10Tests.useShared.lam0.fn : Nat → (c : N.L) → (s : Supply) → (y : N.L) → N.L -/
#guard_msgs in
#check useShared.lam0.fn

/-- `useShared`'s lambda as a validated summary. -/
def useSharedLamV : VSum := ⟨useShared.lam0.summary, .raw (by decide)⟩

/-- **T5, two supplies**: bound by its recorded mode, the lambda applied twice by `twiceF` gets two
regions (a rebased supply per call: two delegations to `λf`, at `[0]` and `[1]`); the captured choice stays in the unit's record, once (V17's `v17_t3_record`). -/
theorem v18_t5 :
    (instantiateByMode [("f", useShared.lam0.supply, useSharedLamV)] ⟨[], []⟩ twiceF.summary).toOption =
      some [⟨[0], [0], .delegate (.fn "λf")⟩, ⟨[1], [1], .delegate (.fn "λf")⟩] ∧
    (useShared.summary.filter (·.kind == .alloc)).length = 1 := by
  decide

/-! ## T6: V17's results, unchanged -/

/-- V17's nested relabelling counterexample, restated. -/
example : sameUses twiceInst twiceFlat = true ∧ ¬ SameHistory twiceInst [] twiceFlat [] := v17_t5_nested

/-- V17's flat converse, restated. -/
example {a b : Summary} (ha : Flat a) (hb : Flat b) (h : sameUses a b = true) : SameHistory a [] b [] :=
  sameHistory_of_sameUses ha hb h

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.Regions.validate_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms validate_sound
/-- info: 'Cleap.Bridge.V18Tests.v18_t5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms v18_t5

end Cleap.Bridge.V18Tests
