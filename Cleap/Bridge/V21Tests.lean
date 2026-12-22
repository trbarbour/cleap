import Cleap.Bridge.V20Tests
import Cleap.Bridge.V21Arrows
import Cleap.Bridge.V21Fixtures
import Cleap.Bridge.V21Twin
import Cleap.Tests.Boundaries

/-!
# Cleap.Bridge.V21Tests: the tests of step V21 (T1–T5)

doc/TASK-V21.md.

* **T1**: the twin and its counterpart, in lifted form, through the reader, the validator,
  production and the comparison. The lifter gives every call its own site, so it can't produce the
  twin; the two levels are written by hand (`Cleap.Bridge.V21Twin`), against `List.filter`'s record.
* **T2**: what counts as evidence: a registered theorem of another type under the name consulted,
  another unit's theorem, another unit's data, and a refusal that isn't G3's.
* **T3**, **T4**: one closure on two branches and twice on one path; a context that duplicates its
  result and one that discards it, each from a binding and from two calls.
* **T5** is the census, in `Audit/pins/records`; here, the rule that changed it (W9).
-/

namespace Cleap.Bridge.V21Tests

open Lean Meta Elab Command Term
open Cleap.Bridge.Regions
open Cleap.Bridge.V21Occ
open Cleap.Bridge.V20G3Class
open Cleap.Meta.PairGen (Verdict validateBody findRecord recordOfRun)

/-! ## Axioms (acceptance criterion 2) -/

/--
info: 'Cleap.Bridge.V21Occ.onePer_of_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms V21Occ.onePer_of_linear

/-- info: 'Cleap.Bridge.V21Occ.DCall.disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V21Occ.DCall.disjoint

/-- info: 'Cleap.Bridge.V21Occ.g3Obl_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V21Occ.g3Obl_of

/-- info: 'Cleap.Bridge.V21Twin.twice_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V21Twin.twice_inv

/-- info: 'Cleap.Bridge.V21Twin.twice_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V21Twin.twice_fails

/-- info: 'Cleap.Bridge.V21Twin.shared_obl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V21Twin.shared_obl

/-- info: 'Cleap.Bridge.V21ListCase.caseListL_adequate' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms V21ListCase.caseListL_adequate

/--
info: 'Cleap.Bridge.V21ListCase.wrong_tail_no_listCase' does not depend on any axioms
-/
#guard_msgs in
#print axioms V21ListCase.wrong_tail_no_listCase

/-- info: 'Cleap.Bridge.V21Arrows.instUseA_throughParam' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V21Arrows.instUseA_throughParam

/-! ## T1 and T3, T4: the occurrences read, and the verdicts -/

/-- The validator's verdict on a hand-written level against `List.filter`'s record. -/
def againstFilter (G : Name) : MetaM Verdict := do
  let .ok (k, rec) ← findRecord ``List.filter.G | return .noRecord .noKey
  let .ok r := recordOfRun k.unit rec | return .noRecord .noKey
  validateBody G r rec.consumers

/-- The comparison on a hand-written level, consulting `List.filter`'s theorems. -/
def compareTwin (G : Name) : TermElabM String := do
  compareWith G (← againstFilter G) ``List.filter.g3Inv ``List.filter.g3Obl

-- T1: production refuses both by G3 (the matcher's calls of its continuations are not modelled).
-- The validator tells them apart. Neither line cites a theorem: `List.filter`'s are another unit's.
/--
info: ["Cleap.Bridge.V21Twin.twice.G: the validator refuses; production refuses (G3)",
  "Cleap.Bridge.V21Twin.shared.G: the validator accepts; production refuses (G3); production's verdict stands"]
-/
#guard_msgs in
#eval return [← compareTwin ``V21Twin.twice.G, ← compareTwin ``V21Twin.shared.G]

-- The data: two calls of digit 1 on one path, and one call bound and read twice. The contexts are
-- the same, and read their result twice in both.
/--
info: Cleap.Bridge.V21Occ.Body.mtch
  0
  (Cleap.Bridge.V21Occ.Body.tail
    (Cleap.Bridge.V21Occ.Ctx.op2 0 (Cleap.Bridge.V21Occ.Ctx.call 1) (Cleap.Bridge.V21Occ.Ctx.call 1)))
  (Cleap.Bridge.V21Occ.Body.tail (Cleap.Bridge.V21Occ.Ctx.op1 0 (Cleap.Bridge.V21Occ.Ctx.call 2))); once per path: false; the contexts read their result 2, 1 times
-/
#guard_msgs in
#occurrences Cleap.Bridge.V21Twin.twice.G

/--
info: Cleap.Bridge.V21Occ.Body.mtch
  0
  (Cleap.Bridge.V21Occ.Body.tail
    (Cleap.Bridge.V21Occ.Ctx.letV
      (Cleap.Bridge.V21Occ.Ctx.call 1)
      (Cleap.Bridge.V21Occ.Ctx.op2 0 (Cleap.Bridge.V21Occ.Ctx.ref 0) (Cleap.Bridge.V21Occ.Ctx.ref 0))))
  (Cleap.Bridge.V21Occ.Body.tail (Cleap.Bridge.V21Occ.Ctx.op1 0 (Cleap.Bridge.V21Occ.Ctx.call 2))); once per path: true; the contexts read their result 2, 1 times
-/
#guard_msgs in
#occurrences Cleap.Bridge.V21Twin.shared.G

-- The data read is the data of the theorems.
/-- Whether the data read from a level is the given one. -/
def readsAs (G : Name) (B : Body) : MetaM Bool := return (← V21Read.readBody G).body == B

/-- info: [true, true, false] -/
#guard_msgs in
#eval return [← readsAs ``V21Twin.twice.G V21Twin.twiceBody,
  ← readsAs ``V21Twin.shared.G V21Twin.sharedBody,
  ← readsAs ``V21Twin.twice.G V21Twin.sharedBody]

/-- The check of the obligation on the occurrences of a level, and how often each context reads its
result. -/
def checked (G : Name) : MetaM (Bool × Array Nat) := do
  let r ← V21Read.readBody G
  return (r.body.linear, r.uses)

-- T3: one closure run once on each of two exclusive branches is accepted; run twice on one path,
-- at the same argument, it is refused.
/-- info: [(true, #[1, 1]), (false, #[2, 1])] -/
#guard_msgs in
#eval return [← checked ``V21Twin.closureBranches.G, ← checked ``V21Twin.closureTwice.G]

-- T4: a context that duplicates its result, from one binding (accepted) and from two calls
-- (refused); one that discards it, from one binding (accepted, recorded as `0`) and from two calls.
/-- info: [(true, #[2, 1]), (false, #[2, 1]), (true, #[0, 1]), (false, #[0, 1])] -/
#guard_msgs in
#eval return [← checked ``V21Twin.shared.G, ← checked ``V21Twin.twice.G,
  ← checked ``V21Twin.discardOne.G, ← checked ``V21Twin.discardTwo.G]

-- A second call in the guard arm, discarded, changes no equation (`V21Twin.guardTwice_class`), nor
-- does a delayed call run twice there (`V21Twin.guardClosure_class`): the other arms must be the
-- class's, term for term.
/--
error: the occurrences of `Cleap.Bridge.V21Twin.guardTwice.G` cannot be read: `V21Twin.guardTwice.G k n s p
  (List.L.guard g c x)` is `have _r := V21Twin.guardTwice.G k n s p x;
KicsLean.NonDet.guard g c
  (V21Twin.guardTwice.G k n s p x)`, not `KicsLean.NonDet.guard g c (V21Twin.guardTwice.G k n s p x)` as written
-/
#guard_msgs in
#occurrences Cleap.Bridge.V21Twin.guardTwice.G

/--
error: the occurrences of `Cleap.Bridge.V21Twin.guardClosure.G` cannot be read: `V21Twin.guardClosure.G k n s p
  (List.L.guard g c x)` is `have run := fun x_1 => V21Twin.guardClosure.G k n s p x;
KicsLean.NonDet.guard g c
  ((fun r x => r) (run ()) (run ()))`, not `KicsLean.NonDet.guard g c (V21Twin.guardClosure.G k n s p x)` as written
-/
#guard_msgs in
#occurrences Cleap.Bridge.V21Twin.guardClosure.G

-- A second call that reduction would drop: the discarded argument of a function under a binding is a
-- binding, and the data has both calls. An argument read twice is one binding.
/-- info: [(false, #[2, 1]), (true, #[2, 1])] -/
#guard_msgs in
#eval return [← checked ``V21Twin.redexDropped.G, ← checked ``V21Twin.redexShared.G]

-- A second call where the reader looks for something else: in a delayed call's argument, and in a
-- supply's digit.
/--
error: the occurrences of `Cleap.Bridge.V21Twin.unitArg.G` cannot be read: a delayed result run at an argument other than `()`: `run
  (have _r := V21Twin.unitArg.G k lvl (Supply.site 1 s) p t;
  ())`
-/
#guard_msgs in
#occurrences Cleap.Bridge.V21Twin.unitArg.G

/--
error: the occurrences of `Cleap.Bridge.V21Twin.digitCall.G` cannot be read: its step mentions `@V21Twin.digitCall.G` 3 times, and the calls read from it 2 times
-/
#guard_msgs in
#occurrences Cleap.Bridge.V21Twin.digitCall.G

-- What the step runs through must run it once. A matcher that runs its continuation twice, and a fuel
-- level that makes its call twice, have the class's equations (`V21Twin.runsTwice_isG`,
-- `V21Twin.fuelTwice_isL`): they are read as written.
/--
error: the occurrences of `Cleap.Bridge.V21Twin.matcherTwice.G` cannot be read: its matcher `Cleap.Bridge.V21Twin.runsTwice.L` may run a continuation otherwise than once: `V21Twin.runsTwice.G
  k n c c₁ Bool.L.false` is `have _r := c ();
c ()`, not `c ()` as written
-/
#guard_msgs in
#occurrences Cleap.Bridge.V21Twin.matcherTwice.G

/--
info: List.filter: one call
---
info: Cleap.Bridge.V21Twin.fuelTwice: `V21Twin.fuelTwice.L (n + 1) s p
  x` is `have _r := V21Twin.fuelTwice.G (fun s p x => V21Twin.fuelTwice.L n s p x) (n + 1) s p x;
V21Twin.fuelTwice.G (fun s p x => V21Twin.fuelTwice.L n s p x) (n + 1) s p
  x`, not `V21Twin.fuelTwice.G (fun s p t => V21Twin.fuelTwice.L n s p t) (n + 1) s p x` as written
-/
#guard_msgs in
#eval show MetaM Unit from do
  for u in [``List.filter, `Cleap.Bridge.V21Twin.fuelTwice] do
    logInfo m!"{u}: {(← V21Read.fuelFault u).getD "one call"}"

open KicsLean in
/-- A matcher on a list that runs its first continuation twice and discards one result. -/
def listTwice.G {α β : Type} [NonDet α] [NonDet β] (k : _root_.List.L α → β) (lvl : Nat)
    (c : Unit → β) (c₁ : α → _root_.List.L α → β) : _root_.List.L α → β
  | .nil => let _r := c (); c ()
  | .cons h t => c₁ h t
  | .choice i ars alts => NonDet.choice i ars fun j => listTwice.G k lvl c c₁ (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i k
  | .guard g cn x => NonDet.guard g cn (listTwice.G k lvl c c₁ x)
  | .cut => NonDet.cut

open KicsLean in
/-- Its fuel levels. -/
def listTwice.L {α β : Type} [NonDet α] [NonDet β] :
    Nat → (Unit → β) → (α → _root_.List.L α → β) → _root_.List.L α → β
  | 0 => fun c c₁ x => listTwice.G (fun _ => NonDet.cut) 0 c c₁ x
  | m + 1 => fun c c₁ x => listTwice.G (fun x => listTwice.L m c c₁ x) (m + 1) c c₁ x

/--
error: #logic_matcher_class: `Cleap.Bridge.V21Tests.listTwice` is not a matcher on a list: `listTwice.G k n c c₁
  List.L.nil` is `have _r := c ();
c ()`, not `c ()` as written
-/
#guard_msgs in
#logic_matcher_class Cleap.Bridge.V21Tests.listTwice

-- Nor may an arm hand what it runs to another function with the class's values.
open KicsLean in
/-- `List.L.narrow`, but it runs the level below twice and discards one result. -/
def narrowTwice {α β : Type} [NonDet α] [NonDet β] (i : ID) (k : _root_.List.L α → β) : β :=
  let _r := _root_.List.L.narrow i k
  _root_.List.L.narrow i k

open KicsLean in
/-- A matcher on a list whose hole arm hands the level below to `narrowTwice`. -/
def holeTwice.G {α β : Type} [NonDet α] [NonDet β] (k : _root_.List.L α → β) (lvl : Nat)
    (c : Unit → β) (c₁ : α → _root_.List.L α → β) : _root_.List.L α → β
  | .nil => c ()
  | .cons h t => c₁ h t
  | .choice i ars alts => NonDet.choice i ars fun j => holeTwice.G k lvl c c₁ (alts j)
  | .fail => NonDet.fail
  | .hole i => narrowTwice i k
  | .guard g cn x => NonDet.guard g cn (holeTwice.G k lvl c c₁ x)
  | .cut => NonDet.cut

open KicsLean in
/-- Its fuel levels. -/
def holeTwice.L {α β : Type} [NonDet α] [NonDet β] :
    Nat → (Unit → β) → (α → _root_.List.L α → β) → _root_.List.L α → β
  | 0 => fun c c₁ x => holeTwice.G (fun _ => NonDet.cut) 0 c c₁ x
  | m + 1 => fun c c₁ x => holeTwice.G (fun x => holeTwice.L m c c₁ x) (m + 1) c c₁ x

/--
error: #logic_matcher_class: `Cleap.Bridge.V21Tests.holeTwice` is not a matcher on a list: `holeTwice.G k n c c₁
  (List.L.hole i)` is `narrowTwice i k`, not `List.L.narrow i k` as written
-/
#guard_msgs in
#logic_matcher_class Cleap.Bridge.V21Tests.holeTwice

/-! ## T2: what counts as evidence -/

-- `List.filter`, consulting: its own theorems; a registered theorem of another type for the
-- obligation; the obligation for the invariant; a theorem that is not a generated proof.
/--
info: [(none, none),
  (some "`List.filter.g3Obl` has another type than this unit's",
    some "`List.filter.g3Inv` has another type than this unit's"),
  (some "`List.filter.g3Class` has another type than this unit's",
    some "`List.filter.g3Class` has another type than this unit's"),
  (some "`Cleap.Bridge.V21Twin.twice_inv` is not a registered generated proof",
    some "`Cleap.Bridge.V21Twin.shared_obl` is not a registered generated proof")]
-/
#guard_msgs in
#eval return [← evidence `List.filter ``List.filter.g3Inv ``List.filter.g3Obl,
  ← evidence `List.filter ``List.filter.g3Obl ``List.filter.g3Inv,
  ← evidence `List.filter ``List.filter.g3Class ``List.filter.g3Class,
  ← evidence `List.filter ``V21Twin.twice_inv ``V21Twin.shared_obl]

-- With an unrelated registered theorem consulted, the discrepancy stands, and nothing is said.
/--
info: "List.filter.G: the validator accepts; production refuses (G3); production's verdict stands"
-/
#guard_msgs in
#eval return ← compareWith ``List.filter.G .accept ``List.filter.g3Class ``List.filter.g3Class

/-- The counterpart's data under the name consulted for the twin. Its erasure is the twin's
equation (`V21Twin.shared_erases_twice`), and it passes the check. -/
def _root_.Cleap.Bridge.V21Twin.twice.g3Body : Body := V21Twin.sharedBody

-- So the data is compared with the unit's own reading. This is not the twin's.
/-- info: false -/
#guard_msgs in
#eval show TermElabM Bool from do
  dataIsReading `Cleap.Bridge.V21Twin.twice (← V21Read.readBody ``V21Twin.twice.G)

/-- info: true -/
#guard_msgs in
#eval show TermElabM Bool from do
  dataIsReading `List.filter (← V21Read.readBody ``List.filter.G)

open KicsLean in
/-- A level refused for another reason than G3: the digit of its recursive call is a parameter's
value, so no identity can be read. -/
def looseDigit.G (j : Nat) (k : Supply → List.L N.L → List.L N.L) (s : Supply) :
    List.L N.L → List.L N.L
  | .nil => .nil
  | .cons h t => .cons h (looseDigit.G j k (Cleap.Supply.site j s) t)
  | .choice i ars alts => NonDet.choice i ars fun m => looseDigit.G j k s (alts m)
  | .fail => NonDet.fail
  | .hole i => List.L.narrow i (k s)
  | .guard g c x => NonDet.guard g c (looseDigit.G j k s x)
  | .cut => NonDet.cut

/-- Whether production refuses a level, and by G3. -/
def refusal (G : Name) : MetaM (Option Bool) := return (← productionRefusal G).map (·.isG3)

/-- info: [some true, some true, some false] -/
#guard_msgs in
#eval return [← refusal ``List.filter.G, ← refusal ``V21Twin.twice.G, ← refusal ``looseDigit.G]

-- Even with `List.filter`'s verdict and theorems consulted, that refusal gets no evidence.
/--
info: "Cleap.Bridge.V21Tests.looseDigit.G: the validator accepts; production refuses (another reason than G3); production's verdict stands"
-/
#guard_msgs in
#eval return ← compareWith ``looseDigit.G .accept ``List.filter.g3Inv ``List.filter.g3Obl

/-! ## T5: a returned parameter (W9) -/

-- `forward f := f`. Its two uses in `separateForward` and the shared one in `sharedForward` have
-- records; a record that hands two of the sites to one supply is refused.
open Cleap.Meta.PairGen in
/--
info: ["accepts",
  "refuses (the occurrences of the unit's body do not match its record one to one: record [[0] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Boundaries.forward.L\", arrow := 0 }, [0] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Boundaries.forward.L\", arrow := 1 }, [0] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Boundaries.forward.L\", arrow := 0 }, [0] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Boundaries.forward.L\", arrow := 1 }], body [[0] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Boundaries.forward.L\", arrow := 0 }, [1] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Boundaries.forward.L\", arrow := 1 }, [2] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Boundaries.forward.L\", arrow := 0 }, [3] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Boundaries.forward.L\", arrow := 1 }])",
  "accepts"]
-/
#guard_msgs in
#eval show MetaM (List String) from do
  let G := ``Cleap.Tests.Boundaries.separateForward.L
  let .ok (k, rec) ← findRecord G | return ["no record"]
  let .ok r := recordOfRun k.unit rec | return ["no record"]
  let twice : Record := { r with unit := r.unit.map fun u => { u with path := [0] } }
  return [V18Tests.verdictLine (← validateBody G r rec.consumers),
    V18Tests.verdictLine (← validateBody G twice rec.consumers),
    V18Tests.verdictLine (← validateDecl ``Cleap.Tests.Boundaries.sharedForward.L)]

/-- `forward g a b` for an argument `g`: two arrows, two sites. -/
def viaForward : Summary :=
  [⟨[0], [0], .delegate (.value ⟨.ret "forward.L", 0⟩)⟩,
   ⟨[1], [1], .delegate (.value ⟨.ret "forward.L", 1⟩)⟩]

/-- A value of two arrows whose body allocates at its last. -/
def lastArrow : V20Arrows.ArrowSum := [[], [⟨[0], [0], .alloc⟩]]

-- Through the returned parameter, the argument's allocation lands below the second site, as when
-- the argument is applied directly.
/--
info: [Except.ok [([0], "resolved `f`"), ([1], "resolved `f`"), ([0, 1], "allocation")],
 Except.ok [([0], "resolved `f`"), ([1], "resolved `f`"), ([0, 1], "allocation")]]
-/
#guard_msgs in
#eval return [V20Tests.shape (V20Arrows.instantiateA [("f", lastArrow)]
    (viaForward.map (V21Arrows.throughParam "forward.L" "f"))),
  V20Tests.shape (V20Arrows.instantiateA [("f", lastArrow)]
    [⟨[0], [0], .delegate (.param "f")⟩, ⟨[1], [1], .delegate (.value ⟨.param "f", 1⟩)⟩])]

end Cleap.Bridge.V21Tests
