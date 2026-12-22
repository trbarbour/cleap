import Cleap.Bridge.V20Fixtures
import Cleap.Bridge.V20Adequacy
import Cleap.Bridge.V20Arrows
import Cleap.Bridge.V18Fixtures
import Cleap.Bridge.V18Lams

/-!
# Cleap.Bridge.V20Tests: the tests of step V20 (T1–T7)

doc/TASK-V20.md. T1 and T2 (W1, W2) are in `Cleap.Bridge.V19Tests`, section "V20.0", landed with
pull request 275.

* **T3** (W4): the empty invocation relation satisfies V19's `J7` and is not adequate; likewise the
  empty selection of the number matcher and the empty relation of the list class (theorems in
  `Cleap.Bridge.V20Adequacy` and `Cleap.Bridge.V20Filter`, axioms pinned here).
* **T4** (W7): `List.filter` through its public commands. Production refuses `List.filter.G` (G3);
  `#logic_g3_class List.filter` (in `Cleap.Bridge.V20Fixtures`) generated H3 for it, and
  since step V21 the obligation G3 protects, so the comparison cites both. Other G3 refusals cite
  nothing. A mutant whose first recursive call shares the predicate's supply
  (`site 0`), which breaks the invariant, is refused by the validator.
-/

namespace Cleap.Bridge.V20Tests

open Lean Meta Elab Command
open Cleap.Bridge.Regions
open Cleap.Meta.PairGen (Verdict validateBody validateDecl findRecord recordOfRun)

/-! ## T3 -/

-- Axioms of the theorems of V20.1 and V20.2 (acceptance criterion 3).
/-- info: 'Cleap.Bridge.V20Adequacy.recLS_adequate' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms V20Adequacy.recLS_adequate

/-- info: 'Cleap.Bridge.V20Adequacy.IsRecLS.adequate' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms V20Adequacy.IsRecLS.adequate

/-- info: 'Cleap.Bridge.V20Adequacy.empty_not_adequate' does not depend on any axioms -/
#guard_msgs in #print axioms V20Adequacy.empty_not_adequate

/-- info: 'Cleap.Bridge.V20Adequacy.caseL_adequate' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms V20Adequacy.caseL_adequate

/-- info: 'Cleap.Bridge.V20Adequacy.caseL_selected' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms V20Adequacy.caseL_selected

/-- info: 'Cleap.Bridge.V20Adequacy.emptySel_not_adequate' does not depend on any axioms -/
#guard_msgs in #print axioms V20Adequacy.emptySel_not_adequate

/-- info: 'Cleap.Bridge.V20Filter.filterClass_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms V20Filter.filterClass_inv

/-- info: 'Cleap.Bridge.V20Filter.filter_H3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms V20Filter.filter_H3

/-- info: 'Cleap.Bridge.V20Filter.filter_empty_not_adequate' does not depend on any axioms -/
#guard_msgs in #print axioms V20Filter.filter_empty_not_adequate

/-- info: 'Cleap.Bridge.V20Filter.caseBoolL_selected' does not depend on any axioms -/
#guard_msgs in #print axioms V20Filter.caseBoolL_selected

-- T3: the empty relations are unique (vacuously) and not adequate.
example (s : List Nat) : ¬ V20Adequacy.Adequate 0 s (.succ .zero) fun _ _ _ _ _ => False :=
  V20Adequacy.empty_not_adequate s
example (A : List Nat) : J7 A V20Adequacy.emptyInv := V20Adequacy.empty_J7 A

/-! ## T4 -/

-- T4: the comparison cites evidence only for the class's registered member.
/--
info: List.filter.G: the validator accepts; production refuses (G3); invariant proved (H3 of step V20: `List.filter.g3Inv`); the obligation of G3 proved on its occurrences before inlining (H1 of step V21: `List.filter.g3Obl`), so this refusal isn't needed for this unit; production's verdict stands
-/
#guard_msgs in
#record_compare List.filter.G

/--
info: List.zipWith.G: the validator accepts; production refuses (G3); production's verdict stands
-/
#guard_msgs in
#record_compare List.zipWith.G

/--
info: Cleap.Bridge.V10Tests.lamRec.G: the validator accepts; production refuses (G3); production's verdict stands
-/
#guard_msgs in
#record_compare Cleap.Bridge.V10Tests.lamRec.G

open KicsLean in
/-- **The site-0 mutant** of `List.filter.G`: its first recursive call at the predicate's supply
`site 0 s`. Two invocations at depths `0` and `1` on one path then draw at `0 :: s` and `0 :: 0 :: s`
(a fresh region of the outer meets the inner's supply): the invariant fails, and `a ≠ j₁` too. -/
def mutFilter.G {α : Type} [NonDet α]
    (k : Supply → (Supply → α → Bool.L) → List.L α → List.L α) (lvl : Nat) (s : Supply)
    (p : Supply → α → Bool.L) : List.L α → List.L α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl (fun _ => mutFilter.G k lvl (Cleap.Supply.site 0 s) p t)
      (fun _ => .cons h (mutFilter.G k lvl (Cleap.Supply.site 2 s) p t)) d
  | .choice i ars alts => NonDet.choice i ars fun j => mutFilter.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (mutFilter.G k lvl s p x)
  | .cut => NonDet.cut

/-- The site-0 mutant's verdicts: against `List.filter`'s record (a mismatch), and against the
record that matches it (the first recursive call at `[0]`), which fails the identity check: the
predicate's use and the recursive call share one supply. -/
def mutantVerdicts : MetaM (List String) := do
  let .ok (k, rec) ← findRecord ``List.filter.G | return ["no record"]
  let .ok r := recordOfRun k.unit rec | return ["no record"]
  let r0 : Record := { r with unit := r.unit.map fun u => if u.path == [1] then { u with path := [0] } else u }
  let short : Verdict → String
    | .accept => "accepts" | .refuse why => s!"refuses ({why})" | .noRecord c => s!"no record ({c.text})"
  return [short (← validateBody ``mutFilter.G r rec.consumers),
    short (← validateBody ``mutFilter.G r0 rec.consumers),
    toString (V20Filter.shapeOK r0 0 0 2)]

-- The record that matches the mutant has the class's shape (`shapeOK` with `a = j₁ = 0`), but the
-- validator refuses it: H3's hypothesis `validate r occs = none` can't be met.
/--
info: ["refuses (the occurrences of the unit's body do not match its record one to one: record [[0] parameter `p`, [1] the level, [2] the level], body [[0] parameter `p`, [0] the level, [2] the level])",
  "refuses (the record of the unit's body fails the identity check)", "true"]
-/
#guard_msgs in
#eval mutantVerdicts

/-! ## T6: `retCheck`'s depth budget (W10) -/

-- `useChain8` hands a site through eight links of returned functions, the budget: validated.
-- `useChain9`, one link more: no record, as an analysis limit, not as "returns no lambda".
/--
info: ["accepts",
  "has no record (a chain of returned functions longer than 8 links, at `Cleap.Bridge.V18Lams.chain0.L` (an analysis limit))"]
-/
#guard_msgs in
#eval return [V18Tests.verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.useChain8.L),
  V18Tests.verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.useChain9.L)]

/-! ## T5: instantiation by arrow (W9) -/

section T5
open V20Arrows

/-- A summary's uses as `(path, receiver)`, identities left out. -/
def shape (r : Except String Summary) : Except String (List (List Nat × String)) :=
  r.map (·.map fun u => (u.path, kindText u.kind))

-- `apply2 f a b` hands `[0]` to arrow 0 of `f` and `[1]` to arrow 1. `useTwoArg`'s lambda draws its
-- body's site from its last supply: its summary is `[[], body]`. Instantiated by arrow, the body's
-- allocation lands under `[1]`. Binding the body at arrow 0 (the mistake V19 refused) puts it under
-- `[0]` instead, and a summary with no arrow 1 is refused by name.
/--
info: [Except.ok [([0], "resolved `f`"), ([1], "resolved `f`"), ([0, 1], "allocation")],
 Except.ok [([0], "resolved `f`"), ([0, 0], "allocation"), ([1], "resolved `f`")],
 Except.error "the summary supplied for `f` has no arrow 1"]
-/
#guard_msgs in
#eval return [shape (instantiateA [("f", [[], Cleap.Bridge.V18Lams.useTwoArg.lam0.summary])]
    Cleap.Bridge.V18Lams.apply2.summary),
  shape (instantiateA [("f", [Cleap.Bridge.V18Lams.useTwoArg.lam0.summary, []])]
    Cleap.Bridge.V18Lams.apply2.summary),
  shape (instantiateA [("f", [Cleap.Bridge.V18Lams.useTwoArg.lam0.summary])]
    Cleap.Bridge.V18Lams.apply2.summary)]

/-- A three-arrow use: `f a b c`, one site per arrow. -/
def three : Summary :=
  [⟨[0], [0], .delegate (.param "f")⟩, ⟨[1], [1], .delegate (.value ⟨.param "f", 1⟩)⟩,
   ⟨[2], [2], .delegate (.value ⟨.param "f", 2⟩)⟩]

/-- The same through a forwarded under-application `let g := f a; g b c`: `g` is `f` with its
first arrow consumed. -/
def threeFwd : Summary :=
  [⟨[0], [0], .delegate (.param "f")⟩, ⟨[1], [1], .delegate (.param "g")⟩,
   ⟨[2], [2], .delegate (.value ⟨.param "g", 1⟩)⟩]

/-- A three-arrow value allocating in its last arrow. -/
def body3 : ArrowSum := [[], [], [⟨[0], [0], .alloc⟩]]

-- The direct and the forwarded forms place the allocation at the same region `[0, 2]` (H4).
/--
info: [Except.ok [([0], "resolved `f`"), ([1], "resolved `f`"), ([2], "resolved `f`"), ([0, 2], "allocation")],
 Except.ok [([0], "resolved `f`"), ([1], "resolved `g`"), ([2], "resolved `g`"), ([0, 2], "allocation")]]
-/
#guard_msgs in
#eval return [shape (instantiateA [("f", body3)] three),
  shape (instantiateA [("g", body3.drop 1), ("f", body3)] threeFwd)]

-- A supplied arrow summary that delegates to a callee with no summary here (a named callee, the
-- value itself, a parameter) is refused by name: its callee's uses are not accounted for.
/--
info: [Except.error "the summary supplied for arrow 0 of `f` delegates [0] to a callee with no summary here (Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn \"missing\"))",
 Except.error "the summary supplied for arrow 2 of `f` delegates [0] to a callee with no summary here (Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self))",
 Except.error "the summary supplied for arrow 2 of `f` delegates [0] to a callee with no summary here (Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param \"h\"))"]
-/
#guard_msgs in
#eval return [shape (instantiateA [("f", [[⟨[0], [0], .delegate (.fn "missing")⟩]])]
    [⟨[0], [0], .delegate (.param "f")⟩]),
  shape (instantiateA [("f", [[], [], [⟨[0], [0], .delegate .self⟩]])] three),
  shape (instantiateA [("f", [[], [], [⟨[0], [0], .delegate (.param "h")⟩]])] three)]

/-- **A record that reuses a consumed arrow**: `apply2`'s record with its second delegation bound
to arrow 0 of `f`, which the first already consumed. -/
def reuseArrow0 : Record :=
  { unit := Cleap.Bridge.V18Lams.apply2.summary.map fun u =>
      if u.path == [1] then { u with kind := .delegate (.param "f") } else u, lams := [] }

-- The reader finds arrow 1 for the second delegation: the record that reuses arrow 0 is refused.
/--
info: "refuses (the occurrences of the unit's body do not match its record one to one: record [[0] parameter `f`, [1] parameter `f`], body [[0] parameter `f`, [1] function value { base := Cleap.Bridge.Regions.FnBase.param \"f\", arrow := 1 }])"
-/
#guard_msgs in
#eval return V18Tests.verdictLine (← validateBody ``Cleap.Bridge.V18Lams.apply2.L reuseArrow0)

/-- info: 'Cleap.Bridge.V20Arrows.instUseA_forward' depends on axioms: [propext] -/
#guard_msgs in #print axioms V20Arrows.instUseA_forward

end T5

end Cleap.Bridge.V20Tests
