import Cleap.Bridge.V18Tests
import Cleap.Bridge.V18Lams

/-!
# Cleap.Bridge.V19Tests: records for function values with no name of their own (step V19)

doc/TASK-V19.md. Since step V19.2 the lifter records a site handed to a function value with no
name of its own by the value's reference (`Cleap.Meta.FnRefRec`, the bridge's
`Cleap.Bridge.Regions.FnRef`): a `let`-bound lambda (J2), a choice between functions (J3), the
function a lifted function returns past its lambda group (J4), a parameter's later arrow; the
reader finds the same reference from the body alone (Fable's ruling on V19, P3). A value neither
can name is an unknown receiver, and the validator's third outcome, no record (V19.1, J1), says
so (J5, the conservative route).

* **T1**: a body with no record: outcome "no record", not a failure.
* **T2**: J2, J3, J4 and a parameter's later arrow, one fixture each, validated; a mutant of each
  refused. J5: the pattern-bound receiver has no record (the conservative route; no contract
  command in this step, see REPORT-V19).
* **T3**: J6's three, with their outcomes before and after.
* **T5**: V18's regressions and I6's forwarding refusals are `V18Tests`'s, unchanged.
* **P6**: the instantiation of a parameter's later arrow.
-/

namespace Cleap.Bridge.V19Tests

open Lean Meta Elab Command
open Cleap.Bridge.Regions
open Cleap.Meta.PairGen (Verdict validateBody validateDecl recordOfRun bodyDeclOf NoRecordCause)
open Cleap.Bridge.V18Tests (against recordOf verdictLine)
open KicsLean (Supply)
open Cleap.Std (N)

/-! ## T1: no record is its own outcome -/

-- A pattern-bound function value (`headApp`, `V10Tests`) and an element of a list of functions
-- (`Admissible.apps`): no record, with the cause; not a failure.
/--
info: ["has no record (unknown receiver `head_1`)", "has no record (unknown receiver `head_1`)"]
-/
#guard_msgs in
#eval return [verdictLine (← validateDecl ``Cleap.Bridge.V10Tests.headApp.G),
  verdictLine (← validateDecl ``Cleap.Tests.Admissible.apps.G)]

-- A level the lifter did not write: no key.
/--
info: "has no record (no key)"
-/
#guard_msgs in
#eval return verdictLine (← validateDecl ``Cleap.Bridge.V18Tests.mutSwap.G)

/-! ## T2: one fixture per shape, validated; a mutant of each refused -/

/--
info: ["accepts", "accepts", "accepts", "accepts", "accepts", "accepts"]
-/
#guard_msgs in
#eval return [verdictLine (← validateDecl ``Cleap.Bridge.V10Tests.letFn.L),
  verdictLine (← validateDecl ``Cleap.Tests.Sharing.y9.L),
  verdictLine (← validateDecl ``Cleap.Tests.Sharing.y8.L),
  verdictLine (← validateDecl ``Cleap.Tests.Sharing.y7.L),
  verdictLine (← validateDecl ``Cleap.Tests.Boundaries.sharedAlias.L),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.apply2.L)]

-- The records the lifter wrote for them (J2 a `let`-bound lambda, J3 a choice, J4 a returned
-- function, a parameter's later arrow).
/--
info: [[{ ident := [0],
    path := [1],
    kind := Cleap.Bridge.Regions.UseKind.delegate
              (Cleap.Bridge.Regions.Callee.value { base := Cleap.Bridge.Regions.FnBase.lam 0, arrow := 0 }) },
  { ident := [1],
    path := [2],
    kind := Cleap.Bridge.Regions.UseKind.delegate
              (Cleap.Bridge.Regions.Callee.value { base := Cleap.Bridge.Regions.FnBase.lam 0, arrow := 0 }) }],
 [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.alloc },
  { ident := [1],
    path := [1],
    kind := Cleap.Bridge.Regions.UseKind.delegate
              (Cleap.Bridge.Regions.Callee.value
                { base := Cleap.Bridge.Regions.FnBase.choice
                            0
                            (Cleap.Bridge.Regions.FnBase.lam 0)
                            (Cleap.Bridge.Regions.FnBase.lam 1),
                  arrow := 0 }) },
  { ident := [2],
    path := [2],
    kind := Cleap.Bridge.Regions.UseKind.delegate
              (Cleap.Bridge.Regions.Callee.value
                { base := Cleap.Bridge.Regions.FnBase.choice
                            0
                            (Cleap.Bridge.Regions.FnBase.lam 0)
                            (Cleap.Bridge.Regions.FnBase.lam 1),
                  arrow := 0 }) }],
 [{ ident := [0],
    path := [0],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Tests.Sharing.h.L") },
  { ident := [1],
    path := [1],
    kind := Cleap.Bridge.Regions.UseKind.delegate
              (Cleap.Bridge.Regions.Callee.value
                { base := Cleap.Bridge.Regions.FnBase.ret "Cleap.Tests.Sharing.h.L", arrow := 0 }) },
  { ident := [2],
    path := [2],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Tests.Sharing.h.L") },
  { ident := [3],
    path := [3],
    kind := Cleap.Bridge.Regions.UseKind.delegate
              (Cleap.Bridge.Regions.Callee.value
                { base := Cleap.Bridge.Regions.FnBase.ret "Cleap.Tests.Sharing.h.L", arrow := 0 }) }],
 [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param "f") },
  { ident := [1],
    path := [1],
    kind := Cleap.Bridge.Regions.UseKind.delegate
              (Cleap.Bridge.Regions.Callee.value { base := Cleap.Bridge.Regions.FnBase.param "f", arrow := 1 }) }]]
-/
#guard_msgs in
#eval return [(← recordOf `Cleap.Bridge.V10Tests.letFn).unit, (← recordOf `Cleap.Tests.Sharing.y9).unit,
  (← recordOf `Cleap.Tests.Sharing.y8).unit, (← recordOf `Cleap.Bridge.V18Lams.apply2).unit]

open KicsLean.NonDet in
/-- **J2 mutant**: `letFn`'s bound lambda draws its choice from the unit's supply, captured, so
every application allocates at the same place. -/
def mutLetFn.L (_lvl : Nat) (s : Supply) (x : N.L) : N.L :=
  let g : Supply → N.L → N.L := fun _ y => Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => y.succ) fun _ => y
  g (Cleap.Supply.site 1 s) (g (Cleap.Supply.site 0 s) x)

open KicsLean.NonDet in
/-- **J3 mutant**: `y9`'s choice applied twice at one site. -/
def mutY9.L (_lvl : Nat) (s : Supply) : Prod.L N.L N.L :=
  have f := Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ (_ : Supply) (x : N.L) => x) fun _ _ x => x.succ
  Prod.L.mk (f (Cleap.Supply.site 1 s) N.L.zero) (f (Cleap.Supply.site 1 s) N.L.zero)

/-- **J4 mutant**: `y7`'s returned function applied twice at one site (Fable's ruling P4: the
data the returned lambda captures is accounted once, in `h`'s region; the applications need two). -/
def mutY7.L (lvl : Nat) (s : Supply) : Prod.L N.L N.L :=
  let g := Cleap.Tests.Sharing.h.L lvl (Cleap.Supply.site 0 s) N.L.zero
  Prod.L.mk (g (Cleap.Supply.site 1 s) N.L.zero) (g (Cleap.Supply.site 1 s) N.L.zero)

/-- **The attribution fixed in step V19.2 (Fable's ruling P4)**: `y8`'s body, whose second site goes
to the function `h` returns, against a record that gives both sites to `h.L` itself (V18's reading
of the spine). -/
def oldAttribution : MetaM Record := do
  let r ← recordOf `Cleap.Tests.Sharing.y8
  let toH (u : Use) : Use := match u.kind with
    | .delegate (.value _) => { u with kind := .delegate (.fn "Cleap.Tests.Sharing.h.L") }
    | _ => u
  return { r with unit := r.unit.map toH }

/-- **Parameter mutant**: `foldl`'s level with both arrows of `f` at one site. -/
def mutFoldl.G {α β : Type} [KicsLean.NonDet α] [KicsLean.NonDet β]
    (k : Supply → (Supply → β → Supply → α → β) → β → List.L α → β) (lvl : Nat) (s : Supply)
    (f : Supply → β → Supply → α → β) (b : β) (x : List.L α) : β :=
  match x with
  | .nil => b
  | .cons h t => k (Cleap.Supply.site 2 s) f (f (Cleap.Supply.site 0 s) b (Cleap.Supply.site 0 s) h) t
  | .choice i ars alts => KicsLean.NonDet.choice i ars fun j => mutFoldl.G k lvl s f b (alts j)
  | .fail => KicsLean.NonDet.fail
  | .hole i => List.L.narrow i (k s f b)
  | .guard g c x => KicsLean.NonDet.guard g c (mutFoldl.G k lvl s f b x)
  | .cut => KicsLean.NonDet.cut

/--
info: ["refuses (the use at [0] in the unit's body is inside a lifted lambda, which may be applied more than once)",
  "refuses (the occurrences of the unit's body do not match its record one to one: record [[0] allocation, [1] function value { base := Cleap.Bridge.Regions.FnBase.lam 0, arrow := 0 }, [2] function value { base := Cleap.Bridge.Regions.FnBase.lam 0, arrow := 0 }], body [[0] allocation, [1] function value { base := Cleap.Bridge.Regions.FnBase.lam 0, arrow := 0 }, [1] function value { base := Cleap.Bridge.Regions.FnBase.lam 0, arrow := 0 }])",
  "refuses (the occurrences of the unit's body do not match its record one to one: record [[0] `Cleap.Tests.Sharing.h.L`, [1] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Sharing.h.L\", arrow := 0 }, [2] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Sharing.h.L\", arrow := 0 }], body [[0] `Cleap.Tests.Sharing.h.L`, [1] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Sharing.h.L\", arrow := 0 }, [1] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Sharing.h.L\", arrow := 0 }])",
  "refuses (the occurrences of the unit's body do not match its record one to one: record [[0] `Cleap.Tests.Sharing.h.L`, [1] `Cleap.Tests.Sharing.h.L`, [2] `Cleap.Tests.Sharing.h.L`, [3] `Cleap.Tests.Sharing.h.L`], body [[0] `Cleap.Tests.Sharing.h.L`, [1] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Sharing.h.L\", arrow := 0 }, [2] `Cleap.Tests.Sharing.h.L`, [3] function value { base := Cleap.Bridge.Regions.FnBase.ret \"Cleap.Tests.Sharing.h.L\", arrow := 0 }])",
  "refuses (the occurrences of the unit's body do not match its record one to one: record [[0] parameter `f`, [1] function value { base := Cleap.Bridge.Regions.FnBase.param \"f\", arrow := 1 }, [2] the level], body [[2] the level, [0] parameter `f`, [0] function value { base := Cleap.Bridge.Regions.FnBase.param \"f\", arrow := 1 }])"]
-/
#guard_msgs in
#eval return [verdictLine (← against ``mutLetFn.L `Cleap.Bridge.V10Tests.letFn),
  verdictLine (← against ``mutY9.L `Cleap.Tests.Sharing.y9),
  verdictLine (← against ``mutY7.L `Cleap.Tests.Sharing.y7),
  verdictLine (← validateBody ``Cleap.Tests.Sharing.y8.L (← oldAttribution)),
  verdictLine (← against ``mutFoldl.G `Cleap.Tests.RegressFuns.foldl)]

/-! ## T3: J6's three, before and after

Before step V19 (main at b5da21f, `/mnt/project-files/v19/norec-before.txt`): `List.foldl.G`,
`RegressFuns.foldl.G` and `Admissible.apps.G` had no record (a site handed to a function value with
no name). After: -/

/--
info: ["accepts", "accepts", "has no record (unknown receiver `head_1`)",
  "refuses (the use at [0] in the unit's body is inside a function value handed to `List.L.cons`, whose calls of it are not modelled)"]
-/
#guard_msgs in
#eval return [verdictLine (← validateDecl ``List.foldl.G),
  verdictLine (← validateDecl ``Cleap.Tests.RegressFuns.foldl.G),
  verdictLine (← validateDecl ``Cleap.Tests.Admissible.apps.G),
  verdictLine (← validateDecl ``Cleap.Tests.Admissible.queryChoice.L)]

/-! ## P6: a parameter's later arrow at instantiation -/

#guard_msgs(drop info) in
#logic_summary Cleap.Bridge.V18Lams.apply2

-- `apply2`'s summary hands arrow 0 of `f` the site `[0]` and arrow 1 the site `[1]`. A lifted
-- lambda of two arrows draws its body's sites from its last supply (`useTwoArg`'s lambda), so its
-- summary belongs to arrow 1 (Fable's ruling P6). The instantiation of step V13.5 binds a supplied
-- summary at the parameter's delegation, arrow 0, and knows no arrows: it refuses a delegation to a
-- later arrow rather than bind the summary at the wrong one.
/--
info: ([{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param "f") },
  { ident := [1],
    path := [1],
    kind := Cleap.Bridge.Regions.UseKind.delegate
              (Cleap.Bridge.Regions.Callee.value { base := Cleap.Bridge.Regions.FnBase.param "f", arrow := 1 }) }],
 false)
-/
#guard_msgs in
#eval return (Cleap.Bridge.V18Lams.apply2.summary,
  instantiate (envOf [] [("f", ([], Cleap.Bridge.V18Lams.useTwoArg.lam0.summary))])
    Cleap.Bridge.V18Lams.apply2.summary |>.toOption |>.isSome)

end Cleap.Bridge.V19Tests
