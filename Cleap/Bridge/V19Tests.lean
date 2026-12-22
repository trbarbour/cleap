import Cleap.Bridge.V18Fixtures
import Cleap.Bridge.V18Lams
import Cleap.Bridge.PairGenTests
import Cleap.Tests.Admissible
import Cleap.Tests.Boundaries
import Cleap.Tests.RegressCore
import Cleap.Tests.RegressFuns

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
* **T4** (V19.4): D1's invocations on small inputs, J7 failing for a recursion that hands its
  recursive call its own supply; D2 on a generated matcher, a continuation duplicated within one
  alternative (J8 fails, separated by two instantiations of `c₁`) and two exclusive alternatives
  that each call it once (J8 holds).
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



/-! ## Review of PR 275

Two holes Codex found in the first reading, each with its regression:

* **Lambda references renumbered with their scopes.** The lifter numbers lambdas across the whole
  lift run, the reader per body; `renumberLams` now maps a reference `lam i` (through choices) as
  it maps a scope. `V18Lams.rnB` is the second unit of a mutual group whose first unit, `rnA`, has a lambda
  of its own; `rnB`'s `let`-bound lambda is the run's second lambda.
* **A choice between locals.** `V18Lams.chooseParams` (`f <|> g`, two parameters) and
  `V18Lams.chooseLets` (two `let`-bound lambdas): the reader now resolves a bare local in a
  choice's alternative as it resolves an application, so both validate (before: no record). `V18Lams.letInLet`: a `let` value
  that is a `let` ending in a bare local; the lifter resolves the local (before: unknown receiver).
  `V18Lams.aliasParam` (`let h := f; h 0`): a parameter's first arrow is one form, a delegation
  to the parameter, through an alias too (`valueCallee`). `V18Lams.letRedex`: a `let` bound to a
  redex whose body is a lambda names that lambda.
* **A supply captured by an under-applied call** (a soundness finding): `mutCapture.L` binds
  `g (site 0 s)` and runs it twice; refused, since an application that stops after a supply is
  read crossed. `mutCaptureRet.L` does the same with a lifted call that still owes its argument
  (`retShared.L lvl (site 0 s)`): not validated (the bound value names no receiver). `mutCaptureVal.L`: the same after a
  value argument (`twiceF.L lvl (site 0 s) f`). An application that has fed a supply completes its
  group only if its remaining type starts a new arrow, or is no function.
* **A supply handed to a chosen function value must be a scope's.** `mutSpine.L` applies a choice
  between function values to the closed supply `[]`; the reader refuses it, as the ordinary walk
  refuses a closed supply handed to any receiver. -/

/-- **Captured-supply mutant** (review of PR 275, a soundness finding): `compose`'s body with the
parameter's supply handed alone and the under-applied call `h` run twice. The arrow is fed once,
so the record's one delegation matches; but `g` runs twice with the same supply. An application
that stops after a supply is read crossed (`endsMidArrow`). -/
def mutCapture.L (_lvl : Nat) (s : Supply) (g : Supply → N.L → N.L) (x : N.L) : N.L :=
  let h := g (Cleap.Supply.site 0 s)
  h (h x)

/-- **Captured-supply mutant through a lifted call** (review of PR 275): `retShared`'s level called
at its own supply but not its argument, bound, and run twice; its shared choice would be allocated
twice at one supply. -/
def mutCaptureRet.L (lvl : Nat) (s : Supply) (x : N.L) : Prod.L N.L N.L :=
  let h := Cleap.Bridge.V18Lams.retShared.L lvl (Cleap.Supply.site 0 s)
  Prod.L.mk (h x (Cleap.Supply.site 1 s) x) (h x (Cleap.Supply.site 2 s) x)

/-- **Captured-supply mutant after a value argument** (review of PR 275): `twiceF`'s level given
its supply and its function but not its number, bound, and run twice. -/
def mutCaptureVal.L (lvl : Nat) (s : Supply) (x : N.L) : N.L :=
  let h := Cleap.Bridge.V10Tests.twiceF.L lvl (Cleap.Supply.site 0 s)
    (fun s' y => Cleap.choice2 (Cleap.Supply.idAt 0 s') (fun _ => y.succ) fun _ => N.L.zero)
  h (h x)

open KicsLean.NonDet in
/-- **Spine mutant**: `y9`'s choice applied directly, its supply the closed `[]`. -/
def mutSpine.L (_lvl : Nat) (s : Supply) : Prod.L N.L N.L :=
  Prod.L.mk (Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ (_ : Supply) (x : N.L) => x)
    (fun _ _ x => x.succ) [] N.L.zero) N.L.zero


-- `rnB`'s record names its lambda `lam 1` (the run's second; `rnA`'s is `lam 0`); the reader, per
-- body, reads it as its first. Before the fix `rnB.G` was refused as a mismatch.
/--
info: ["accepts", "accepts", "accepts", "accepts", "accepts", "accepts", "accepts", "accepts", "accepts",
  "refuses (the validator cannot read the body: a supply not built from a scope's by literal sites is handed to a choice between function values:\n  [])",
  "refuses (the use at [0] in the unit's body is inside a function value bound by `let h`, which may be applied more than once)",
  "accepts", "has no record (unknown receiver `h`)",
  "refuses (the use at [0] in the unit's body is inside a function value bound by `let h`, which may be applied more than once)"]
-/
#guard_msgs in
#eval return [verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.rnA.G),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.rnB.G),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.chooseParams.L),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.chooseLets.L),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.letInLet.L),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.aliasParam.L),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.letRedex.L),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.choicePartial.L),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.useRetUnderLet.L),
  verdictLine (← against ``mutSpine.L `Cleap.Tests.Sharing.y9),
  verdictLine (← against ``mutCapture.L `Cleap.Bridge.V18Lams.compose),
  verdictLine (← validateDecl ``Cleap.Bridge.V18Lams.useRetShared.L),
  verdictLine (← against ``mutCaptureRet.L `Cleap.Bridge.V18Lams.useRetShared),
  verdictLine (← against ``mutCaptureVal.L `Cleap.Bridge.V10Tests.useTwice)]

/-! ## V20.0: lambda numbering across units, and a supply's owner (doc/TASK-V20.md W1, W2)

**W1.** `V18Lams.rcB` is the second unit of a mutual group whose first unit, `rcA`, has a lambda of
its own; `rcB` hands a supply to its `let`-bound lambda directly and one to a choice between that
lambda and a second. Its record validates (the renaming is one map on scopes and references). Three
mutants of the record, each refused: the direct receiver swapped to the earlier unit's lambda; the
same in the choice's arm; and the scope's index swapped with the references left alone (index
right, scope wrong).

**W2.** A supply handed to a chosen function value: the closed `[]` at the second arrow, after a
legal first (`mutSpine2.L`), is refused with the supply (its owner is established: nothing); a
projection of a parameter (`mutOwner.L`), whose owner the reader cannot establish, gives no record
with its reason. -/

/-- The record with `f` applied to every function value's base a use delegates to. -/
def mapRefs (f : FnBase → FnBase) (r : Record) : Record :=
  let g : Use → Use := fun u => match u.kind with
    | .delegate (.value v) => { u with kind := .delegate (.value { v with base := f v.base }) }
    | _ => u
  { unit := r.unit.map g, lams := r.lams.map fun (i, s) => (i, s.map g) }

/-- A direct reference `lam a` (not inside a choice) made `lam b`. -/
def swapDirect (a b : Nat) : FnBase → FnBase
  | .lam i => if i == a then .lam b else .lam i
  | x => x

/-- A reference `lam a` inside a choice's arm made `lam b`. -/
def swapInChoice (a b : Nat) : FnBase → FnBase
  | .choice n x y => .choice n (Cleap.Meta.PairGen.renumberBase (fun i => if i == a then b else i) x)
      (Cleap.Meta.PairGen.renumberBase (fun i => if i == a then b else i) y)
  | x => x

/-- The record with scope `a`'s index made `b`, its references left alone. -/
def relabelScope (a b : Nat) (r : Record) : Record :=
  { r with lams := r.lams.map fun (i, s) => (if i == a then b else i, s) }

/-- A verdict without its reason. -/
def shortVerdict : Verdict → String
  | .accept => "accepts"
  | .refuse _ => "refuses"
  | .noRecord c => s!"has no record ({c.text})"

-- `rcB`'s lambdas are the run's second and third (`rcA`'s is `lam 0`); its direct receiver is
-- `lam 1`, its choice receiver `choice 4 (lam 1) (lam 2)`.
/-- info: ([1, 2], true, true) -/
#guard_msgs in
#eval do
  let r : Record ← recordOf `Cleap.Bridge.V18Lams.rcB
  let direct : UseKind := .delegate (.value { base := .lam 1, arrow := 0 })
  let chosen : UseKind := .delegate (.value { base := .choice 4 (.lam 1) (.lam 2), arrow := 0 })
  return (r.lams.map (fun (l : Nat × Summary) => l.1), r.unit.any (·.kind == direct), r.unit.any (·.kind == chosen))

-- W1: the record validates; swapping the direct receiver, or the choice's arm, to the earlier
-- unit's lambda is refused, and so is swapping the scope's index with the references unchanged.
/-- info: ["accepts", "refuses", "refuses", "refuses"] -/
#guard_msgs in
#eval do
  let r ← recordOf `Cleap.Bridge.V18Lams.rcB
  let D := ``Cleap.Bridge.V18Lams.rcB.G
  return [shortVerdict (← validateDecl D),
    shortVerdict (← validateBody D (mapRefs (swapDirect 1 0) r)),
    shortVerdict (← validateBody D (mapRefs (swapInChoice 1 0) r)),
    shortVerdict (← validateBody D (relabelScope 1 0 r))]

open KicsLean.NonDet in
/-- **W2 mutant, a later arrow**: a choice between two-arrow function values applied to a legal
supply at its first arrow and the closed `[]` at its second. -/
def mutSpine2.L (_lvl : Nat) (s : Supply) : Prod.L N.L N.L :=
  Prod.L.mk (Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ (_ : Supply) (x : N.L) (_ : Supply) (_ : N.L) => x)
    (fun _ _ x _ _ => x.succ) (Cleap.Supply.site 1 s) N.L.zero [] N.L.zero) N.L.zero

open KicsLean.NonDet in
/-- **W2 mutant, an unknown owner**: the supply handed to the chosen value is a parameter's
projection. -/
def mutOwner.L (_lvl : Nat) (s : Supply) (p : Supply × Nat) : Prod.L N.L N.L :=
  Prod.L.mk (Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ (_ : Supply) (x : N.L) => x)
    (fun _ _ x => x.succ) p.1 N.L.zero) N.L.zero

-- W2: a closed supply at a later arrow is refused with the supply; an unknown owner gives no
-- record, with its reason.
/--
info: ["refuses (the validator cannot read the body: a supply not built from a scope's by literal sites is handed to a choice between function values:\n  [])",
  "has no record (a supply whose owner is unknown, from `p`)"]
-/
#guard_msgs in
#eval return [verdictLine (← against ``mutSpine2.L `Cleap.Tests.Sharing.y9),
  verdictLine (← against ``mutOwner.L `Cleap.Tests.Sharing.y9)]

/-! ## T4: J7 and J8 (V19.4)

D1: on `2` the recursion invokes its step at depths `0` and `1`, at `s` and `0 :: s`; through a
choice the two alternatives' invocations at one depth are exclusive and share a supply. J7 is not
vacuous: a recursion whose recursive call kept the caller's supply (`sameSupply`) breaks it. -/

open AllocRec (deep)

example (n : Nat) (s : List Nat) : Invoked n s (.succ (.succ .zero)) [] 0 n s (.succ .zero) := .here
example (n : Nat) (s : List Nat) : Invoked n s (.succ (.succ .zero)) [] 1 n (0 :: s) .zero :=
  .deeper .here

-- Exclusive alternatives at one depth: same supply, paths that are not prefixes of each other.
example (n : Nat) (s : List Nat) (i : KicsLean.ID) :
    let x : KicsLean.N.L := .choice i [0, 1] fun | 0 => .succ .zero | _ => .succ (.succ .zero)
    Invoked n s x [0] 0 n s .zero ∧ Invoked n s x [1] 0 n s (.succ .zero) ∧ ¬ ([0] <+: [1]) :=
  ⟨.alt .here, .alt .here, by decide⟩

/-- A recursion whose step at depth `1` received the caller's own supply, as a recursive call that
was handed `s` instead of `0 :: s` would. -/
def sameSupply (s π : List Nat) (k : Nat) (s' : List Nat) : Prop := π = [] ∧ k ≤ 1 ∧ s' = s

theorem sameSupply_not_J7 : ¬ J7 [1] sameSupply := by
  intro h
  rcases h (s := []) (π₁ := []) (π₂ := []) (k₁ := 0) (k₂ := 1) (s₁ := []) (s₂ := [])
    ⟨rfl, by decide, rfl⟩ ⟨rfl, by decide, rfl⟩ (List.prefix_refl _) with
    ⟨-, h, -⟩ | ⟨r₁, r₂, h₁, h₂, hd⟩
  · cases h
  · simp only [List.append_nil] at h₁ h₂
    subst h₁ h₂
    exact (hd 1 (by decide) 1 (by decide) []).run (.prog [1]) ⟨[], rfl⟩ ⟨[], rfl⟩

example : J7 [1, 2] (recInv 3 (.succ (.succ (.succ .zero)))) := recLS_J7 (by decide) _ _

/-! D2: a generated matcher (`caseRec`'s `M1`, by `rfl`) satisfies J8 at every fuel and scrutinee.
`dupM` calls `c₁` twice within one alternative: no match tree is filled into it for every
continuation, and two instantiations of `c₁` (identity, successor) separate. `exclM` calls `c₁`
once in each of two exclusive alternatives: J8 holds. -/

open AtomPairedGen (IsCaseG IsCaseL)
open PairGenTests

example (n : Nat) (x : N.L) : J8 (caseRec.M1.L n) x := by
  have hL : IsCaseL caseRec.M1.L caseRec.M1.G := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hG : IsCaseG caseRec.M1.G := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  exact caseL_j8 hL hG n x

/-- A matcher whose successor alternative calls its continuation on its own result. -/
def dupM (c : Unit → N.L) (c₁ : N.L → N.L) : N.L → N.L
  | .succ y => c₁ (c₁ y)
  | _ => c ()

theorem dupM_not_J8 : ¬ J8 dupM (.succ .zero) := by
  rintro ⟨T, hT⟩
  have h₁ := hT (fun _ => .fail) id
  have h₂ := hT (fun _ => .fail) .succ
  cases T with
  | call1 y =>
    simp only [dupM, MatchTree.fill, id] at h₁ h₂
    subst h₁; cases h₂
  | _ => simp only [dupM, MatchTree.fill, id] at h₁ <;> cases h₁

/-- A matcher whose successor alternative is a choice of two alternatives, each calling once. -/
def exclM (i : KicsLean.ID) (c : Unit → N.L) (c₁ : N.L → N.L) : N.L → N.L
  | .succ y => .choice i [0, 1] fun | 0 => c₁ y | 1 => c₁ y | _ => .fail
  | _ => c ()

theorem exclM_J8 (i : KicsLean.ID) : J8 (exclM i) (.succ .zero) :=
  ⟨.choice i [0, 1] (fun | 0 => .call1 .zero | 1 => .call1 .zero | _ => .fail), fun c c₁ => by
    simp only [exclM, MatchTree.fill]
    congr 1; funext j; rcases j with _ | _ | j <;> rfl⟩

/-- info: 'Cleap.Bridge.Regions.recLS_J7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms recLS_J7

/-- info: 'Cleap.Bridge.Regions.recLS_fresh_disj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms recLS_fresh_disj

/-- info: 'Cleap.Bridge.Regions.caseL_j8' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms caseL_j8

/-- info: 'Cleap.Bridge.Regions.caseL_j8_regions' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms caseL_j8_regions

/-- info: 'Cleap.Bridge.Regions.FnRef.render_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms FnRef.render_injective

end Cleap.Bridge.V19Tests
