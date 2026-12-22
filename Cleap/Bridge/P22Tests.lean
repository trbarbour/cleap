import Cleap.Bridge.P21Tests
import Cleap.Bridge.V22CallRead
import Cleap.Bridge.V22Lams
import Cleap.Tests.Boundaries

/-!
# Cleap.Bridge.P22Tests: a returned function by its call, a match by what it inspects (step P22)

doc/TASK-P22.md T1–T5. Test module.

* **T1 (R1, R2).** Two calls of one callee whose results are exchanged in the body: the validator
  accepts by callee, as before this step, and refuses by call.
* **T2 (R3).** One result used at two sites is one function; two calls that return one argument give
  that argument; a call in each arm of a selection is a call of its own. A call added elsewhere in a
  body doesn't move the others.
* **T3 (R5, R6, R7).** Matches told apart in a reason: two on one expression, two on one text at
  different variables, nested, and two made by one macro.
* **T4 (R6, R8).** Renaming changes the shown text only; step P20's comparison with the text and the
  calls erased; an injected failure and its retry.
* **T5 (R4).** The lifter's record and the independent reading of step V22 (`V22CallRead`) agree on
  every keyed unit in scope. `#calls_agree` prints how many functions it compared.
-/

namespace Cleap.Bridge.P22Tests

open Lean Elab Command Meta Cleap.Meta
open Cleap.Std (N)
open Cleap.Bridge.P20Tests (rowOf checkErased expectShown)
open Cleap.Bridge.P21Tests (conts sitesOf expectConts identity)
open Cleap.Meta.PairGen (CallUse callsOfRun findRecord recordOfRun validateBody validateDecl)
open Cleap.Bridge.V22Lams

/-! ## The second reading (R4) -/

/-- What the comparison of one body found. -/
structure Agreement where
  /-- Sites whose function both readings name, and it is one. -/
  same : Nat := 0
  /-- Sites whose function the reading of step V22 doesn't name. -/
  unknown : Nat := 0
  faults : Array String := #[]
  deriving Inhabited

/-- Compares the calls that a body's record names with the reading of step V22. -/
def agreement (D : Name) : MetaM Agreement := do
  let .ok (k, rec) ← findRecord D | return {}
  let mine := callsOfRun k.unit rec
  if mine.isEmpty then return {}
  let (P, uses) ← try V22CallRead.readProg D
    catch _ => return { unknown := mine.size }
  let binders := (← getConstInfo D).type.getForallBinderNames
  let ρ : V22Calls.Env := (List.range binders.length).map fun k => some ⟨.input k, 0⟩
  let mut out : Agreement := {}
  -- the place of each lambda met, which has to be one place, and another for another lambda
  let mut lams : Array (Nat × List Nat) := #[]
  for u in mine do
    let some use := uses.find? (·.path == u.path)
      | out := { out with faults := out.faults.push s!"{D}: {u.path} is read by neither" }
    let some ref := use.ref | out := { out with unknown := out.unknown + 1 }
    let v? := V22Calls.eval P (2 * P.length + 32) [] D.toString ρ ref
    let v' : Option (V22Calls.Origin × Nat) := v?.map fun v => (v.origin, v.arrow)
    let ok? : Option Bool ← match u.fn.base, v' with
      | .ret _ (.at D' pl), some (.made inv _ p, _) =>
        -- made in the call, or in one of its arguments
        pure <| some <| D' == D && match inv.getLast? with
          | some c => c == ⟨D.toString, pl⟩
          | none => pl.isPrefixOf p
      | .ret _ (.at D' pl), none => pure <| some (D' == D && ref.base == .ret pl)
      | .ret .., _ => pure (some false)
      | .param x, some (.input i, j) => pure (some ((binders[i]?.map toString) == some x && j == u.fn.arrow))
      | .lam i, some (.made [] _ p, j) => do
        let known := lams.filter fun (i', p') => i' == i || p' == p
        lams := lams.push (i, p)
        pure (some (known.all (· == (i, p)) && j == u.fn.arrow))
      | _, none => pure none
      | _, _ => pure (some false)
    match ok? with
    | some true => out := { out with same := out.same + 1 }
    | none => out := { out with unknown := out.unknown + 1 }
    | some false =>
      out := { out with faults := out.faults.push s!"{D}: the site {u.path} goes to \
        {PairGen.fnText u.fn.base} in the record, and step V22 reads {v?.map V22CallRead.valText}" }
  return out

/-- `#calls_agree`: the record of every keyed body in scope against the reading of step V22. A
disagreement is an error; the counts are printed. -/
elab "#calls_agree" : command => liftTermElabM do
  let mut all : Agreement := {}
  let mut bodies := 0
  let mut unplaced := 0
  for (D, _) in (recordKeyExt.getState (← getEnv)).toList do
    let a ← agreement D
    if a.same + a.unknown + a.faults.size > 0 then bodies := bodies + 1
    all := { same := all.same + a.same, unknown := all.unknown + a.unknown, faults := all.faults ++ a.faults }
    if let .ok (k, rec) ← findRecord D then
      unplaced := unplaced + (rec.sites.filter fun r => r.unit == k.unit && match r.kind with
        | .applyFn f => f.base.calls.any fun | .at .. => false | _ => true
        | _ => false).size
  unless all.faults.isEmpty do throwError m!"{"\n".intercalate all.faults.toList}"
  unless unplaced == 0 do throwError "{unplaced} calls have no place"
  logInfo m!"{bodies} bodies hand {all.same + all.unknown} sites to functions that calls returned: \
    both readings name {all.same}, and agree; step V22's doesn't name {all.unknown}"

/-! ## T1: results exchanged -/

/-- Two calls of `keep`, each result used once. -/
@[logic] def two (a : N) : N × N :=
  let g := keep a
  let h := keep (N.succ a)
  (g a, h N.zero)

/-- `two`'s body with the results of its calls exchanged where they are used. -/
def exchanged (lvl : Nat) (s : KicsLean.Supply) (a : Cleap.Std.N.L) : _root_.Prod.L Cleap.Std.N.L Cleap.Std.N.L :=
  let g := keep.L lvl (Cleap.Supply.site 0 s) a
  let h := keep.L lvl (Cleap.Supply.site 1 s) (.succ a)
  .mk (h (Cleap.Supply.site 2 s) a) (g (Cleap.Supply.site 3 s) .zero)

/-- The verdicts on body `D` against the record of `src`: by callee, as before step P22, and by call. -/
def verdicts (D src : Name) : MetaM (String × String) := do
  let .ok (k, rec) ← findRecord src | throwError "no record of {src}"
  let .ok r := recordOfRun k.unit rec | throwError "no summary of {src}"
  let moved := rec.mapCalls fun | .at _ pl => .at D pl | c => c
  let text : PairGen.Verdict → String
    | .accept => "accepts"
    | .refuse why => s!"refuses: {why}"
    | .noRecord c => s!"no record: {c.text}"
  return (text (← validateBody D r rec.consumers),
    text (← validateBody D r rec.consumers (callsOfRun k.unit moved)))

/-- info: accepts -/
#guard_msgs in
run_cmd liftTermElabM do logInfo (← verdicts ``exchanged ``two.L).1

/--
info: refuses: the site [2] goes to the function the call of `Cleap.Bridge.V22Lams.keep.L` at [0] returns (arrow 0) in the record, and to the function the call of `Cleap.Bridge.V22Lams.keep.L` at [1, 0] returns (arrow 0) in the body
-/
#guard_msgs in
run_cmd liftTermElabM do logInfo (← verdicts ``exchanged ``two.L).2

run_cmd liftTermElabM do
  unless (← verdicts ``two.L ``two.L) == ("accepts", "accepts") do throwError "T1: two"

/-! ## T2: one function, or two -/

/-- A call in each arm of a selection. -/
@[logic] def arms (x a : N) : N := match x with
  | .zero => keep a a
  | .succ p => keep a p

/-- One result handed on, and applied at two sites through another name. -/
@[logic] def alias (a : N) : N × N :=
  let g := keep a
  let h := g
  (g a, h a)

/-- `two` with another call of `keep` in the last component: the two calls keep their places. -/
@[logic] def twoMore (a : N) : N × (N × N) :=
  let g := keep a
  let h := keep (N.succ a)
  (g a, h N.zero, keep a a)

/-- What the record of a body names, by site. -/
def recorded (D : Name) : MetaM (List String) := do
  let .ok (k, rec) ← findRecord D | return []
  return (callsOfRun k.unit rec).toList.map fun u =>
    ((s!"{u.path}: {PairGen.fnText u.fn.base}, arrow {u.fn.arrow}").replace "Cleap.Bridge.V22Lams." "").replace
      "Cleap.Tests.Boundaries." ""

/-- Checks what a body's record names, and that the validator accepts it. -/
def expectCalls (D : Name) (expected : List String) : MetaM Unit := do
  let got ← recorded D
  unless got == expected do throwError "{D}:\n{"\n".intercalate got}"
  unless (← validateDecl D) == .accept do throwError "{D}: {repr (← validateDecl D)}"

run_cmd liftTermElabM do
  let by_ (site : Nat) (c : String) (pl : List Nat) (arrow : Nat := 0) :=
    s!"[{site}]: the function the call of `{c}.L` at {pl} returns, arrow {arrow}"
  -- one result at two sites, under one name or two
  expectCalls ``oneResult.L [by_ 1 "keep" [0], by_ 2 "keep" [0]]
  expectCalls ``alias.L [by_ 1 "keep" [0], by_ 2 "keep" [0]]
  -- a call in each arm
  expectCalls ``arms.G [by_ 1 "keep" [2, 0], by_ 3 "keep" [3, 0]]
  -- another call later in the body moves no place
  expectCalls ``two.L [by_ 2 "keep" [0], by_ 3 "keep" [1, 0]]
  expectCalls ``twoMore.L [by_ 2 "keep" [0], by_ 3 "keep" [1, 0], by_ 5 "keep" [1, 1, 3, 3]]
  -- an argument that comes back keeps its origin, whichever call returned it, through a chain too
  expectCalls ``oneArgument.L ["[1]: lambda 0, arrow 0", "[2]: lambda 0, arrow 0"]
  expectCalls ``twoArguments.L ["[2]: lambda 0, arrow 0", "[3]: lambda 1, arrow 0"]
  expectCalls ``chained.L ["[1]: lambda 0, arrow 0", "[2]: parameter `f`, arrow 0"]
  -- one written in the call has no other name: the call's
  expectCalls ``Cleap.Tests.Boundaries.sharedForward.L
    [by_ 0 "forward" [0], by_ 1 "forward" [0] 1, by_ 2 "forward" [0] 1]
  expectCalls ``Cleap.Tests.Boundaries.separateForward.L
    [by_ 0 "forward" [2], by_ 1 "forward" [2] 1, by_ 2 "forward" [3], by_ 3 "forward" [3] 1]

/-! ## T5: the two readings agree -/

run_cmd liftTermElabM do
  for D in [``two.L, ``twoMore.L, ``alias.L, ``arms.G, ``oneResult.L, ``twoClosures.L, ``oneArgument.L,
      ``twoArguments.L, ``prefixed.L, ``chained.L, ``Cleap.Tests.Boundaries.separateForward.L] do
    let a ← agreement D
    unless a.same ≥ 2 && a.unknown == 0 && a.faults.isEmpty do
      throwError "T5: {D}: {a.same}, {a.unknown}, {a.faults}"

-- Every keyed body in scope; the counts depend on the imports, so they aren't checked in.
#calls_agree

/-! ## T3: matches told apart -/

/-- Two matches on one expression. -/
@[logic] def same (f : N → N) (x : N) : N × N :=
  (match f x with
    | .zero => x
    | .succ p => f p,
   match f x with
    | .zero => .zero
    | .succ q => f q)

/-- `same` with every variable renamed (T4). -/
@[logic] def sameR (g : N → N) (y : N) : N × N :=
  (match g y with
    | .zero => y
    | .succ r => g r,
   match g y with
    | .zero => .zero
    | .succ s => g s)

/-- Two matches on one text, at different variables; and one on another text. -/
@[logic] def shadow (f : N → N) (x : N) : N × N × N :=
  let y := f x
  (match y with
    | .zero => x
    | .succ p => f p,
   let y := f y
   match y with
    | .zero => x
    | .succ p => f p,
   match f y with
    | .zero => x
    | .succ p => f p)

/-- Two matches, one inside the other's alternative. -/
@[logic] def inner (f : N → N) (x : N) : N := match f x with
  | .zero => .zero
  | .succ _ => match f x with
    | .zero => x
    | .succ d => f d

local macro "both% " t:term:max z:term:max : term =>
  `((match $t:term with | N.zero => $z | N.succ _ => N.zero, match $t:term with | N.zero => $z | N.succ q => N.succ q))

/-- Two matches made by one macro. -/
@[logic] def byMacro (f : N → N) (x : N) : N × N := both% (f x) x

run_cmd do
  let me := `Cleap.Bridge.P22Tests
  let expect (d : Name) (which : String) (pats : List String) : CommandElabM Unit :=
    expectConts (me ++ d ++ `L) <| pats.map fun p =>
      s!"the branch `{p}` of the {which} in `{me ++ d.getPrefix}`"
  expect `same.M1 "first match on `f x`" ["zero", "succ p"]
  expect `same.M2 "second match on `f x`" ["zero", "succ q"]
  expect `shadow.M1 "first match on `y`" ["zero", "succ p"]
  expect `shadow.M2 "second match on `y`" ["zero", "succ p"]
  expect `shadow.M3 "match on `f y`" ["zero", "succ p"]
  expect `inner.M1 "first match on `f x`" ["zero", "succ _"]
  expect `inner.M2 "second match on `f x`" ["zero", "succ d"]
  -- R7: a match's position is in the definition's elaborated value, where the two matches of a macro
  -- are two subterms, so no position is shared.
  expect `byMacro.M1 "first match on `f x`" ["zero", "succ _"]
  expect `byMacro.M2 "second match on `f x`" ["zero", "succ _"]
  let one ← sitesOf (me ++ `byMacro.M1.L)
  let other ← sitesOf (me ++ `byMacro.M2.L)
  unless one.length == 2 && other.length == 2 && one.all (!other.contains ·) do throwError "T3: byMacro"
  -- A reason shows it, with the coordinate beside it.
  expectShown (me ++ `same.M2.L) s!"the branch `zero` of the second match on `f x` in `{me}.same` (local "

/-! ## T4: the text decides nothing -/

run_cmd do
  let me := `Cleap.Bridge.P22Tests
  for m in [`M1.L, `M2.L, `L] do
    let r ← rowOf (me ++ `same ++ m)
    let r' ← rowOf (me ++ `sameR ++ m)
    unless r.params.map identity == r'.params.map identity do throwError "T4: the origins of {m} differ"
    unless r != r' do throwError "T4: the text of {m} is the same"
  expectConts (me ++ `sameR.M2.L) [s!"the branch `zero` of the second match on `g y` in `{me}.sameR`",
    s!"the branch `succ s` of the second match on `g y` in `{me}.sameR`"]
  -- The same match under another text is the same origin.
  let site : SourceMatch := { decl := `f, pos := .root }
  let text (t : String) : MatchText := { scrutinee := t, ordinal := 0, total := 1 }
  unless (BinderOrigin.branch site #[] #[] false 0 (some (text "x"))).same
      (.branch site #[] #[] false 0 (some (text "y"))) do throwError "T4: the text is compared"

namespace Plain

def same (f : N → N) (x : N) : N × N :=
  (match f x with
    | .zero => x
    | .succ p => f p,
   match f x with
    | .zero => .zero
    | .succ q => f q)
def keep (x : N) : N → N := let c := N.succ x; fun _ => c
def two (a : N) : N × N :=
  let g := keep a
  let h := keep (N.succ a)
  (g a, h N.zero)
def pass (f : N → N) : N → N := f
def back (f : N → N) (a : N) : N × N := (pass f a, pass f N.zero)

end Plain

/-- The calls that the record of `Plain.two` names. -/
def callsOfTwo : CommandElabM (List CallOcc) := do
  let some r := findIn liftSummaryExt (← getEnv) ``Plain.two | return []
  return r.calls.toList

-- Step P20's comparison: with the texts and the calls erased, the same declarations and reasons.
run_cmd do
  for d in [``Plain.keep, ``Plain.pass] do
    checkErased d
    unless ← liftGroup d do throwError "T4: {d}"
  for d in [``Plain.same, ``Plain.two, ``Plain.back] do checkErased d
  let s ← get
  discard <| withScope (fun sc => { sc with opts := Atomic.cleap.test.eraseOrigins.set sc.opts true })
    (liftGroup ``Plain.two)
  let calls ← callsOfTwo
  let verdict ← liftTermElabM <| validateDecl (``Plain.two ++ `L)
  set s
  unless calls == [.unplaced, .unplaced] do throwError "T4: erased, {repr calls}"
  unless verdict == .accept do throwError "T4: erased, {repr verdict}"

-- An injected failure leaves neither record nor text, and the retry writes them.
run_cmd do
  let s ← get
  let failed ← try
      discard <| withScope (fun sc => { sc with opts := Atomic.cleap.test.injectFailure.set sc.opts true })
        (liftGroup ``Plain.two)
      pure false
    catch e => pure (((← e.toMessageData.toString).splitOn Atomic.injectedMarker).length > 1)
  modify fun st => { st with messages := s.messages }
  unless failed do throwError "the injected failure was not reported"
  let L := ``Plain.two ++ `L
  unless !(← getEnv).contains L && (← callsOfTwo).isEmpty do throwError "{L} survived the rollback"
  unless ← liftGroup ``Plain.two do throwError "the retry failed"
  unless (← callsOfTwo) == [.at L [0], .at L [1, 0]] do throwError "the retry: {repr (← callsOfTwo)}"

end Cleap.Bridge.P22Tests
