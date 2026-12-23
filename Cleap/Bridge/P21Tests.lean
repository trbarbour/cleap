import Cleap.Bridge.P20Tests

/-!
# Cleap.Bridge.P21Tests: a match's continuation named by its alternative (step P21)

doc/TASK-P21.md T1–T3. Test module; T4 is a table over the whole tree, in the report.

* **T1 (R1, R2, R3).** The continuations of a two-way and a three-way match, of nested matches, of
  matches with a wildcard, and of matches where the compiled match decides on one value before the
  other, so that a continuation stands for several alternatives: ambiguous, and all of them named.
  A continuation of the walk's reason is shown the same way, with its coordinate beside it.
* **T2 (R3).** Renaming the pattern variables changes the shown text and nothing else.
* **T3 (R4).** Step P20's comparison (`P20Tests.checkErased`) on these fixtures, and the injected
  failure of the command touched (`@[logic]`), with its retry.
-/

namespace Cleap.Bridge.P21Tests

open Lean Elab Command Meta Cleap.Meta
open Cleap.Std (N)
open Cleap.Bridge.P20Tests

/-! ## Fixtures -/

@[logic] def way2 (f : N → N) (x : N) : N := match f x with
  | .zero => x
  | .succ p => f p

/-- The third alternative answers to two nested decisions. -/
@[logic] def way3 (f : N → N) (x : N) : N := match f x with
  | .zero => .zero
  | .succ .zero => x
  | .succ (.succ w) => f w

/-- `way3` with another name for its pattern variable (T2). -/
@[logic] def way3r (f : N → N) (x : N) : N := match f x with
  | .zero => .zero
  | .succ .zero => x
  | .succ (.succ other) => f other

/-- A match inside an alternative of another: two matches of the source, one generated matcher. -/
@[logic] def nested (f : N → N) (x : N) : N := match f x with
  | .zero => .zero
  | .succ c => match c with
    | .zero => x
    | .succ d => f d

/-- One alternative with two continuations. -/
@[logic] def wild (f : N → N) (x : N) : N := match f x with
  | .succ (.succ w) => w
  | _ => .zero

/-- The compiled match decides on `f x` first: under `zero` it hasn't told two alternatives apart. -/
@[logic] def pairs (f : N → N) (x : N) : N := match f x, f (f x) with
  | .zero, .zero => .zero
  | .zero, .succ b => b
  | .succ a, _ => a

/-! ## T1: the continuations of each generated matcher -/

/-- The origins of the continuations of a generated matcher, as shown. -/
def conts (d : Name) : CommandElabM (List String) := do
  return (← rowOf d).params.toList.filterMap fun
    | .known (.generated o .continuation i) => some (BinderOrigin.generated o .continuation i).render
    | .known o@(.branch ..) => some o.render
    | _ => none

/-- Checks the continuations of a generated matcher. -/
def expectConts (d : Name) (expected : List String) : CommandElabM Unit := do
  let got ← conts d
  unless got == expected do throwError "{d}:\n{"\n".intercalate got}"

/-- The matches a generated matcher's continuations come from. -/
def sitesOf (d : Name) : CommandElabM (List SourceMatch) := do
  return (← rowOf d).params.toList.filterMap fun
    | .known (.branch site ..) => some site
    | _ => none

run_cmd do
  let on (text f : String) := s!"of the match on `{text}` in `Cleap.Bridge.P21Tests.{f}`"
  let at' (f : String) := on (if f == "pairs" then "f x, f (f x)" else "f x") f
  expectConts ``way2.M1.L [s!"the branch `zero` {at' "way2"}", s!"the branch `succ p` {at' "way2"}"]
  expectConts ``way3.M1.L [s!"the branch `zero` {at' "way3"}", s!"the branch `succ zero` {at' "way3"}",
    s!"the branch `succ (succ w)` {at' "way3"}"]
  expectConts ``nested.M1.L [s!"the branch `zero` {at' "nested"}", s!"the branch `zero` {on "c" "nested"}",
    s!"the branch `succ d` {on "c" "nested"}"]
  expectConts ``wild.M1.L [s!"the branch `_` {at' "wild"}, for `zero`",
    s!"the branch `_` {at' "wild"}, for `succ` then `zero`", s!"the branch `succ (succ w)` {at' "wild"}"]
  expectConts ``pairs.M1.L [s!"generated continuation 0 {at' "pairs"}, for `zero`, of ambiguous " ++
      "alternative: `zero, zero` or `zero, succ b`", s!"the branch `succ a, _` {at' "pairs"}"]
  -- Once the second value is decided, nothing is ambiguous.
  expectConts ``pairs.M2.L [s!"the branch `zero, zero` {at' "pairs"}",
    s!"the branch `zero, succ b` {at' "pairs"}"]
  -- Two matches of one definition are told apart by position (and, since step P22, in the text).
  let [outer, inner₁, inner₂] ← sitesOf ``nested.M1.L | throwError "T1: nested"
  unless inner₁ == inner₂ && outer != inner₁ do throwError "T1: the matches of nested"
  -- A reason shows the branch, with the coordinate beside it.
  expectShown ``way3.M1.L s!"the branch `zero` {at' "way3"} (local "
  expectShown ``pairs.M1.L "of ambiguous alternative: `zero, zero` or `zero, succ b` (local "

/-! ## T2: the spelling of a pattern variable identifies nothing -/

/-- What identifies a parameter's origin, spellings left out. -/
def identity : OriginView → String
  | .known (.source b) => s!"source {b.pos}"
  | .known (.generated _ r i) => s!"{r.render} {i}"
  | .known (.branch site alts path split i _) =>
    s!"branch {site.pos} {alts.map (·.index)} {path} {split} {i}"
  | .ambiguous os => s!"ambiguous {os.size}"
  | .missing => "missing"

run_cmd do
  let env ← getEnv
  let mut texts : Nat := 0
  for (d, d') in [(``way3.M1.L, ``way3r.M1.L), (``way3.L, ``way3r.L)] do
    let r := (← rowOf d).params
    let r' := (← rowOf d').params
    unless r.map identity == r'.map identity do throwError "T2: the origins of {d} and {d'} differ"
    texts := texts + (r.zip r').foldl (init := 0) fun n (v, v') =>
      let same := ((showView v).replace "way3" "way3r") == showView v'
      if same then n else n + 1
    let final := fun n => (keysReasonOf env n).map ConnReason.cause
    unless (final d).isSome == (final d').isSome do throwError "T2: the reasons of {d} and {d'} differ"
    if let some a := final d then
      unless some (a.replace "way3" "way3r") == final d' do throwError "T2: the causes of {d} and {d'} differ"
  -- The one alternative with a variable is the one difference in the text.
  unless texts == 1 do throwError "T2: {texts} origins are shown differently"
  expectConts ``way3r.M1.L ((← conts ``way3.M1.L).map fun s =>
    (s.replace "way3" "way3r").replace "succ w" "succ other")

/-! ## T3: erased, everything else is the same; an injected failure leaves no origin -/

namespace Plain

def way3 (f : N → N) (x : N) : N := match f x with
  | .zero => .zero
  | .succ .zero => x
  | .succ (.succ w) => f w
def nested (f : N → N) (x : N) : N := match f x with
  | .zero => .zero
  | .succ c => match c with
    | .zero => x
    | .succ d => f d
def wild (f : N → N) (x : N) : N := match f x with
  | .succ (.succ w) => w
  | _ => .zero
def pairs (f : N → N) (x : N) : N := match f x, f (f x) with
  | .zero, .zero => .zero
  | .zero, .succ b => b
  | .succ a, _ => a

end Plain

run_cmd do
  for d in [``Plain.way3, ``Plain.nested, ``Plain.wild, ``Plain.pairs] do checkErased d

run_cmd do
  let s ← get
  let failed ← try
      discard <| withScope (fun sc => { sc with opts := Atomic.cleap.test.injectFailure.set sc.opts true })
        (liftGroup ``Plain.wild)
      pure false
    catch e => pure (((← e.toMessageData.toString).splitOn Atomic.injectedMarker).length > 1)
  let env ← getEnv
  modify fun st => { st with messages := s.messages }
  unless failed do throwError "T3: the injected failure was not reported"
  let m := ``Plain.wild ++ `M1.L
  if env.contains m || (originsOf? env m).isSome then throwError "T3: {m} survived the rollback"
  unless ← liftGroup ``Plain.wild do throwError "T3: the retry failed"
  unless (← sitesOf m).length == 3 do throwError "T3: the retry recorded {← conts m}"

end Cleap.Bridge.P21Tests
