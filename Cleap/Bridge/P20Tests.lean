import Cleap.Bridge.P19Tests

/-!
# Cleap.Bridge.P20Tests: the source of a lifted binder (step P20)

doc/TASK-P20.md T1–T5. Test module.

* **T1 (R1, R2, R4).** The origins of a lift's parameters: a renamed binder keeps its position and
  changes only its spelling; two parameters of one name, one shadowing the other, are told apart; a
  continuation the lifter puts before a parameter doesn't shift the parameter's origin; the units of
  a mutual group each name their own definition's binders.
* **T2 (R3).** Each fixture is lifted twice from one state, with origins and with origins erased
  (`cleap.test.eraseOrigins`): the same declarations, binder names included, the same proofs and the
  same reasons, their shown text aside. The report records the same comparison over the whole tree.
* **T3 (R5).** The fixtures of step P19's T3 now show their source names beside the coordinate; the
  renamed one shows its new name with the same classification.
* **T4 (R6).** Inside a body, in the walk of key consistency: a lambda duplicated by reduction, one
  discarded, and binders merged by the reduction of a `match`, which stay ambiguous.
* **T5.** The command touched is `@[logic]` (`liftGroup`): an injected failure leaves no origin, and
  the retry records them; every lifted declaration imported here has a row as long as its parameters
  (the registration check of step E5 covers the declarations themselves, unchanged).
-/

namespace Cleap.Bridge.P20Tests

open Lean Elab Command Meta Cleap.Meta
open Cleap.Std (N)

/-- The origins recorded for a lifted declaration. -/
def rowOf (d : Name) : CommandElabM OriginRecord := do
  let some r := originsOf? (← getEnv) d | throwError "no origins recorded for {d}"
  return r

/-- A parameter's origin as text. -/
def showView : OriginView → String
  | .known o => o.render
  | .ambiguous os => "ambiguous: " ++ " or ".intercalate (os.toList.map (·.render))
  | .missing => "missing"

/-- Checks the origins of a declaration's parameters, as text. -/
def expectRow (d : Name) (expected : List String) : CommandElabM Unit := do
  let got := (← rowOf d).params.toList.map showView
  unless got == expected do throwError "{d}: {"\n".intercalate got}"

/-- The source position and spelling of a parameter. -/
def sourceOf (d : Name) (i : Nat) : CommandElabM SourceBinder := do
  match (← rowOf d).params[i]? with
  | some (.known (.source b)) => return b
  | v => throwError "{d}, parameter {i}: {(v.map showView).getD "none"}"

/-! ## T1: the origins of parameters -/

set_option linter.unusedVariables false in
@[logic] def two (f : N → N) (a b : N) : N := match a, b with
  | .zero, y => f y
  | .succ p, .zero => f p
  | .succ q, .succ r => f q

/-- A recursive definition by one match: a group of one unit. -/
@[logic] def plus (a b : N) : N := match a with
  | .zero => b
  | .succ p => .succ (plus p b)

@[logic] def fstN (a _b : N) : N := a

/-- A type parameter, a `let` and a match on an expression. -/
@[logic] def pf (α : Type) (x : α) (g : α → N) : N :=
  let z := g x
  match g x with
  | .zero => z
  | .succ n => fstN z n

mutual
@[logic] def ev (f : N → N) (a : N) : N := match a with
  | .zero => f (f a)
  | .succ p => od f p
@[logic] def od (h : N → N) (c : N) : N := match c with
  | .zero => h c
  | .succ p => ev h p
end

run_cmd do
  let me := "Cleap.Bridge.P20Tests"
  -- Alpha-renaming (P19's fixtures): the same position, another spelling.
  let a ← sourceOf ``P19Tests.t3a.L 2
  let r ← sourceOf ``P19Tests.t3r.L 2
  unless a.pos == r.pos && a.spelling == some "f" && r.spelling == some "g" do
    throwError "T1: renaming: {a.render}, {r.render}"
  -- Two parameters of one name, the second shadowing the first: two binders, one spelling.
  let f₁ ← sourceOf ``P19Tests.t3c.L 2
  let f₂ ← sourceOf ``P19Tests.t3c.L 3
  unless f₁.spelling == some "f" && f₂.spelling == some "f" && !f₁.same f₂ && f₁.param? == some 0 &&
      f₂.param? == some 1 do throwError "T1: shadowing"
  -- Continuations put before a parameter: `b` is still `b`.
  expectRow ``two.M1.L [s!"generated fuel 1 of `{me}.two`", s!"the branch `succ p, zero` of the match on `a, b` in `{me}.two`",
    s!"the branch `succ q, succ r` of the match on `a, b` in `{me}.two`", s!"the parameter `b` of `{me}.two`"]
  -- The body's own order of parameters (`plus.G` puts the matched one last).
  expectRow ``plus.G [s!"generated recursive knot 0 of `{me}.plus`", s!"generated fuel 0 of `{me}.plus`",
    s!"the parameter `b` of `{me}.plus`", s!"the parameter `a` of `{me}.plus`"]
  -- A type parameter and its instance.
  let row := (← rowOf ``pf.L).params.toList.map showView
  unless row[0]? == some s!"the parameter `α` of `{me}.pf`" &&
      row[1]? == some s!"generated instance 0 of `{me}.pf`" do throwError "T1: pf {row}"
  -- A mutual group: each unit's binders are its own definition's.
  for (d, x, i) in [(``ev.L, "f", 2), (``ev.L, "a", 3), (``od.L, "h", 2), (``od.L, "c", 3)] do
    let b ← sourceOf d i
    unless b.decl == d.getPrefix && b.spelling == some x do throwError "T1: {d} {i}: {b.render}"

/-! ## T3: a reason shows the source binder -/

/-- The text shown for `n`'s first failed key attempt. -/
def shown (n : Name) : CommandElabM String := do
  let some a := (keysRecordOf (← getEnv) n).bind (·.attempts.find? (·.outcome.isSome))
    | throwError "{n}: no failed attempt"
  return (a.outcome.map ConnReason.message).getD ""

/-- Checks that `n`'s reason shows `what`. -/
def expectShown (n : Name) (what : String) : CommandElabM Unit := do
  let s ← shown n
  unless (s.splitOn what).length == 2 do throwError "{n} doesn't show \"{what}\": {s}"

run_cmd do
  let p := "Cleap.Bridge.P19Tests"
  expectShown ``P19Tests.t3a.L s!"the parameter `f` of `{p}.t3a` (the statement's binder 2)"
  expectShown ``P19Tests.t3b.L s!"the parameter `f` of `{p}.t3b` (the statement's binder 3)"
  expectShown ``P19Tests.t3c.L s!"the parameter `f` of `{p}.t3c` (the statement's binder 3)"
  -- Renamed: the new name; the classification is step P19's test, unchanged.
  expectShown ``P19Tests.t3r.L s!"the parameter `g` of `{p}.t3r` (the statement's binder 2)"
  -- A local a generated script introduced, at a fixed frame.
  expectShown ``P17Tests.rf.L "the parameter `f` of `Cleap.Bridge.P17Tests.rf` (local "
  -- One conjunct of a mutual group's statement.
  expectShown ``ev.L "the parameter `f` of `Cleap.Bridge.P20Tests.ev` (local "
  -- A continuation is called by its branch (step P21).
  expectShown ``two.M1.L "the branch `succ p, zero` of the match on `a, b` in `Cleap.Bridge.P20Tests.two` (local "

/-! ## T4: inside a body -/

/-- A lambda bound once and used twice: the walk meets it reduced into both places. -/
@[logic] def dup (g : ((N → N) → N) → N) (k : N → N → N) : N :=
  let v := fun (h : N → N) => h (h N.zero)
  k (g v) (g v)

/-- A lambda never used: reduction discards it, and the walk meets the other one. -/
@[logic] def dis (g : ((N → N) → N) → N) : N :=
  let _v := fun (h : N → N) => h (h N.zero)
  g (fun j => j (j N.zero))

/-- The field of `succ` is `p` in one alternative and `q` in the other: one lifted binder. -/
@[logic] def mix (a b : N) (f : N → N → N) : N := match f a b, b with
  | .succ p, .zero => f p p
  | .succ q, .succ r => f q r
  | .zero, z => z

run_cmd do
  let me := "Cleap.Bridge.P20Tests"
  expectShown ``P19Tests.t3w.L "the binder `h` inside `Cleap.Bridge.P19Tests.t3w` (local "
  expectShown ``dup.L s!"the binder `h` inside `{me}.dup` (local "
  expectShown ``dis.L s!"the binder `j` inside `{me}.dis` (local "
  if ((← shown ``dis.L).splitOn "the binder `h`").length > 1 then
    throwError "T4: a discarded binder is shown"
  -- Merged: every candidate, never one of them.
  let views := (← rowOf ``mix.L).lambdas.map (·.2)
  let amb := s!"ambiguous: the binder `p` inside `{me}.mix` or the binder `q` inside `{me}.mix`"
  unless (views.map showView).contains amb do throwError "T4: mix {views.map showView}"
  unless views.all fun v => (v matches .ambiguous _) || v.candidates.size ≤ 1 do throwError "T4: views"

-- What a note shows: every candidate of an ambiguous origin; a walk's local without one says so;
-- any other binder without one stands alone, as before this step (R5).
#guard (({ binder := .walk 1, origin := .ambiguous #[.generated `c .captured 0, .generated `c .captured 1] } :
  MonoTac.BinderNote).render?) ==
  some "local 1 introduced by the walk, of ambiguous origin: generated captured value 0 of `c` or generated captured value 1 of `c`"
#guard (({ binder := .walk 1, origin := .missing } : MonoTac.BinderNote).render?) ==
  some "local 1 introduced by the walk, of no recorded origin"
#guard (({ binder := .stmt 1, origin := .missing } : MonoTac.BinderNote).render?) == none
-- One candidate met twice is one origin; its spelling doesn't matter (R4).
#guard match OriginView.ofCandidates #[.source ⟨`c, .root, some "x", none⟩, .source ⟨`c, .root, some "y", none⟩] with
  | .known (.source b) => b.spelling == some "x"
  | _ => false
#guard OriginView.ofCandidates #[] == .missing

/-! ## T2: erasing the origins changes nothing else -/

/-- What a lift produced: its declarations (types and values, binder names included), the statements it
proved, and the reasons of every connection without their shown text. -/
structure Outcome where
  decls : Array (Name × Expr × Option Expr)
  proofs : Array (Name × Expr)
  reasons : Array String
  origins : Nat

/-- The outcomes of a connection's attempts, their shown text left out. -/
def outcomes {ρ : Type} [ConnReason ρ] [ToJson ρ] (rs : Array (Option ρ)) : String :=
  toString (rs.map fun r => (r.map fun r => (toJson (ConnReason.withDetail r "")).compress).getD "proved")

/-- Lifts `src` with the options `f`, reads the outcome, and undoes it. -/
def liftOnce (src : Name) (f : Options → Options) : CommandElabM Outcome := do
  let s ← get
  let before := (generatedExt.getEntries s.env).length
  let proofsBefore := (generatedProofExt.getEntries s.env).length
  try
    unless ← withScope (fun sc => { sc with opts := f sc.opts }) (liftGroup src) do
      throwError "T2: {src} doesn't lift"
    let env ← getEnv
    let news := (generatedExt.getEntries env).reverse.drop before |>.toArray
    let thms := (generatedProofExt.getEntries env).reverse.drop proofsBefore |>.toArray
    let lifts := news.filter (·.getString! == "L")
    let conn {ρ : Type} [ConnReason ρ] [ToJson ρ] (st : NameMap (ConnRecord ConnForm ρ)) : Array String :=
      lifts.map fun l => s!"{l} {((st.find? l).map fun r => outcomes (r.attempts.map (·.outcome))).getD "none"}"
    return {
      decls := news.filterMap fun d => (env.find? d).map fun ci => (d, ci.type, Cleap.Meta.valueOrProof? ci)
      proofs := thms.filterMap fun d => (env.find? d).map fun ci => (d, ci.type)
      reasons := conn (monoRecordExt.getState env) ++ conn (goodRecordExt.getState env) ++
        conn (legalRecordExt.getState env) ++ conn (typedRecordExt.getState env) ++
        lifts.map fun l => s!"{l} {((keysRecordOf env l).map fun r => outcomes (r.attempts.map (·.outcome))).getD "none"}"
      origins := (news.filter fun d => (originsOf? env d).isSome).size }
  finally set s

/-- Checks R3 on one definition. -/
def checkErased (src : Name) : CommandElabM Unit := do
  let a ← liftOnce src id
  let b ← liftOnce src (Atomic.cleap.test.eraseOrigins.set · true)
  if a.origins == 0 || b.origins != 0 then throwError "T2: {src}: origins {a.origins}, erased {b.origins}"
  if a.decls.isEmpty || a.proofs.isEmpty then throwError "T2: {src}: nothing compared"
  let sameValue : Option Expr → Option Expr → Bool
    | some x, some y => x.equal y
    | none, none => true
    | _, _ => false
  unless a.decls.size == b.decls.size && (a.decls.zip b.decls).all fun ((n, t, v), (n', t', v')) =>
      n == n' && t.equal t' && sameValue v v' do throwError "T2: {src}: the declarations differ"
  unless a.proofs.size == b.proofs.size && (a.proofs.zip b.proofs).all fun ((n, t), (n', t')) =>
      n == n' && t.equal t' do throwError "T2: {src}: the proved statements differ"
  unless a.reasons == b.reasons do throwError "T2: {src}: the reasons differ:\n{a.reasons}\n{b.reasons}"

namespace Plain

def rf (f : N → N) (x : N) : N := f (f x)
def add (a b : N) : N := match a with
  | .zero => b
  | .succ p => .succ (add p b)
def mix (a b : N) (f : N → N → N) : N := match f a b, b with
  | .succ p, .zero => f p p
  | .succ q, .succ r => f q r
  | .zero, z => z
def walk (g : ((N → N) → N) → N) : N := g (fun h => h (h N.zero))
mutual
def ev (f : N → N) (a : N) : N := match a with
  | .zero => f (f a)
  | .succ p => od f p
def od (h : N → N) (c : N) : N := match c with
  | .zero => h c
  | .succ p => ev h p
end

end Plain

run_cmd do
  for d in [``Plain.rf, ``Plain.add, ``Plain.mix, ``Plain.walk, ``Plain.ev] do checkErased d

/-! ## T5: injected failure and retry; every lifted declaration has its row -/

run_cmd do
  let s ← get
  -- The injected failure rolls the group back, its origins with it.
  let failed ← try
      discard <| withScope (fun sc => { sc with opts := Atomic.cleap.test.injectFailure.set sc.opts true })
        (liftGroup ``Plain.add)
      pure false
    catch e => pure (((← e.toMessageData.toString).splitOn Atomic.injectedMarker).length > 1)
  let env ← getEnv
  modify fun st => { st with messages := s.messages }
  unless failed do throwError "T5: the injected failure was not reported"
  for d in [`G, `L] do
    let d := ``Plain.add ++ d
    if env.contains d || (originsOf? env d).isSome then throwError "T5: {d} survived the rollback"
  -- The retry records them.
  unless ← liftGroup ``Plain.add do throwError "T5: the retry failed"
  expectRow (``Plain.add ++ `L) [s!"generated fuel 0 of `{``Plain.add}`",
    s!"the parameter `a` of `{``Plain.add}`", s!"the parameter `b` of `{``Plain.add}`"]

-- Every declaration of a lift (`u.G`, `u.L`) has one origin for each of its parameters.
run_cmd do
  let env ← getEnv
  let mut seen := 0
  for (_, f) in liftedFunExt.getState env do
    for d in [f.lift, f.lift.getPrefix ++ `G] do
      let some r := originsOf? env d
        | if d == f.lift && (generatedExt.getState env).contains d then throwError "T5: {d} has no origins"
      let arity ← liftTermElabM <| forallTelescope (← getConstInfo d).type fun xs _ => return xs.size
      unless r.params.size ≤ arity && r.params.all (· matches .known _) do
        throwError "T5: {d}: {r.params.size} origins, {arity} parameters: {r.params.map showView}"
      -- Every leading `fun` of the value has its row (Lean may eta-reduce the last ones).
      if let some v := Cleap.Meta.valueOrProof? (← getConstInfo d) then
        unless leadingFuns v ≤ r.params.size do
          throwError "T5: {d}: {r.params.size} origins, {leadingFuns v} binders"
      seen := seen + 1
  if seen == 0 then throwError "T5: nothing checked"

end Cleap.Bridge.P20Tests
