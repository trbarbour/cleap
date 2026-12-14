import Experiments.Meta.LiftFun

/-!
# Experiments.Meta.Tier: tier declarations (X5; D20, Q11)

Metaprogram module (exempt from the text check by name).

* `attribute [logic] f` declares `f` tier 1 (narrowing lift) and lifts it with its mutual
  group, from its case tree (`LiftFun`). `f` may be a `logic def` (its skeleton is lifted) or
  any existing definition. On an inductive type it generates the lifted types instead.
* `attribute [logic rigid] f` declares `f` tier 2. There is no rigid lift behind it yet
  (TASK-3x X5).
* `#logic_tier f` prints the declared tier.

A tier is never changed silently (D20): declaring a different tier for a function that already
has one is an error.
-/

open Lean Elab Command

namespace Exp.Meta

/-- Refuses to change an existing tier declaration (D20). -/
def checkTier (src : Name) (tier : Tier) : CommandElabM Unit := do
  if let some t := findIn tierExt (← getEnv) src then
    unless t == tier do
      throwError "logic: `{src}` is already declared {repr t}; a tier is not changed silently (D20)"

/-- Records `tier` for `src` (after `checkTier`). -/
def declareTier (src : Name) (tier : Tier) : CommandElabM Unit := do
  checkTier src tier
  if (findIn tierExt (← getEnv) src).isNone then
    modifyEnv fun env => tierExt.addEntry env (src, tier)

syntax (name := logicTierCmd) "#logic_tier " ident : command

/-- Declares `src` tier 1 and lifts its mutual group from its case tree. -/
def deriveFun (src : Name) : CommandElabM Unit := do
  checkTier src .derive
  liftGroup src
  -- Recorded only when the lift succeeded; the rest of a mutual group shares it.
  if (findIn liftedFunExt (← getEnv) src).isNone then return
  declareTier src .derive
  if let some info := Structural.eqnInfoExt.find? (← getEnv) src then
    for n in info.declNames do declareTier n .derive

/-- `attribute [logic] xs` and `attribute [logic rigid] xs`. Each name may be a `logic def`
(its skeleton is meant), an existing function, or an inductive type:

* a type: its lifted types are generated (`LiftType`);
* a function, `logic`: declared tier 1 and lifted (`deriveFun`);
* a function, `logic rigid` attribute: declared tier 2 (no rigid lift yet, TASK-3x X5).

Any other `attribute` command falls through unchanged. -/
@[command_elab Lean.Parser.Command.attribute] def elabLogicAttr : CommandElab := fun stx => do
  let some rigid ← logicAttrOf? stx[2].getSepArgs | throwUnsupportedSyntax
  for id in stx[4].getArgs do
    let src ← resolveLogicName ⟨id⟩
    if (← getEnv).find? src matches some (.inductInfo _) then
      if rigid then throwErrorAt id "logic: `rigid` applies to functions, not types"
      liftTypeGroup src
    else if rigid then declareTier src .rigid
    else deriveFun src

@[command_elab logicTierCmd] def elabLogicTier : CommandElab := fun stx => do
  let src ← resolveLogicName ⟨stx[1]⟩
  match findIn tierExt (← getEnv) src with
  | some .derive => logInfo m!"{src}: tier 1 (attribute [logic])"
  | some .rigid => logInfo m!"{src}: tier 2 (attribute [logic rigid])"
  | none => logInfo m!"{src}: no tier declared"

end Exp.Meta
