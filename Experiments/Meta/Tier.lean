import Experiments.Meta.LiftFun

/-!
# Experiments.Meta.Tier: tier declarations (X5; D20, Q11)

Metaprogram module (exempt from the text check by name).

* `logic derive f` declares `f` tier 1 (narrowing lift) and lifts it with its mutual group,
  from its case tree (`LiftFun`). `f` may be a `logic def` (its skeleton is lifted) or any
  existing definition.
* `logic rigid f` declares `f` tier 2. There is no rigid lift behind it yet (TASK-3x X5).
* `#logic_tier f` prints the declared tier.

A tier is never changed silently (D20): declaring a different tier for a function that already
has one is an error.
-/

open Lean Elab Command

namespace Exp.Meta

/-- Records `tier` for `src`, refusing to change an existing declaration (D20). -/
def declareTier (src : Name) (tier : Tier) : CommandElabM Unit := do
  match findIn tierExt (← getEnv) src with
  | some t =>
    unless t == tier do
      throwError "logic: `{src}` is already declared {repr t}; a tier is not changed silently (D20)"
  | none => modifyEnv fun env => tierExt.addEntry env (src, tier)

syntax (name := logicDerive) "logic " &"derive " ident : command
syntax (name := logicRigid) "logic " &"rigid " ident : command
syntax (name := logicTierCmd) "#logic_tier " ident : command

@[command_elab logicDerive] def elabLogicDerive : CommandElab := fun stx => do
  let src ← resolveLogicName ⟨stx[2]⟩
  declareTier src .derive
  liftGroup src
  -- The rest of a mutual group shares the declaration.
  if let some info := Structural.eqnInfoExt.find? (← getEnv) src then
    for n in info.declNames do declareTier n .derive

@[command_elab logicRigid] def elabLogicRigid : CommandElab := fun stx => do
  let src ← resolveLogicName ⟨stx[2]⟩
  declareTier src .rigid

@[command_elab logicTierCmd] def elabLogicTier : CommandElab := fun stx => do
  let src ← resolveLogicName ⟨stx[1]⟩
  match findIn tierExt (← getEnv) src with
  | some .derive => logInfo m!"{src}: tier 1 (logic derive)"
  | some .rigid => logInfo m!"{src}: tier 2 (logic rigid)"
  | none => logInfo m!"{src}: no tier declared"

end Exp.Meta
