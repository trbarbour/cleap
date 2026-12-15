import Cleap.Meta.Ext

/-!
# Cleap.Meta.Audit: generated declarations are structural and axiom-free

The mechanical check required by TASK-3x ("Rules", acceptance criterion 3) and carried over by TASK-3y ("Rules"). For each
declaration that a generator recorded in `generatedExt`:

* G1: it is a definition, not `unsafe`, not partial, not `@[implemented_by]`, not `@[extern]`;
* G2: neither it nor any declaration of this package it depends on uses `WellFounded.fix`,
  `WellFounded.fixF` or `Lean.Order.fix` (well-founded recursion, `partial_fixpoint`), so the
  recursion is structural (L3, D3);
* G3: it depends on no axiom at all (L9; the brief's "no axioms").

Generated theorems and *bundles* (definitions packing a generated theorem), recorded in
`generatedProofExt`, are checked by rule P instead (TASK-3i J7): G1 without "a definition"
(a theorem is allowed), G2, and no axiom beyond `propext`, `Quot.sound` and
`Classical.choice` (so no `sorryAx`).

Lean's own auxiliaries of a generated declaration (`match_1`, `brecOn` uses) are in the
package and are covered by G2 and G3 through the dependency walk.

**Rigid callees.** A function that generated code calls rigidly (tier 2, TASK-3i I7) is user
code run unchanged on plain values, such as `Nat.gcd` by well-founded recursion. The walks of
G2 and G3 stop at it (`rigidCalleeExt`): its recursion and axioms are the user's, and the
generated code around it must still be structural and axiom-free.
-/

open Lean Elab Command Meta

namespace Cleap.Meta

/-- Constants that mark non-structural recursion. -/
def nonStructural : List Name := [``WellFounded.fix, ``WellFounded.fixF, `Lean.Order.fix]

/-- Whether `n` was declared by this package (a `Cleap` module or the current one). -/
def inPackage (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => match env.header.moduleNames[idx.toNat]? with
    | some m => (`Cleap).isPrefixOf m
    | none => false

/-- Whether generated code calls `n` rigidly (a boundary of the walks). -/
def isRigidCallee (env : Environment) (n : Name) : Bool := (findIn rigidCalleeExt env n).isSome

/-- The axioms `n` depends on, not looking inside rigid callees. -/
def collectAxiomsUpTo (env : Environment) (n : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [n]
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    if m != n && isRigidCallee env m then continue
    let some mi := env.find? m | continue
    if mi matches .axiomInfo _ then axs := axs.push m
    for c in mi.getUsedConstantsAsSet.toList do
      unless seen.contains c do todo := c :: todo
  return axs

/-- The axioms a generated theorem or bundle may use (TASK-3i, Rules). -/
def permittedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- The violations of one declaration; `proof` selects rule P (theorems and bundles). -/
def auditDecl (n : Name) (proof : Bool := false) : CoreM (List String) := do
  let env ← getEnv
  let some ci := env.find? n | return [s!"{n}: not declared"]
  let mut out : List String := []
  -- G1.
  if proof then
    unless ci matches .defnInfo _ | .thmInfo _ do out := s!"P {n}: not a definition or theorem" :: out
  else
    unless ci matches .defnInfo _ do out := s!"G1 {n}: not a definition" :: out
  if ci.isUnsafe then out := s!"G1 {n}: unsafe" :: out
  if ci.isPartial then out := s!"G1 {n}: partial" :: out
  if (Compiler.getImplementedBy? env n).isSome then out := s!"G1 {n}: implemented_by" :: out
  if isExtern env n then out := s!"G1 {n}: extern" :: out
  -- G2: walk the package's declarations reachable from `n`.
  let mut seen : NameSet := {}
  let mut todo := [n]
  let mut bad : NameSet := {}
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let some mi := env.find? m | continue
    for c in mi.getUsedConstantsAsSet.toList do
      if nonStructural.contains c then bad := bad.insert m
      if inPackage env c && !seen.contains c && !isRigidCallee env c then todo := c :: todo
  unless bad.isEmpty do
    out := s!"G2 {n}: well-founded recursion in {bad.toList}" :: out
  -- G3, or P's axiom rule.
  let axs := collectAxiomsUpTo env n
  if proof then
    let extra := axs.toList.filter (!permittedAxioms.contains ·)
    unless extra.isEmpty do out := s!"P {n}: depends on axioms {extra}" :: out
  else
    unless axs.isEmpty do out := s!"G3 {n}: depends on axioms {axs.toList}" :: out
  return out.reverse

/-- Audits `names`; logs one line per violation and returns how many there were. -/
def auditNames (names : Array Name) (proof : Bool := false) : CommandElabM Nat := do
  let mut count := 0
  for n in names do
    for v in ← liftCoreM (auditDecl n proof) do
      logError v
      count := count + 1
  return count

/-- `#audit_generated`: audits every recorded generated declaration; an error fails the build.
It also fails when nothing was recorded, so a broken record cannot pass vacuously. -/
elab "#audit_generated" : command => do
  let names := generatedExt.getState (← getEnv)
  if names.isEmpty then throwError "audit: no generated declarations recorded"
  let proofs := generatedProofExt.getState (← getEnv)
  let bad ← auditNames names
  let badP ← auditNames proofs (proof := true)
  if bad + badP == 0 then
    logInfo m!"audit: {names.size} generated declarations, structural and axiom-free; \
      {proofs.size} generated proofs, structural with permitted axioms"

/-- `#audit_decls f g …`: the same checks on named declarations (for the self-test). -/
elab "#audit_decls " ids:ident* : command => do
  let names ← ids.mapM fun id => liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let _ ← auditNames names

/-- `#audit_proofs f g …`: rule P on named declarations (for the self-test). -/
elab "#audit_proofs " ids:ident* : command => do
  let names ← ids.mapM fun id => liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let _ ← auditNames names (proof := true)

end Cleap.Meta
