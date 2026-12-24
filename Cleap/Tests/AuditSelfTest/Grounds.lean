import Cleap.Meta.AuditChecks

/-!
# Check 3 finds a path only for a violation (step I23.1; T1 and T2 of doc/TASK-I23.md)

The verdict comes from `groundsOf`, and a path is asked for only where an axiom is reported. Two things follow, and
both are checked here: the messages are those that the check gave before (`before`, its old text), and what can't be
judged fails although nobody asks for a path.

The axioms are fixtures of this module, which the audit doesn't load.
-/

namespace Cleap.Tests.AuditSelfTest.Grounds

axiom one : ∀ k : Nat, k + 0 = k
axiom two : ∀ k : Nat, 0 + k = k

/-- An axiom reached by two paths, the shorter of them later in the order of names. -/
theorem aLong : 1 + 0 = 1 := one 1
theorem bLonger : 1 + 0 = 1 := aLong
theorem twoPaths : (1 + 0 = 1) ∧ (2 + 0 = 2) := ⟨bLonger, one 2⟩

/-- An axiom behind an opaque constant's value, which nothing unfolds. -/
opaque closed : {k : Nat // k + 0 = k} := ⟨3, one 3⟩
theorem behindOpaque : closed.val + 0 = closed.val := closed.property

/-- An axiom behind a private body. -/
private def inner : {k : Nat // k + 0 = k} := ⟨4, one 4⟩
theorem behindPrivate : ∃ k : Nat, k + 0 = k := ⟨inner.val, inner.property⟩

/-- Two axioms outside the profile, beside one inside it. -/
theorem twoAxioms : (1 + 0 = 1) ∧ (0 + 1 = 1) ∧ ((True ∧ True) = True) := ⟨one 1, two 1, propext ⟨And.left, fun h => ⟨h, h⟩⟩⟩

/-- Nothing outside. -/
theorem clean : (True ∧ True) = True := propext ⟨And.left, fun h => ⟨h, h⟩⟩

/-- The choice axiom, which a proof may use and a definition may not. -/
theorem byChoice (p : Prop) : p ∨ ¬p := Classical.em p

def names : Array Lean.Name :=
  #[``aLong, ``bLonger, ``twoPaths, ``closed, ``behindOpaque, ``inner, ``behindPrivate, ``twoAxioms, ``clean, ``byChoice]

open Lean Cleap.Meta

/-- Check 3's messages and profile until step I23: its own text, on `axiomReport`, which finds a path to every axiom. -/
def before (env : Environment) (n : Name) (proof : Bool) : List String × Profile := Id.run do
  let rep := ((axiomReport env n).run {}).1
  let prof := Profile.ofAxioms (rep.map (·.1))
  let ceiling : Profile := if proof then .classical else .proof
  let mut out : List String := []
  unless prof.le ceiling do
    for (ax, p) in rep do
      let allowed := if proof then permittedAxioms else proofAxioms
      unless allowed.contains ax do
        out := out ++ [s!"dependencies {n}: {ax} is outside profile {ceiling.name}: {renderPath p}"]
  return (out, prof)

/-- What the audit says now, of check 3, on `ns` in one run. -/
def now (ns : Array Name) (proof : Bool) : Elab.Command.CommandElabM (Array (List String × Profile)) := do
  let generated : NameSet := ns.foldl (·.insert ·) {}
  runAudit <| StateRefT'.run' (s := ({} : GroundsMemo)) <| ns.mapM fun n => do
    let ((said, p), _) ← (auditDecl n proof generated {}).run {}
    return (said.filter (·.startsWith "dependencies "), p)

/-! ## T1: the messages are the same, letter for letter -/

/-- info: check 3 says what it said, of 10 names as proofs and as definitions, in both orders: true, with 19 messages -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let mut same := true
  let mut said := 0
  for proof in [true, false] do
    for ns in [names, names.reverse] do
      let new ← now ns proof
      same := same && new == ns.map (before env · proof)
      if ns == names then said := said + (new.map (·.1.length)).sum
  logInfo m!"check 3 says what it said, of {names.size} names as proofs and as definitions, in both orders: {same}, with {said} messages"

/--
error: dependencies Cleap.Tests.AuditSelfTest.Grounds.twoPaths: Cleap.Tests.AuditSelfTest.Grounds.one is outside profile propext + Quot.sound + Classical.choice: Cleap.Tests.AuditSelfTest.Grounds.twoPaths → Cleap.Tests.AuditSelfTest.Grounds.bLonger → Cleap.Tests.AuditSelfTest.Grounds.aLong → Cleap.Tests.AuditSelfTest.Grounds.one
---
error: dependencies Cleap.Tests.AuditSelfTest.Grounds.behindOpaque: Cleap.Tests.AuditSelfTest.Grounds.one is outside profile propext + Quot.sound + Classical.choice: Cleap.Tests.AuditSelfTest.Grounds.behindOpaque → Cleap.Tests.AuditSelfTest.Grounds.closed → Cleap.Tests.AuditSelfTest.Grounds.closed._proof_1 → Cleap.Tests.AuditSelfTest.Grounds.one
---
error: dependencies Cleap.Tests.AuditSelfTest.Grounds.behindPrivate: Cleap.Tests.AuditSelfTest.Grounds.one is outside profile propext + Quot.sound + Classical.choice: Cleap.Tests.AuditSelfTest.Grounds.behindPrivate → _private.Cleap.Tests.AuditSelfTest.Grounds.0.Cleap.Tests.AuditSelfTest.Grounds.inner → _private.Cleap.Tests.AuditSelfTest.Grounds.0.Cleap.Tests.AuditSelfTest.Grounds.inner._proof_1 → Cleap.Tests.AuditSelfTest.Grounds.one
---
error: dependencies Cleap.Tests.AuditSelfTest.Grounds.twoAxioms: Cleap.Tests.AuditSelfTest.Grounds.one is outside profile propext + Quot.sound + Classical.choice: Cleap.Tests.AuditSelfTest.Grounds.twoAxioms → Cleap.Tests.AuditSelfTest.Grounds.one
---
error: dependencies Cleap.Tests.AuditSelfTest.Grounds.twoAxioms: Cleap.Tests.AuditSelfTest.Grounds.two is outside profile propext + Quot.sound + Classical.choice: Cleap.Tests.AuditSelfTest.Grounds.twoAxioms → Cleap.Tests.AuditSelfTest.Grounds.two
-/
#guard_msgs in
#audit_proofs twoPaths behindOpaque behindPrivate twoAxioms clean byChoice

/-! ## T2: what can't be judged fails, although no path is asked for -/

/-- Runs `act` in an environment where the theorem `n` has the proof `value`, which no kernel has seen. -/
def withUnchecked (n : Name) (value : Expr) (act : Elab.Command.CommandElabM Unit) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let decl := .thmDecl { name := n, levelParams := [], type := mkConst ``True, value }
  match env.addDeclCore 0 0 decl none (doCheck := false) with
  | .error _ => throwError "`{n}` wasn't added"
  | .ok env' =>
    setEnv env'
    act
    setEnv env

/--
error: dependencies lost: reaches nowhere, which is not declared
---
error: dependencies reachesLost: reaches nowhere, which is not declared
---
info: before: [], profile none
-/
#guard_msgs in
run_cmd do
  withUnchecked `lost (mkConst `nowhere) do
    withUnchecked `reachesLost (mkConst `lost) do
      let _ ← runAudit (auditNames #[`lost, `reachesLost, ``clean] (proof := true))
      let env ← getEnv
      let (said, profile) := before env `reachesLost true
      logInfo m!"before: {said}, profile {profile.name}"

-- The same with an axiom outside the profile beside it: each has its message, and only the axiom has a path.
/--
error: dependencies lostToo: reaches elsewhere, which is not declared
---
error: dependencies lostToo: reaches nowhere, which is not declared
---
error: dependencies lostToo: Cleap.Tests.AuditSelfTest.Grounds.one is outside profile propext + Quot.sound + Classical.choice: lostToo → Cleap.Tests.AuditSelfTest.Grounds.aLong → Cleap.Tests.AuditSelfTest.Grounds.one
-/
#guard_msgs in
run_cmd do
  withUnchecked `lostToo (mkApp2 (mkConst `nowhere) (mkConst ``aLong) (mkConst `elsewhere)) do
    let _ ← runAudit (auditNames #[`lostToo] (proof := true))

/-- A body that isn't loaded. Lean's own library consists of modules, and imported as a module imports it, a theorem
comes without its proof. The audit then takes it for an axiom of its own name, as before, so it fails; and
`requireBodies`, which the audit's executables ask first, refuses the whole environment. -/
def unloaded : IO (Environment × Environment) := do
  let read level := importModules #[{ module := `Init.Core }] {} (loadExts := false) (level := level)
  return (← read .exported, ← read .private)

/--
info: without bodies: { axioms := #[`and_comm], undeclared := #[] }, accepted: false
with them: { axioms := #[], undeclared := #[] }, accepted: true
-/
#guard_msgs in
run_cmd do
  let (part, whole) ← unloaded
  let say (env : Environment) := repr ((groundsOf env ``and_comm).run {}).1
  let ok (env : Environment) := (requireBodies env).isOk
  logInfo m!"without bodies: {say part}, accepted: {ok part}\nwith them: {say whole}, accepted: {ok whole}"

end Cleap.Tests.AuditSelfTest.Grounds
