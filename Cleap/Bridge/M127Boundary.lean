import Cleap.Meta.Atomic
library_module bridge

/-!
# Cleap.Bridge.M127Boundary: a caller that goes on after an interruption (step M127, an experiment)

doc/TASK-LEAN-AFTER-1017.md M127; doc/reports/REPORT-M127.md. No command uses this. `Cleap.Meta.Atomic.atomically` puts the environment back after an error, but not after an interruption: Lean's `catch` lets those through. Lean starts
no further command after one, so nobody sees what is left. A program that catches the interruption itself and goes on does see it, and what it sees can be wrong: a theorem whose check was cut short is still listed.

**`isolated x`** runs `x` on a copy of the state, and writes the state back only if `x` succeeds. There is no `catch` and nothing to put back, so an interruption goes through and the caller's state is the one it had. The same holds for an error.
What isn't in the state isn't covered: files, `IO.Ref`s made elsewhere, and tasks that `x` started.
-/

open Lean Elab

namespace Cleap.Bridge.M127Boundary

/-- **Runs `x` on a copy of the state**, and keeps the new state only if `x` succeeds. For `CoreM` and `CommandElabM`, which both have this form. -/
def isolated {ρ σ α : Type} (x : ReaderT ρ (StateRefT σ (EIO Exception)) α) : ReaderT ρ (StateRefT σ (EIO Exception)) α := fun c s => do
  let own ← ST.mkRef (← s.get)
  let a ← x c own
  s.set (← own.get)
  return a

/-- `x`, and what it threw as a value, an interruption too. **Only for a caller that goes on**: whatever `x` did to the state before it threw stays. -/
def caught {ρ σ α : Type} (x : ReaderT ρ (StateRefT σ (EIO Exception)) α) : ReaderT ρ (StateRefT σ (EIO Exception)) (Except Exception α) := fun c s => do
  try return .ok (← x c s) catch e => return .error e

/-! ## A model

`IO` has no equations to prove things with. In `EStateM` the state after an error is a value, as it is in the reference cell above. -/

namespace Model

variable {ε σ α β : Type}

/-- `isolated`, with the state as a value. -/
def isolated (x : EStateM ε σ α) : EStateM ε σ α := fun s => match x s with
  | .ok a s' => .ok a s'
  | .error e _ => .error e s

/-- `caught`, with the state as a value: the state after an error is the one `x` left. -/
def caught (x : EStateM ε σ α) : EStateM ε σ (Except ε α) := fun s => match x s with
  | .ok a s' => .ok (.ok a) s'
  | .error e s' => .ok (.error e) s'

/-- Success is untouched. -/
theorem isolated_ok {x : EStateM ε σ α} {s s' : σ} {a : α} : isolated x s = .ok a s' ↔ x s = .ok a s' := by
  unfold isolated; split <;> simp_all

/-- **The same error goes on, and the state is the one from before.** -/
theorem isolated_error {x : EStateM ε σ α} {s t : σ} {e : ε} : isolated x s = .error e t ↔ (∃ s', x s = .error e s') ∧ t = s := by
  unfold isolated; split <;> simp_all [eq_comm]

/-- **A caller that catches and goes on with `next` gets what `next` gives without the failed attempt.** -/
theorem goes_on {x : EStateM ε σ α} {next : Except ε α → EStateM ε σ β} {s s' : σ} {e : ε} (failed : x s = .error e s') :
    (caught (isolated x) >>= next) s = next (.error e) s := by
  show EStateM.bind (caught (isolated x)) next s = _
  simp [EStateM.bind, caught, isolated, failed]

/-- **Without the boundary it depends on what was left**: here the caller goes on from 1, not from 0. -/
theorem bare_goes_on : (caught (α := Unit) (fun _ => .error () 1) >>= fun _ => get) (0 : Nat) = (.ok 1 1 : EStateM.Result Unit Nat Nat) := rfl

end Model

/-! ## What is left of a name -/

/-- What an environment has under a name. -/
inductive Kind where | nothing | axiom_ | theorem_ | definition | other
  deriving BEq, Repr

def Kind.of : Option ConstantInfo → Kind
  | none => .nothing
  | some (.axiomInfo _) => .axiom_
  | some (.thmInfo _) => .theorem_
  | some (.defnInfo _) => .definition
  | some _ => .other

def Kind.text : Kind → String
  | .nothing => "nothing" | .axiom_ => "an axiom" | .theorem_ => "a theorem" | .definition => "a definition" | .other => "another constant"

/-- A name as the elaborator sees it (`Environment.find?`, also `#check` and `#print axioms`) and as the kernel does (every later check, and the module's file). After a finished `addDecl` the two agree. -/
structure Standing where
  elaborator : Kind
  kernel : Kind
  deriving BEq, Repr

def Standing.of (env : Environment) (n : Name) : Standing := ⟨.of (env.find? n), .of (env.toKernelEnv.find? n)⟩

def Standing.text (s : Standing) : String :=
  if s.elaborator == s.kernel then s.kernel.text else s!"{s.elaborator.text} for the elaborator, {s.kernel.text} for the kernel"

end Cleap.Bridge.M127Boundary
