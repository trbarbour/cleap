import Cleap.Bridge.M116Stops
import Cleap.Bridge.M132Fresh

/-!
# Cleap.Bridge.M132Policy: which reasons for a refusal get a proof (step M132, an experiment)

doc/TASK-LEAN-AFTER-1017.md M132; doc/reports/REPORT-M132.md. No command uses this. After a check that fails, a reason is read by reduction in `Meta`. Step M116 has the kernel prove every reason before it is said. Here that is one of two policies:

- `every`: as M116;
- `recovered`: only a reason that is read after the check *stopped* is proved. If the kernel finished and rejected the evidence, the reason is said as it was read, and is called so.

`judge` is the decision, for any monad: with `Id` the theorems below compare the policies for all answers of the kernel and of the reader, with `MetaM` it runs. So they are about the function that runs.
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M116Stops (Stop Silent Verdict Limits)

namespace Cleap.Bridge.M132Policy

/-- Which reasons the kernel proves before they are said. -/
inductive Policy where
  | every
  | recovered
  deriving DecidableEq

/-- What the kernel says of the evidence. `α` is what an accepted check leaves for the installation. -/
inductive Check (α : Type) where
  | passed (a : α)
  /-- The kernel finished, and the equation isn't one. -/
  | rejected
  | stopped (s : Stop)

/-- What a caller learns. -/
inductive Answer (α : Type) where
  | accepted (a : α)
  /-- The kernel proved this reason. By `M116Stops.refused` the evidence then doesn't check. -/
  | proved (why : Refusal)
  /-- The kernel rejected the evidence. The reason was read by reduction, and no kernel has seen it. -/
  | read (why : Refusal)
  | unexplained (by_ : Silent)
  | undecided (s : Stop)

/-- Without a reason: what the check alone says. -/
def bare {α : Type} (stopped? : Option Stop) (p : Silent) : Answer α :=
  match stopped? with
  | some s => .undecided s
  | none => .unexplained p

/-- After a check that failed: a reason is read, and proved if the policy asks for it. -/
def explain {m : Type → Type} [Monad m] {α : Type} (p : Policy) (stopped? : Option Stop) (read : m (Except Stop (Option Refusal))) (prove : Refusal → m Verdict) : m (Answer α) := do
  match ← read with
  | .error s => return bare stopped? (.reading s)
  | .ok none => return bare stopped? .unread
  | .ok (some why) =>
    if p = .recovered ∧ stopped? = none then return .read why
    match ← prove why with
    | .proved => return .proved why
    | .rejected => return bare stopped? .unproved
    | .stopped s => return bare stopped? (.proving s)

/-- **Check, read, prove.** -/
def judge {m : Type → Type} [Monad m] {α : Type} (p : Policy) (check : m (Check α)) (read : m (Except Stop (Option Refusal))) (prove : Refusal → m Verdict) : m (Answer α) := do
  match ← check with
  | .passed a => return .accepted a
  | .rejected => explain p none read prove
  | .stopped s => explain p (some s) read prove

/-! ## The two policies compared, for all answers of the kernel and of the reader -/

section
variable {α : Type} {c : Check α} {r : Except Stop (Option Refusal)} {f g : Refusal → Verdict} {why : Refusal}

/-- `judge` on answers that are given. -/
def decide_ (p : Policy) (c : Check α) (r : Except Stop (Option Refusal)) (f : Refusal → Verdict) : Answer α := judge (m := Id) p c r f

/-- The same as one table: what follows from the check, the reading and the proof. -/
theorem table (p : Policy) : decide_ p c r f = match c, r with
    | .passed a, _ => .accepted a
    | .rejected, .error s => .unexplained (.reading s)
    | .rejected, .ok none => .unexplained .unread
    | .rejected, .ok (some why) => match p, f why with
      | .recovered, _ => .read why
      | .every, .proved => .proved why
      | .every, .rejected => .unexplained .unproved
      | .every, .stopped s => .unexplained (.proving s)
    | .stopped s, .ok (some why) => match f why with
      | .proved => .proved why
      | _ => .undecided s
    | .stopped s, _ => .undecided s := by
  rcases c with a | _ | s <;> rcases r with t | _ | why <;> try rfl
  · cases p <;> cases h : f why <;> simp [decide_, judge, explain, bare, h, pure, bind]
  · cases p <;> cases h : f why <;> simp [decide_, judge, explain, bare, h, pure, bind]

/-- **They differ only after a rejection.** -/
theorem same (h : c ≠ .rejected) : decide_ .every c r f = decide_ .recovered c r f := by
  rw [table, table]
  rcases c with a | _ | s
  · rfl
  · exact absurd rfl h
  · rcases r with t | _ | w <;> rfl

/-- **The same evidence is accepted**, and with the same result. -/
theorem accepted_iff {p : Policy} {a : α} : decide_ p c r f = .accepted a ↔ c = .passed a := by
  rw [table]
  constructor
  · intro h; split at h <;> (try split at h) <;> simp_all
  · rintro rfl; rfl

/-- **A reason said to be proved is one that the kernel proved**, by either policy. -/
theorem proved_sound {p : Policy} (h : decide_ p c r f = .proved why) : r = .ok (some why) ∧ f why = .proved := by
  rw [table] at h
  split at h <;> (try split at h) <;> simp_all

/-- **After a rejection `recovered` says what the reader says, whatever that is**: the kernel isn't asked, so a proof that fails can't be noticed. -/
theorem unasked : decide_ .recovered (.rejected : Check α) (.ok (some why)) f = .read why := rfl

/-- So `recovered` doesn't depend on the proofs there. -/
theorem no_proof : decide_ .recovered (.rejected : Check α) r f = decide_ .recovered .rejected r g := by
  rw [table, table]; rcases r with t | _ | why <;> rfl

/-- **What `every` says where `recovered` gives a reason that was only read**: the same reason with a proof, or that there is none. -/
theorem read_every (h : decide_ .recovered c r f = .read why) :
    decide_ .every c r f = match f why with | .proved => .proved why | .rejected => .unexplained .unproved | .stopped s => .unexplained (.proving s) := by
  rw [table] at h ⊢
  rcases c with a | _ | s <;> rcases r with t | _ | w <;> simp_all
  · cases f why <;> rfl
  · split at h <;> cases h

/-- **Whatever `every` explains, `recovered` explains**, with the same reason. -/
theorem no_less (h : decide_ .every c r f = .proved why) : decide_ .recovered c r f = .proved why ∨ decide_ .recovered c r f = .read why := by
  rcases c with a | _ | s
  · exact .inl ((same (by intro e; cases e)).symm.trans h)
  · obtain ⟨rfl, -⟩ := proved_sound h
    exact .inr rfl
  · exact .inl ((same (by intro e; cases e)).symm.trans h)

end

/-! ## The phases in Lean -/

open Lean Meta Elab
open Cleap.Bridge.M19Confirm (Asked readAsked readRefusal confirmCmd refuse)
open Cleap.Bridge.GraphGen (addGenThm)

/-- The points between two phases. -/
inductive Gap where
  | beforeRead
  | beforeProof
  | beforeInstall
  deriving DecidableEq

/-- How the phases run. -/
structure Setup where
  limits : Limits := {}
  /-- For tests: what happens between two phases. An interruption that arrives there is thrown there. -/
  between : Gap → BaseIO Unit := fun _ => pure ()

def Setup.gap (s : Setup) (g : Gap) : MetaM Unit := do
  s.between g
  Core.checkInterrupted

/-- **The check, whose theorem can be installed.** One check, on a thread of its own. It gives the lemma's name and the environment that has it, as `mkAuxLemma` would leave it. The caller's environment isn't changed yet, so an interruption before the installation leaves nothing. -/
def check (s : Setup) (statement : Expr) : MetaM (Check (Expr × Environment)) := do
  let env ← getEnv
  let key := { type := statement, isPrivate := !env.isExporting, defeq := false }
  if let some (name, []) := (auxLemmasExt.getState env).lemmas.find? key then return .passed (mkConst name, env)
  let name ← mkAuxDeclName (kind := `_proof)
  let decl := .thmDecl { name, levelParams := [], type := statement, value := ← mkEqRefl (mkConst ``Bool.true) }
  let b := s.limits.check
  match ← M132Fresh.checkAnew (← getEnv) (b.beats * 1000).toUSize b.depth.toUSize decl (← s.limits.token .check) with
  | .ok env => return .passed (mkConst name, auxLemmasExt.modifyState env fun t => ⟨t.lemmas.insert key (name, [])⟩)
  | .error .interrupted => throwInterruptException
  | .error .deepRecursion => return .stopped .depth
  | .error .deterministicTimeout => return .stopped .heartbeats
  | .error .excessiveMemory => return .stopped .memory
  | .error (.declTypeMismatch ..) => return .rejected
  | .error e => throwKernelException e

/-- **The evidence `w` judged by a policy, and installed if it is accepted**: the theorem `name`, by the generators' own function, as `#logic_neg_confirm` does it. `reader` reads a reason, and tests give another one. -/
def confirm (p : Policy) (s : Setup) (r : Asked) (w : Expr) (name : Name) (reader : Expr → MetaM (Option Refusal) := readRefusal) : MetaM (Answer Unit) := do
  if (← getEnv).contains name then refuse m!"`{name}` already exists; the generator does not overwrite or reuse it"
  let whole ← r.at_ ``refusal? ``refusalAny? w
  let answer ← judge p
    (check := do check s (← mkEq (← r.at_ ``M19Cert.confirm ``confirmAny w) (mkConst ``Bool.true)))
    (read := do s.gap .beforeRead; M116Stops.within s.limits.read (← s.limits.token .read) (reader whole))
    (prove := fun why => do
      s.gap .beforeProof
      M116Stops.kernelSays s.limits.reason (← mkEq whole (← mkAppM ``Option.some #[toExpr why])) (← s.limits.token .reason))
  match answer with
  | .proved why => return .proved why
  | .read why => return .read why
  | .unexplained x => return .unexplained x
  | .undecided x => return .undecided x
  | .accepted (ok, env) =>
    s.gap .beforeInstall
    setEnv env
    if let some lemma := ok.constName? then snapshotEnvLinterOptions lemma
    let proof ← match r.point? with
      | some (_, total) => mkAppM ``ExcludedBy.of #[ok, total]
      | none => mkAppM ``AbsentBy.of #[ok]
    addGenThm confirmCmd name (← r.at_ ``ExcludedBy ``AbsentBy w) proof
    return .accepted ()

def Answer.text {α : Type} : Answer α → String
  | .accepted _ => "accepted"
  | .proved why => s!"refused, proved: {why.text}"
  | .read why => s!"refused, as read: {why.text}"
  | .unexplained p => s!"rejected, without a reason: {p.text}"
  | .undecided s => s!"undecided: the check stopped at {s.text}"

end Cleap.Bridge.M132Policy
