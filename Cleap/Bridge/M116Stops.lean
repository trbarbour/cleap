import Cleap.Bridge.M19Confirm
import Cleap.Bridge.NegShow

/-!
# Cleap.Bridge.M116Stops: a check that ran out of resources, told apart from bad evidence (step M116, an experiment)

doc/TASK-LEAN-AFTER-976.md M116; doc/reports/REPORT-M116.md. No command uses this. `#logic_neg_confirm` checks evidence in the kernel, and after any failure it reads a reason by reduction. Both can run out of
depth or of heartbeats, and the kernel's own message for that is an ordinary error, like the one for bad evidence. `outcome` keeps the cases apart, by constructors and never by the text of a message.

| Outcome | What it rests on |
| --- | --- |
| `accepted` | the kernel proved `confirm … = true` |
| `refused why` | the kernel proved `refusal? … = some why`. By `refused` the evidence then doesn't check, and by `line_sound` the line that is named is the first wrong one |
| `unexplained p` | the kernel finished and rejected the equation. No reason is given, and `p` says why not |
| `undecided s` | the kernel stopped at the limit `s`. This says nothing about the evidence |

**Three limits, each with its own budget**: the check, the reading of a reason (`M19Confirm.readRefusal`, as it is) and the proof of that reason. The kernel compares its count of heartbeats with the limit, and that
count goes on from one check to the next on the same thread. So each check here has a thread of its own, and starts at 0. An interruption is never an outcome: it is thrown.
-/

open Cleap.Source
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.LeastPoint (system valueSystem)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation Why Refused find wrong checkGuards checkValue)

namespace Cleap.Bridge.M116Stops

variable {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a}

/-! ## What a refusal says -/

/-- **A proved reason excludes acceptance**, for one value. -/
theorem refused {v : Val a} {w : Evidence} {why : Refusal} (h : refusal? tbl ρ e v w = some why) : confirm tbl ρ e v w = false := by
  cases hc : confirm tbl ρ e v w
  · rfl
  · rw [refusal?_none.mpr hc] at h; cases h

/-- The same for every value. -/
theorem refusedAny {w : Evidence} {why : Refusal} (h : refusalAny? tbl ρ e w = some why) : confirmAny tbl ρ e w = false := by
  cases hc : confirmAny tbl ρ e w
  · rfl
  · rw [refusalAny?_none.mpr hc] at h; cases h

/-- A reason of the check with every value, read as the derivation's own check. -/
theorem guards_reason {D : Derivation} {r : Refused} (h : refusalAny? tbl ρ e (.guards D) = some (.derivation r)) : checkGuards ρ e D = some r := by
  unfold refusalAny? at h
  split at h
  · unfold refusal? at h
    split at h
    · split at h
      · cases h
      · unfold whyNot at h
        cases hc : checkGuards ρ e D <;> simp_all
    · cases h
  · cases h

/-- The same for a requested value. -/
theorem value_reason {v : Val a} {D : Derivation} {r : Refused} (h : refusal? tbl ρ e v (.value D) = some (.derivation r)) : checkValue ρ e v D = some r := by
  unfold refusal? at h
  split at h
  · split at h
    · cases h
    · unfold whyNot at h
      cases hc : checkValue ρ e v D <;> simp_all
  · cases h

/-- **A proved line is the first wrong one**: it doesn't follow, for the reason given, and each line before it does. -/
theorem line_sound {D : Derivation} {i : Nat} {why : Why} (h : refusalAny? tbl ρ e (.guards D) = some (.derivation (.line i why))) :
    let (n, gs) := system (numIx ρ) 0 e
    (∃ l, D.lines[i]? = some l ∧ wrong n (find n gs D.lines i) l = some why) ∧
      ∀ j l, j < i → D.lines[j]? = some l → wrong n (find n gs D.lines j) l = none :=
  M48Reason.check_line.mp (guards_reason h)

/-- The same for a requested value, whose equation is among the rows. -/
theorem line_sound_value {v : Val a} {D : Derivation} {i : Nat} {why : Why} (h : refusal? tbl ρ e v (.value D) = some (.derivation (.line i why))) :
    let (n, gs) := valueSystem ρ e v
    (∃ l, D.lines[i]? = some l ∧ wrong n (find n gs D.lines i) l = some why) ∧
      ∀ j l, j < i → D.lines[j]? = some l → wrong n (find n gs D.lines j) l = none :=
  M48Reason.check_line.mp (value_reason h)

/-! ## Limits and outcomes -/

/-- The limits of one stage: the depth of recursion, and thousands of heartbeats. 0 heartbeats is no limit. -/
structure Budget where
  depth : Nat := 512
  beats : Nat := 200000

/-- The three stages. -/
inductive Stage where
  | check
  | read
  | reason
  deriving DecidableEq

/-- The limit that a stage stopped at. -/
inductive Stop where
  | depth
  | heartbeats
  | memory
  deriving DecidableEq

/-- Why rejected evidence has no reason. -/
inductive Silent where
  /-- Reduction stopped at a limit. -/
  | reading (s : Stop)
  /-- Reduction gave no refusal. -/
  | unread
  /-- The kernel stopped at a limit when it checked the reason that was read. -/
  | proving (s : Stop)
  /-- The kernel doesn't confirm the reason that was read. -/
  | unproved

/-- What a caller learns. -/
inductive Outcome where
  | accepted
  | refused (why : Refusal)
  | unexplained (by_ : Silent)
  | undecided (s : Stop)

def Stop.text : Stop → String
  | .depth => "the depth limit"
  | .heartbeats => "the heartbeat limit"
  | .memory => "the memory limit"

def Silent.text : Silent → String
  | .reading s => s!"reading the reason stopped at {s.text}"
  | .unread => "no reason could be read"
  | .proving s => s!"the reason that was read isn't confirmed: the kernel stopped at {s.text}"
  | .unproved => "the reason that was read isn't confirmed"

def Outcome.text : Outcome → String
  | .accepted => "accepted"
  | .refused why => s!"refused: {why.text}"
  | .unexplained p => s!"rejected, without a reason: {p.text}"
  | .undecided s => s!"undecided: the check stopped at {s.text}. This says nothing about the evidence"

/-! ## The stages -/

open Lean Meta

deriving instance ToExpr for AbsCases.RootX
deriving instance ToExpr for ValRule.ValRoot
/-- A rule of the command's library as a term. -/
instance : ToExpr libXV.Root where
  toExpr
    | .inl x => mkApp3 (mkConst ``Sum.inl [0, 0]) (mkConst ``AbsCases.RootX) (mkConst ``ValRule.ValRoot) (toExpr (α := AbsCases.RootX) x)
    | .inr x => mkApp3 (mkConst ``Sum.inr [0, 0]) (mkConst ``AbsCases.RootX) (mkConst ``ValRule.ValRoot) (toExpr (α := ValRule.ValRoot) x)
  toTypeExpr := mkApp2 (mkConst ``Sum [0, 0]) (mkConst ``AbsCases.RootX) (mkConst ``ValRule.ValRoot)
deriving instance ToExpr for M23Round.Why
deriving instance ToExpr for M23Round.Refused
deriving instance ToExpr for M15Sum.Refusal
deriving instance ToExpr for M19Cert.Refusal

/-- What the kernel says about a statement that should hold by computation. -/
inductive Verdict where
  | proved
  | rejected
  | stopped (s : Stop)

/-- The kernel's check as an action. A function of its own, never inlined: the check is pure, and the compiler otherwise runs it where the action is made, on the caller's thread and count. -/
@[noinline] def checkHere (env : Kernel.Environment) (b : Budget) (decl : Declaration) (token? : Option IO.CancelToken) : BaseIO (Except Kernel.Exception Unit) := do
  return (env.addDeclCore (b.beats * 1000).toUSize b.depth.toUSize decl token?).map fun _ => ()

/-- **The kernel's answer to `statement`, by `rfl`**, on a thread of its own. The environment isn't changed. The answer is read from the constructor of the kernel's exception. An interruption is thrown, and so is an
exception that isn't about the proof. -/
def kernelSays (b : Budget) (statement : Expr) (token? : Option IO.CancelToken) : MetaM Verdict := do
  let some (_, _, rhs) := statement.eq? | throwError "internal: not an equation: {statement}"
  let decl := Declaration.thmDecl { name := `Cleap.Bridge.M116Stops.checked, levelParams := [], type := statement, value := ← mkEqRefl rhs }
  let env := (← getEnv).toKernelEnv
  match ← IO.wait (← BaseIO.asTask (checkHere env b decl token?) (prio := .dedicated)) with
  | .ok () => return .proved
  | .error .interrupted => throwInterruptException
  | .error .deepRecursion => return .stopped .depth
  | .error .deterministicTimeout => return .stopped .heartbeats
  | .error .excessiveMemory => return .stopped .memory
  | .error (.declTypeMismatch ..) => return .rejected
  | .error e => throwKernelException e

/-- `x` within the limits, counted from here. Limits are a value, an interruption or any other error is thrown. -/
def within {α : Type} (b : Budget) (token? : Option IO.CancelToken) (x : MetaM α) : MetaM (Except Stop α) :=
  withOptions (fun o => maxHeartbeats.set (maxRecDepth.set o b.depth) b.beats) <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := b.beats * 1000, cancelTk? := token? }) <| withCurrHeartbeats do
      tryCatchRuntimeEx (.ok <$> x) fun e => do
        if e.isMaxRecDepth then return .error .depth
        if e.isMaxHeartbeat then return .error .heartbeats
        throw e

/-- The limits of the three stages. -/
structure Limits where
  check : Budget := {}
  read : Budget := {}
  reason : Budget := {}
  /-- For tests: the stage that is interrupted. -/
  interrupt? : Option Stage := none

/-- The token of a stage: the caller's, or for a test one that is already set. -/
def Limits.token (l : Limits) (s : Stage) : MetaM (Option IO.CancelToken) := do
  if l.interrupt? != some s then return (← readThe Core.Context).cancelTk?
  let t ← IO.CancelToken.new
  t.set
  return some t

/-- **The outcome for evidence `w`.** Nothing is added to the environment. -/
def outcome (l : Limits) (r : M19Confirm.Asked) (w : Expr) : MetaM Outcome := do
  let whole ← r.at_ ``refusal? ``refusalAny? w
  let verdict ← kernelSays l.check (← mkEq (← r.at_ ``confirm ``confirmAny w) (mkConst ``Bool.true)) (← l.token .check)
  if let .proved := verdict then return .accepted
  -- What is known without a reason.
  let bare (p : Silent) : Outcome := match verdict with
    | .stopped s => .undecided s
    | _ => .unexplained p
  match ← within l.read (← l.token .read) (M19Confirm.readRefusal whole) with
  | .error s => return bare (.reading s)
  | .ok none => return bare .unread
  | .ok (some why) =>
    match ← kernelSays l.reason (← mkEq whole (← mkAppM ``Option.some #[toExpr why])) (← l.token .reason) with
    | .proved => return .refused why
    | .rejected => return bare .unproved
    | .stopped s => return bare (.proving s)

end Cleap.Bridge.M116Stops
