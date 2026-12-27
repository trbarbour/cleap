import Cleap.Bridge.M132Policy

/-!
# Cleap.Bridge.M139Stop: a reason read after a stopped check, and a proof of it that counts nothing (step M139, an experiment)

doc/TASK-LEAN-AFTER-1033.md M139; doc/reports/REPORT-M139.md. No command uses this. When the kernel stops at a limit, `#logic_neg_confirm` still names a wrong line if reduction in `Meta` finds one (steps M107A, M128A). No kernel has seen that reason. Three ways to treat it:

- `raw`: say it, as the command does;
- `whole`: let the kernel compute the command's own refusal and compare (step M132's `recovered`). It counts the public numbers, as the check did, and mostly stops where the check stopped;
- `linked`: let the kernel compute the *equal* refusal from the numbers (`M107Read.refusalAt`), and check the theorem that links the two. Nothing is counted.

All three do the same after an accepted and after a rejected check. A reason that fails its proof isn't said: the answer is "undecided", as without a reason.
-/

open Cleap.Source
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M107Read (Reads About refusalAt)
open Cleap.Bridge.M116Stops (Stop Silent Verdict Budget Limits)
open Cleap.Bridge.M132Policy (Check Answer Gap Setup judge)

namespace Cleap.Bridge.M139Stop

/-! ## The decision -/

/-- What becomes of a reason that is read after a stopped check. -/
inductive Route where
  | raw
  | whole
  | linked
  deriving DecidableEq

/-- The command's decision since step M128A: after a stop, a reason that is read is said. Elsewhere it is step M132's. -/
def judgeRaw {m : Type → Type} [Monad m] {α : Type} (check : m (Check α)) (read : m (Except Stop (Option Refusal))) : m (Answer α) := do
  match ← check with
  | .passed a => return .accepted a
  | .rejected => M132Policy.explain .recovered none read fun _ => return .proved
  | .stopped s => match ← read with
    | .ok (some why) => return .read why
    | _ => return .undecided s

section
variable {α : Type} {c : Check α} {r : Except Stop (Option Refusal)} {f : Refusal → Verdict} {why : Refusal}

/-- `judgeRaw` on answers that are given. -/
def raw (c : Check α) (r : Except Stop (Option Refusal)) : Answer α := judgeRaw (m := Id) c r
/-- The decision of both other routes on answers that are given. -/
def proving (c : Check α) (r : Except Stop (Option Refusal)) (f : Refusal → Verdict) : Answer α := M132Policy.decide_ .recovered c r f

/-- **They differ only where the check stopped and a reason was read.** -/
theorem same (h : ∀ s, c = .stopped s → ∀ why, r ≠ .ok (some why)) : raw c r = proving c r f := by
  rcases c with a | _ | s <;> rcases r with t | _ | w
  all_goals first | rfl | exact absurd rfl (h s rfl w)

/-- **What `raw` says there rests on the reader alone**: right evidence whose check stops is called refused if the reader errs. -/
theorem raw_repeats {s : Stop} : raw (.stopped s : Check α) (.ok (some why)) = .read why := rfl

/-- **After a stop, the other routes say a reason only with the kernel's proof.** -/
theorem stopped_sound {s : Stop} : proving (.stopped s : Check α) r f = .proved why ↔ r = .ok (some why) ∧ f why = .proved := by
  constructor
  · exact M132Policy.proved_sound
  · rintro ⟨rfl, h⟩
    unfold proving
    rw [M132Policy.table]
    simp only [h]

/-- And never one that was only read. -/
theorem stopped_never_read {s : Stop} : proving (.stopped s : Check α) r f ≠ .read why := by
  unfold proving
  rw [M132Policy.table]
  rcases r with t | _ | w <;> simp only [] <;> (try split) <;> nofun

/-- Without the proof, it is what is said without a reason. -/
theorem stopped_unproved {s : Stop} (h : f why ≠ .proved) : proving (.stopped s : Check α) (.ok (some why)) f = .undecided s := by
  unfold proving
  rw [M132Policy.table]
  cases hf : f why with
  | proved => exact absurd hf h
  | rejected => simp only [hf]
  | stopped t => simp only [hf]

end

/-! ## The link: the command's refusal, from the numbers -/

section
variable {Γ : Ctx} {t : Ty} {ρ : Env Γ} {ns : List Nat} {u : Val t} {n : Nat}

theorem reads_nil : Reads .nil [] := rfl

/-- A value that isn't written with `Val.ofNat`: the kernel computes its number. -/
theorem reads_cons (hn : u.num?.getD 0 = n) (h : Reads ρ ns) : Reads (.cons u ρ) (n :: ns) := ⟨hn, h⟩

variable {a : Ty} {e : Tm Γ a} {v : Val a} {m : Option Nat} {D : Derivation} {tbl : Table libXV.Root} {why : Refusal}

/-- **The command's own refusal, proved from the numbers**, for a request about every value. -/
theorem linkAny (h : Reads ρ ns) (hw : refusalAt tbl ns e D .guards = some why) : refusalAny? tbl ρ e (.guards D) = some why := (M107Read.refusalAny?_at h).trans hw

/-- The same about one value, with evidence about the guards. -/
theorem linkGuards (h : Reads ρ ns) (hw : refusalAt tbl ns e D .guards = some why) : refusal? tbl ρ e v (.guards D) = some why := (M107Read.refusal?_at h).trans hw

/-- The same with the value's equation. -/
theorem linkValue (h : Reads ρ ns) (hv : v.num? = m) (hw : refusalAt tbl ns e D (.value m) = some why) : refusal? tbl ρ e v (.value D) = some why :=
  (M107Read.refusal?_valueAt h hv).trans hw

end

open Lean Meta Elab
open Cleap.Bridge.M19Confirm (Asked readRefusal confirmCmd refuse)
open Cleap.Bridge.GraphGen (addGenThm)
open Cleap.Bridge.NegTableGen (readDepth)

/-- A proof of `Reads ρ ns`. A value written with `Val.ofNat` isn't counted. Nothing if the environment isn't built from its parts. -/
def readsProof : List Nat → Expr → MetaM (Option Expr)
  | [], ρ => do
    unless (← withTransparency .all (whnf ρ)).isAppOfArity ``Env.nil 0 do return none
    return some (mkConst ``reads_nil)
  | n :: ns, ρ => do
    let ρ ← withTransparency .all (whnf ρ)
    unless ρ.isAppOfArity ``Env.cons 4 do return none
    let some h ← readsProof ns ρ.appArg! | return none
    let args := ρ.getAppArgs
    if (← M107Read.numeral? readDepth args[2]!).isSome then
      return some (mkApp5 (mkConst ``M107Read.Reads.numeral) args[0]! args[3]! (toExpr ns) (mkNatLit n) h)
    let hn ← mkEqRefl (mkNatLit n)
    return some (mkAppN (mkConst ``reads_cons) #[args[0]!, args[1]!, args[3]!, toExpr ns, args[2]!, mkNatLit n, hn, h])

/-- **A proof of `whole = some why` that counts no public number**, for the kernel to check. `whole` is the command's own refusal at `w`. Nothing for evidence that isn't a derivation, and where a number can't be read. -/
def linkedProof (r : Asked) (w : Expr) (why : Refusal) : MetaM (Option Expr) := do
  let w ← withTransparency .all (whnf w)
  -- Which link there is comes first: without one the environment isn't read, since that can stop.
  let guards := w.isAppOfArity ``Evidence.guards 1
  unless guards || (r.point?.isSome && w.isAppOfArity ``Evidence.value 1) do return none
  let D := w.appArg!
  let some ns ← M107Read.readNums readDepth r.ρ | return none
  let some h ← readsProof ns r.ρ | return none
  let hw ← mkEqRefl (← mkAppM ``Option.some #[toExpr why])
  let whole (thm : Name) (v? : Option Expr) (extra : Array Expr) : MetaM Expr := do
    let args := (← whnf (← inferType r.ρ)).getAppArgs
    let ty ← whnf (← inferType r.body)
    return mkAppN (mkConst thm) (#[args[0]!, r.ρ, toExpr ns, ty.getAppArgs[1]!, r.body] ++ v?.toArray ++ extra)
  match r.point?, guards with
  | none, _ => return some (← whole ``linkAny none #[D, r.tbl, toExpr why, h, hw])
  | some (v, _), true => return some (← whole ``linkGuards (some v) #[D, r.tbl, toExpr why, h, hw])
  | some (v, _), false =>
    let some m ← M107Read.readNum v | return none
    let hv ← match ← M107Read.numeral? readDepth v, m with
      | some _, some n => pure (mkApp (mkConst ``PairSound.num?_ofNat) (mkNatLit n))
      | _, _ => mkEqRefl (toExpr m)
    return some (← whole ``linkValue (some v) #[toExpr m, D, r.tbl, toExpr why, h, hv, hw])

/-! ## The phases -/

/-- The kernel's refusal of a proof, by the constructor of the kernel's exception. An interruption is thrown, and so is an exception that isn't about the proof. -/
def verdict (e : Kernel.Exception) : MetaM Verdict := do
  match e with
  | .interrupted => throwInterruptException
  | .deepRecursion => return .stopped .depth
  | .deterministicTimeout => return .stopped .heartbeats
  | .excessiveMemory => return .stopped .memory
  | .declTypeMismatch .. => return .rejected
  | e => throwKernelException e

/-- **The kernel's answer to a proof of a reason**, on this thread with the whole heartbeat limit (step M128A). The environment isn't changed.

A wrong reason shows in one of two ways. The proof is `rfl` itself, and has another type than the statement. Or `rfl` is an argument of a `link` theorem, and doesn't fit there. The other arguments fit by construction or are `rfl` too. -/
def says (b : Budget) (statement proof : Expr) (token? : Option IO.CancelToken) : MetaM Verdict := do
  let decl := .thmDecl { name := `Cleap.Bridge.M139Stop.checked, levelParams := [], type := statement, value := proof }
  M128Verdict.countAnew
  match ← M116Stops.checkHere (← getEnv).toKernelEnv b decl token? with
  | .ok () => return .proved
  | .error (.appTypeMismatch ..) => return .rejected
  | .error e => verdict e

/-- The check of the evidence, as `M132Policy.check`: the lemma and the environment that has it. It stays on this thread. -/
def check (s : Setup) (statement : Expr) : MetaM (Check (Expr × Environment)) := do
  let env ← getEnv
  let key := { type := statement, isPrivate := !env.isExporting, defeq := false }
  if let some (name, []) := (auxLemmasExt.getState env).lemmas.find? key then return .passed (mkConst name, env)
  let name ← mkAuxDeclName (kind := `_proof)
  let decl := .thmDecl { name, levelParams := [], type := statement, value := ← mkEqRefl (mkConst ``Bool.true) }
  let b := s.limits.check
  M128Verdict.countAnew
  match ← M132Fresh.checkHere (← getEnv) (b.beats * 1000).toUSize b.depth.toUSize decl (← s.limits.token .check) with
  | .ok env => return .passed (mkConst name, auxLemmasExt.modifyState env fun t => ⟨t.lemmas.insert key (name, [])⟩)
  | .error e => match ← verdict e with
    | .stopped l => return .stopped l
    | _ => return .rejected

/-- The command's reader. What stops it is a value, and any other failure is no reason. -/
def reading (r : Asked) (w : Expr) : MetaM (Except Stop (Option Refusal)) := do
  match ← M19Confirm.readReason r w with
  | .ok why? => return .ok why?
  | .error e => return if e.isMaxRecDepth then .error .depth else if e.isMaxHeartbeat then .error .heartbeats else .ok none

/-- The kernel's answer to a reason. -/
def prove (route : Route) (l : Limits) (r : Asked) (w : Expr) (why : Refusal) : MetaM Verdict := do
  let whole ← r.at_ ``refusal? ``refusalAny? w
  let some? ← mkAppM ``Option.some #[toExpr why]
  let statement ← mkEq whole some?
  let token? ← l.token .reason
  if route == .linked then
    match ← M116Stops.within l.reason token? (linkedProof r w why) with
    | .error s => return .stopped s
    | .ok (some proof) => return ← says l.reason statement proof token?
    -- Evidence that isn't a derivation: nothing to link.
    | .ok none => pure ()
  says l.reason statement (← mkEqRefl some?) token?

/-- **The evidence `w` judged and, if it is accepted, installed as the command does it.** Any other answer leaves the environment as it was. `reader` reads a reason, and tests give another one. -/
def confirm (route : Route) (s : Setup) (r : Asked) (w : Expr) (name : Name) (reader : Asked → Expr → MetaM (Except Stop (Option Refusal)) := reading) : MetaM (Answer Unit) := do
  let before ← getEnv
  if before.contains name then refuse m!"`{name}` already exists; the generator does not overwrite or reuse it"
  let check := do check s (← mkEq (← r.at_ ``M19Cert.confirm ``confirmAny w) (mkConst ``Bool.true))
  let read := do
    s.gap .beforeRead
    match ← M116Stops.within s.limits.read (← s.limits.token .read) (reader r w) with
    | .ok x => return x
    | .error l => return .error l
  let answer ← if route == .raw then judgeRaw check read else
    judge .recovered check read fun why => do
      s.gap .beforeProof
      prove route s.limits r w why
  let refusal (a : Answer Unit) : MetaM (Answer Unit) := do setEnv before; return a
  match answer with
  | .proved why => refusal (.proved why)
  | .read why => refusal (.read why)
  | .unexplained x => refusal (.unexplained x)
  | .undecided x => refusal (.undecided x)
  | .accepted (ok, env) =>
    s.gap .beforeInstall
    setEnv env
    let proof ← match r.point? with
      | some (_, total) => mkAppM ``ExcludedBy.of #[ok, total]
      | none => mkAppM ``AbsentBy.of #[ok]
    addGenThm confirmCmd name (← r.at_ ``ExcludedBy ``AbsentBy w) proof
    return .accepted ()

end Cleap.Bridge.M139Stop
