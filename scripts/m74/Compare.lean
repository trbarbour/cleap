import Client
import Cleap.Bridge.M74Inputs

/-!
# One supplied point, checked in a command (step M74, private to this directory)

`m74 "WAY" "KEY" query [PUBLIC] [PRIVATE] VALUE` states `Derives (Inp.env (query.input PUBLIC)) query.body VALUE` for the generated query, proves it from the private numbers, and shows
the result. Where a guard fails it names the first one instead. **The statement is the same in each way.** `m74_show "KEY" query [PUBLIC] VALUE` is `#logic_neg_show` on the same request.

| Way | Check | Public inputs |
| --- | --- | --- |
| `old` | in successors, `reachOk`, `firstFail?` | successors |
| `checker` | in binary, `numberAt?`, `failsAt?` | counted once, `read` |
| `inputs` | the same | the numbers that the client wrote, `Supplied` |

A line has the key, the way, what came of it, and microseconds: to elaborate the request, to build statement and proof, for the kernel, and to make the text.
-/

open Lean Meta Elab Command
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.M74Inputs

namespace M74

inductive Way where
  | old | checker | inputs
  deriving DecidableEq, Repr

def Way.named? : String → Option Way
  | "old" => some .old | "checker" => some .checker | "inputs" => some .inputs | _ => none

def clocked {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (act : m α) : m (α × Nat) := do
  let a ← (IO.monoNanosNow : BaseIO Nat)
  let x ← act
  let b ← (IO.monoNanosNow : BaseIO Nat)
  return (x, (b - a) / 1000)

/-- What a request names, all of it elaborated and none of it evaluated. -/
structure Asked where
  env : Expr
  body : Expr
  pubs : List Nat
  privs : List Nat
  value : Nat

def ask (q : Name) (pubs privs : List Nat) (value : Nat) : TermElabM Asked := do
  let nums := (pubs.map fun n => Syntax.mkNumLit (toString n)).toArray
  let env ← Term.elabTerm (← `(Inp.env ($(mkCIdent (q ++ `input)) $nums*))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let body ← mkAppM ``NegQuery.body #[mkConst (q ++ `negQuery)]
  return ⟨← instantiateMVars env, body, pubs, privs, value⟩

/-- The query's name, from a name in scope: `#logic_neg_table` gives it an `input`. -/
def queryName (q : Ident) : CoreM Name :=
  return (← realizeGlobalConstNoOverload (mkIdentFrom q (q.getId ++ `input))).getPrefix

/-- `Supplied` for the public numbers. The context lists the last binder first. -/
def supplied (pubs : List Nat) : MetaM Expr :=
  pubs.foldlM (fun s u => mkAppM ``Supplied.add #[s, toExpr u]) (mkConst ``Supplied.nil)

def statement (a : Asked) : MetaM Expr := mkAppM ``Derives #[a.env, a.body, mkApp (mkConst ``Val.ofNat) (toExpr a.value)]

/-- `decide P`'s evaluation by the kernel, as `decide +kernel` leaves it. -/
def decided (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst (← mkEqRefl (mkConst ``true))

/-- The proof. Nothing of the check is evaluated here. -/
def proof (way : Way) (a : Asked) : MetaM Expr := do
  let us := toExpr a.privs
  let v := toExpr a.value
  match way with
  | .old =>
    let ok ← mkAppM ``Cleap.Bridge.ValueAnswer.reachOk #[us, a.env, a.body, mkApp (mkConst ``Val.ofNat) v]
    mkAppM ``Reaches.derives #[← mkAppM ``Cleap.Bridge.ValueAnswer.reachOk_sound #[← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← mkEq ok (mkConst ``true))]]
  | .checker =>
    let p ← mkEq (← mkAppM ``numberAt? #[us, ← mkAppM ``Cleap.Bridge.M50Numbers.read #[a.env], a.body]) (toExpr (some a.value))
    mkAppM ``valueResult #[← mkAppM ``reads_read #[a.env], ← decided p]
  | .inputs =>
    let s ← supplied a.pubs
    let p ← mkEq (← mkAppM ``numberAt? #[us, ← mkAppM ``Supplied.nums #[s], a.body]) (toExpr (some a.value))
    mkAppM ``Supplied.value #[s, ← decided p]

/-- The first guard that fails, by the kernel's evaluation. The three are equal (`Supplied.same_refusal`, `firstFail?_eq`). -/
def refusal (way : Way) (a : Asked) : MetaM (Option Nat) := do
  let us := toExpr a.privs
  let e ← match way with
    | .old => mkAppM ``Cleap.Bridge.AnyWitness.firstFail? #[us, a.env, a.body]
    | .checker => mkAppM ``failsAt? #[us, ← mkAppM ``Cleap.Bridge.M50Numbers.read #[a.env], a.body]
    | .inputs => mkAppM ``failsAt? #[us, ← mkAppM ``Supplied.nums #[← supplied a.pubs], a.body]
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  unless r.isAppOfArity ``Option.some 2 do return none
  let k ← ofExceptKernelException (Kernel.whnf (← getEnv) {} r.appArg!)
  return k.rawNatLit?

def kernel (type value : Expr) : MetaM (Except MessageData Unit) := do
  let opts ← getOptions
  let decl := .thmDecl { name := `_m74, levelParams := [], type, value }
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none with
  | .error x => return .error (x.toMessageData opts)
  | .ok _ => return .ok ()

syntax "m74 " str str ident "[" num,* "]" "[" num,* "]" num : command
elab_rules : command
  | `(m74 $way:str $key:str $q:ident [$ps:num,*] [$us:num,*] $v:num) => liftTermElabM do
    let some w := Way.named? way.getString | throwError "no such way"
    let q ← queryName q
    let nats (xs : Array (TSyntax `num)) := (xs.map (·.getNat)).toList
    let (a, t1) ← clocked (ask q (nats ps.getElems) (nats us.getElems) v.getNat)
    let ((type, value), t2) ← clocked (do return (← statement a, ← proof w a) : TermElabM (Expr × Expr))
    let (r, t3) ← clocked (do
      match ← kernel type value with
      | .ok _ => return (.ok () : Except (Option Nat) Unit)
      | .error _ => return .error (← refusal w a) : TermElabM (Except (Option Nat) Unit))
    let (text, t4) ← clocked (match r with
      | .ok _ => (do return s!"result: {(← ppExpr type).pretty}" : TermElabM String)
      | .error (some g) => pure s!"refused: guard {g} fails"
      | .error none => pure "refused: no guard fails, or the kernel gave up")
    IO.println s!"RUN\t{key.getString}\t{way.getString}\t{text.replace "\n" " "}\t{t1} {t2} {t3} {t4}"

syntax "m74_show " str ident "[" num,* "]" num : command
elab_rules : command
  | `(m74_show $key:str $q:ident [$ps:num,*] $v:num) => do
    let q ← liftCoreM (queryName q)
    let nums := ps.getElems
    let before := (← get).messages
    modify fun s => { s with messages := {} }
    let (_, t) ← clocked (elabCommand (← `(#logic_neg_show $(mkCIdent (q ++ `reply)) (Request.value ($(mkCIdent (q ++ `input)) $nums*) (.ofNat $v)) $(mkCIdent (q ++ `run)))))
    let ms := (← get).messages.toList
    modify fun s => { s with messages := before }
    let text := "; ".intercalate (← ms.mapM fun m => m.data.toString)
    IO.println s!"RUN\t{key.getString}\tshow\t{(text.takeWhile (· != '\n')).toString}\t{t}"

end M74
