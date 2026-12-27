import Cleap.Bridge.A4Tests
import Cleap.Bridge.A5Tests
import Cleap.Bridge.A6Tests
import Cleap.Bridge.E11Client
import Cleap.Bridge.E9Tests
import Cleap.Bridge.M101Tests
import Cleap.Bridge.M10Tests
import Cleap.Bridge.M11Tests
import Cleap.Bridge.M12Tests
import Cleap.Bridge.M13Tests
import Cleap.Bridge.M16Tests
import Cleap.Bridge.M17Tests
import Cleap.Bridge.M18Tests
import Cleap.Bridge.M1Tests
import Cleap.Bridge.M20Tests
import Cleap.Bridge.M21Tests
import Cleap.Bridge.M25Tests
import Cleap.Bridge.M27Tests
import Cleap.Bridge.M29Tests
import Cleap.Bridge.M2Tests
import Cleap.Bridge.M31Tests
import Cleap.Bridge.M32Tests
import Cleap.Bridge.M35Tests
import Cleap.Bridge.M36Tests
import Cleap.Bridge.M37Tests
import Cleap.Bridge.M3Tests
import Cleap.Bridge.M44Tests
import Cleap.Bridge.M45Tests
import Cleap.Bridge.M46Tests
import Cleap.Bridge.M48ConfirmTests
import Cleap.Bridge.M49Tests
import Cleap.Bridge.M52Tests
import Cleap.Bridge.M53Tests
import Cleap.Bridge.M55Tests
import Cleap.Bridge.M56Tests
import Cleap.Bridge.M58Tests
import Cleap.Bridge.M59Tests
import Cleap.Bridge.M5Tests
import Cleap.Bridge.M60Tests
import Cleap.Bridge.M61Tests
import Cleap.Bridge.M64Tests
import Cleap.Bridge.M66Tests
import Cleap.Bridge.M68Tests
import Cleap.Bridge.M69Tests
import Cleap.Bridge.M70Tests
import Cleap.Bridge.M71Tests
import Cleap.Bridge.M73Tests
import Cleap.Bridge.M75Tests
import Cleap.Bridge.M76Tests
import Cleap.Bridge.M77Tests
import Cleap.Bridge.M78Tests
import Cleap.Bridge.M79Tests
import Cleap.Bridge.M7MaxTests
import Cleap.Bridge.M80Tests
import Cleap.Bridge.M84Tests
import Cleap.Bridge.M85Tests
import Cleap.Bridge.M87Tests
import Cleap.Bridge.M89Tests
import Cleap.Bridge.M8Tests
import Cleap.Bridge.M90Tests
import Cleap.Bridge.M92Tests
import Cleap.Bridge.M93Tests
import Cleap.Bridge.M95Tests
import Cleap.Bridge.M96Tests
import Cleap.Bridge.M98Tests
import Cleap.Bridge.M99Tests
import Cleap.Bridge.M9Tests
import Cleap.Bridge.P23Tests
import Cleap.Bridge.R2Tests
import Cleap.Bridge.R3Tests
import Cleap.Bridge.R4Tests
import Cleap.Tests.M19Tests
import Cleap.Tests.M39Tests
import Cleap.Tests.M47Tests
import Cleap.Tests.M50ATests
import Cleap.Tests.M50Tests
import Cleap.Tests.M67Tests
import Cleap.Tests.M74Tests
import Cleap.Tests.M81ATests
import Cleap.Tests.M81Tests
import Cleap.Tests.M86Tests
import Cleap.Tests.M91Tests
import Measure

/-!
# Step M121: the derivations in the landed modules

For each constant of the tree whose type applies one of the checks to a derivation without free variables it prints the module, the constant, the check and whether it accepts, the unknowns, the rows and the derivation.
A derivation that is a constant but stands in no such type is printed with `-` for the check. `run.sh` runs this.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M23Round M121Measure

namespace M121Scan

abbrev Rows := List (List Int × Int)

def pairs (cs : List Cleap.Bridge.LeastPoint.Con) : Rows := cs.map fun c => (c.cs, c.k)

/-- The rows of a request as a list of pairs, and the number of unknowns, for each of the three checks. -/
partial def asked (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let args := e.getAppArgs
  let rows (cs : Expr) := mkAppM ``pairs #[cs]
  if e.isAppOfArity ``Cleap.Bridge.M23Round.check 3 then return some (args[0]!, ← rows args[1]!, args[2]!)
  if e.isAppOfArity ``checkGuards 5 then
    let s ← mkAppM ``Cleap.Bridge.LeastPoint.system #[← mkAppM ``Cleap.Bridge.SumFibre.numIx #[args[2]!], mkNatLit 0, args[3]!]
    return some (← mkAppM ``Prod.fst #[s], ← rows (← mkAppM ``Prod.snd #[s]), args[4]!)
  if e.isAppOfArity ``checkValue 6 then
    let s ← mkAppM ``Cleap.Bridge.LeastPoint.valueSystem #[args[2]!, args[3]!, args[4]!]
    return some (← mkAppM ``Prod.fst #[s], ← rows (← mkAppM ``Prod.snd #[s]), args[5]!)
  let c := ``Cleap.Bridge.M19Cert.AbsentBy
  if e.isAppOfArity c 6 && args[5]!.isAppOfArity ``Cleap.Bridge.M19Cert.Evidence.guards 1 then
    return ← asked (← mkAppM ``checkGuards #[args[3]!, args[4]!, args[5]!.appArg!])
  let c := ``Cleap.Bridge.M19Cert.ExcludedBy
  if e.isAppOfArity c 7 && args[6]!.isAppOfArity ``Cleap.Bridge.M19Cert.Evidence.value 1 then
    return ← asked (← mkAppM ``checkValue #[args[3]!, args[4]!, args[5]!, args[6]!.appArg!])
  return none

/-! ## Values read off closed terms, by the kernel's reduction

The compiler can't run a term that holds a query, so nothing is compiled here. -/

def head (e : Expr) : MetaM (Name × Array Expr) := do
  let x ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  if let .lit (.natVal n) := x then return (`literal, #[mkRawNatLit n])
  let some c := x.getAppFn.constName? | throwError "no constructor: {x}"
  return (c, x.getAppArgs)

partial def nat (e : Expr) : MetaM Nat := do
  match ← head e with
  | (`literal, #[.lit (.natVal n)]) => return n
  | (``Nat.zero, _) => return 0
  | (``Nat.succ, #[a]) => return (← nat a) + 1
  | (c, _) => throwError "no number: {c}"

def int (e : Expr) : MetaM Int := do
  match ← head e with
  | (``Int.ofNat, #[a]) => return Int.ofNat (← nat a)
  | (``Int.negSucc, #[a]) => return Int.negSucc (← nat a)
  | (c, _) => throwError "no whole number: {c}"

partial def list {α : Type} (item : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  match ← head e with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, more]) => return (← item a) :: (← list item more)
  | (c, _) => throwError "no list: {c}"

def pair {α β : Type} (a : Expr → MetaM α) (b : Expr → MetaM β) (e : Expr) : MetaM (α × β) := do
  match ← head e with
  | (``Prod.mk, #[_, _, x, y]) => return (← a x, ← b y)
  | (c, _) => throwError "no pair: {c}"

def src (e : Expr) : MetaM Src := do
  match ← head e with
  | (``Src.row, #[a]) => return .row (← nat a)
  | (``Src.line, #[a]) => return .line (← nat a)
  | (``Src.unknown, #[a]) => return .unknown (← nat a)
  | (c, _) => throwError "no source: {c}"

def rule (e : Expr) : MetaM Rule := do
  match ← head e with
  | (``Rule.sum, #[a]) => return .sum (← list (pair int src) a)
  | (``Rule.div, #[a, b]) => return .div (← nat a) (← src b)
  | (c, _) => throwError "no rule: {c}"

def line (e : Expr) : MetaM Line := do
  match ← head e with
  | (``Line.mk, #[a, b]) => return ⟨← rule a, ← pair (list int) int b⟩
  | (c, _) => throwError "no line: {c}"

def derivation (e : Expr) : MetaM Derivation := do
  match ← head e with
  | (``Derivation.mk, #[a, b]) => return ⟨← list line a, ← src b⟩
  | (c, _) => throwError "no derivation: {c}"

/-- The applications of a check in a statement. -/
def applications (e : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  let _ ← Meta.transform e (pre := fun x => do
    if [``Cleap.Bridge.M23Round.check, ``checkGuards, ``checkValue, ``Cleap.Bridge.M19Cert.AbsentBy, ``Cleap.Bridge.M19Cert.ExcludedBy].any x.isAppOf then found.modify (·.push x)
    return .continue)
  found.get

/-- What one application says, if it has no variable: the reply of the check, the request and the derivation. -/
def application (x : Expr) : MetaM (Option (String × String)) := do
  if x.hasFVar || x.hasLooseBVars then return none
  let some (n, rows, D) ← asked x | return none
  let (n, rows, D) := (← nat n, ← list (pair (list int) int) rows, ← derivation D)
  let ok := (Cleap.Bridge.M23Round.check n (rows.map fun r => ⟨0, r.1, r.2⟩) D).isNone
  return some (if ok then "accepted" else "refused", s!"{n}\t{";".intercalate (rows.map showRow)}\t{showDerivation D}")

def constant (name : Name) : MetaM String := do
  return s!"0\t\t{showDerivation (← derivation (mkConst name))}"

/-- `none` where `x` fails. -/
def orNone (x : MetaM (Option (String × String))) : MetaM (Option (String × String)) := do
  try x catch _ => return none

def scan : MetaM Unit := do
  let env ← getEnv
  let seen ← IO.mkRef ({} : Std.HashSet String)
  let skipped ← IO.mkRef 0
  let lines ← IO.mkRef (#[] : Array String)
  for (name, info) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      let module := env.header.moduleNames[idx.toNat]!
      if module.getRoot == `Cleap then
        for x in ← applications info.type do
          match ← orNone (application x) with
          | none => skipped.modify (· + 1)
          | some (said, text) =>
            unless (← seen.get).contains text do
              seen.modify (·.insert text)
              lines.modify (·.push s!"{module}\t{name}\t{said}\t{text}")
        if info.type.isConstOf ``Derivation && info.hasValue then
          if let some (said, text) ← orNone (return some ("-", ← constant name)) then
            lines.modify (·.push s!"{module}\t{name}\t{said}\t{text}")
  for l in (← lines.get).qsort (· < ·) do IO.println l
  IO.println s!"# {← skipped.get} uses with variables or without a value"

set_option maxHeartbeats 0 in
run_meta scan

end M121Scan
