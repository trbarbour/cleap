import Cleap.Bridge.M107Read
import Cleap.Bridge.M137Cheap
import Cleap.Bridge.NegShow

/-!
# Cleap.Bridge.M224Data: the reason of a refusal, worked out from data (steps M224 and M224A)

doc/TASK-LEAN-AFTER-1702.md M224; doc/reports/REPORT-M224.md and REPORT-M224A.md. Reading the reason by reduction in `Meta` works out each line before the wrong one a second time, by a slower reducer than the kernel's. Here the query and the derivation are read as data, and the command's own function for a refusal runs on them as a compiled program.

* `dataOf`, `bodyOf`, `aboutOf`: the evidence and the query as data. They follow constructors and written numbers, and reduce nothing that is long. `none` for anything else.
* `refusalOf`: the command's refusal on data. `refusalOf_eq` proves that it is `M107Read.refusalAt`.
* `quick?`: the reason, if all of it is data.

`#logic_neg_confirm` uses this since step M224A, **only after the kernel has rejected the evidence**. What is read becomes a message and nothing else.
-/

namespace Cleap.Bridge.M224Data

open Lean Meta
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round
open Cleap.Bridge.NegTableGen (readDepth)

/-- A closed term of data, by reduction. `none` if it isn't data. Lean's limits and interruptions aren't caught here. -/
def read? (α : Type) [NegShow.FromExpr α] (e : Expr) : MetaM (Option α) := do
  try return NegShow.from? readDepth (← withTransparency .all (NegShow.normal readDepth e))
  catch _ => return none

/-! ## Evidence as data -/

/-- A natural number that is written with digits, with or without `OfNat`. -/
def nat? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .mdata _ e => nat? e
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal n))) (.app (.const ``instOfNatNat _) (.lit (.natVal m))) => if n = m then some n else none
  | _ => none

/-- An integer that is written with digits and perhaps a sign, with Lean's own instances. -/
def int? (e : Expr) : Option Int :=
  match e with
  | .mdata _ e => int? e
  | .app (.const ``Int.ofNat _) k => (nat? k).map Int.ofNat
  | .app (.const ``Int.negSucc _) k => (nat? k).map Int.negSucc
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Int _)) (.lit (.natVal n))) (.app (.const ``instOfNat _) (.lit (.natVal m))) => if n = m then some n else none
  | .app (.app (.app (.const ``Neg.neg _) (.const ``Int _)) (.const ``Int.instNegInt _)) k => (int? k).map (- ·)
  | _ => none

/-- The entries of a list of constructors. Lean binds the parts of a long one by `let`. `fuel` bounds the steps. -/
def entries : Nat → Expr → MetaM (Option (List Expr))
  | 0, _ => return none
  | fuel + 1, e => do
    let e ← if e.isLet || e.isMData || e.isHeadBetaTarget then whnfCore e else pure e
    match e with
    | .app (.const ``List.nil _) _ => return some []
    | .app (.app (.app (.const ``List.cons _) _) x) xs => return (← entries fuel xs).map (x :: ·)
    | _ => return none

/-- The head and its arguments, after unfolding nothing but `let`. -/
def parts (e : Expr) : MetaM (Name × Array Expr) := do
  let e ← if e.isLet || e.isMData || e.isHeadBetaTarget then whnfCore e else pure e
  return (e.getAppFn.constName?.getD .anonymous, e.getAppArgs)

def srcOf (e : Expr) : MetaM (Option Src) := do
  match ← parts e with
  | (``Src.row, #[i]) => return (nat? i).map .row
  | (``Src.line, #[i]) => return (nat? i).map .line
  | (``Src.unknown, #[i]) => return (nat? i).map .unknown
  | _ => return none

def ruleOf (e : Expr) : MetaM (Option M23Round.Rule) := do
  match ← parts e with
  | (``Rule.sum, #[ps]) =>
    let some ps ← entries readDepth ps | return none
    let read : Expr → MetaM (Option (Int × Src)) := fun p => do
      let (``Prod.mk, #[_, _, m, s]) ← parts p | return none
      let (some m, some s) := (int? m, ← srcOf s) | return none
      return some (m, s)
    let ps ← ps.mapM read
    return (ps.mapM id).map .sum
  | (``Rule.div, #[d, s]) =>
    let (some d, some s) := (nat? d, ← srcOf s) | return none
    return some (.div d s)
  | _ => return none

def rowOf (e : Expr) : MetaM (Option Row) := do
  let (``Prod.mk, #[_, _, cs, k]) ← parts e | return none
  let some cs ← entries readDepth cs | return none
  return (cs.mapM int?).bind fun cs => (int? k).map (cs, ·)

def lineOf (e : Expr) : MetaM (Option Line) := do
  checkSystem "the reason of a refusal"
  let (``Line.mk, #[how, says]) ← parts e | return none
  let (some how, some says) := (← ruleOf how, ← rowOf says) | return none
  return some ⟨how, says⟩

/-- **The derivation as data**, if it is written out. -/
def dataOf (D : Expr) : MetaM (Option Derivation) := do
  let (``Derivation.mk, #[ls, last]) ← parts D | return none
  let some ls ← entries readDepth ls | return none
  let some ls := (← ls.mapM lineOf).mapM id | return none
  return (← srcOf last).map (⟨ls, ·⟩)

/-! ## The reason -/

section Theory

open Cleap.Source (Ctx Ty Tm)
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M107Read

variable {Γ : Ctx} {a : Ty}

/-- The command's refusal of a derivation, on data, for a table that has the entry. Compiled. -/
def refusalOf (ns : List Nat) (e : Tm Γ a) (D : Derivation) (b : About) : Option M19Cert.Refusal := (b.check (at_ ns) e D).map .derivation

/-- **It is the command's**, if the data is the request's. -/
theorem refusalOf_eq {tbl : Table libXV.Root} {ns : List Nat} {e : Tm Γ a} {D : Derivation} {b : About} (ht : b.root ∈ tbl.names) : refusalOf ns e D b = refusalAt tbl ns e D b := by
  unfold refusalAt
  rw [ite_eq_left ht]
  rfl

end Theory

/-- A query's body as data, if it is written with constructors once its name is unfolded, as the generators write it. The types are read from the term's type. -/
def bodyOf (body : Expr) : MetaM (Option ((Γ : Cleap.Source.Ctx) × (a : Cleap.Source.Ty) × Cleap.Source.Tm Γ a)) := do
  let .app (.app _ Γ) a ← whnf (← inferType body) | return none
  let (some Γ, some a) := (← read? Cleap.Source.Ctx Γ, ← read? Cleap.Source.Ty a) | return none
  return (M137Cheap.readTm readDepth Γ a (← withTransparency .all (whnf body))).map (⟨Γ, a, ·⟩)

/-- What a derivation is about, as data. -/
def aboutOf (about : Expr) : MetaM (Option M107Read.About) := do
  if about.isConstOf ``M107Read.About.guards then return some .guards
  return (← read? (Option Nat) about.appArg!).map .value

/-- The refusal from data. `none` where something isn't data, where the table lacks the entry, and where nothing is wrong. -/
def quick? (tbl ρ body : Expr) (v? : Option Expr) (w : Expr) : MetaM (Option M19Cert.Refusal) := do
  let some (about, D) ← M107Read.readDerivation v? w | return none
  let some D ← dataOf D | return none
  let some about ← aboutOf about | return none
  let some roots ← NegTableGen.readList NegTableGen.readRoot readDepth (← mkAppM ``NegTable.Table.names #[tbl]) | return none
  unless roots.contains about.root do return none
  let some ns ← M107Read.readNums readDepth ρ | return none
  let some ⟨_, _, e⟩ ← bodyOf body | return none
  return refusalOf ns e D about

end Cleap.Bridge.M224Data
