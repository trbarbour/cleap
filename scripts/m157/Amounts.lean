import Cleap.Bridge.M157Reached
import Cleap.Bridge.NegFind

/-!
# What the search's own derivations say about amounts (step M157; PROTOCOL.md)

`m157_ask KEY e` prints one JSON line for the request `e`. The derivation isn't changed between the search and `M157Reached.amount?`.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.M148Short Cleap.Bridge.M157Reached
open Cleap.Bridge.NegShow (FromExpr from? fieldsOf Claim)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Source (Side)

namespace M157

/-- 1,024 bits for every sum. -/
def equal : M92Joint.Limits := { limits with caps := { table := 1024, rounds := 1024, final := 1024 } }

deriving instance ToExpr for Side
deriving instance ToExpr for Bound
deriving instance ToExpr for Shortfall
deriving instance ToExpr for Amount

instance : FromExpr Side := ⟨fun _ e => [(``Side.atLeast, Side.atLeast), (``Side.atMost, .atMost)].lookup (e.constName?.getD .anonymous)⟩
instance : FromExpr Bound := ⟨fun k e => do
  let fs ← fieldsOf e ``Bound.mk 0 3
  return ⟨← from? k fs[0]!, ← from? k fs[1]!, ← from? k fs[2]!⟩⟩
instance : FromExpr Shortfall := ⟨fun k e => do
  let fs ← fieldsOf e ``Shortfall.mk 0 2
  return ⟨← from? k fs[0]!, ← from? k fs[1]!⟩⟩

/-- How an input ends. -/
structure Ending where
  input : Nat
  /-- `exactly`, `short`, `open`, `never`, or the reason for no amount. -/
  how : String
  atLeast : Bool := true
  number : Int := 0
  amount : Nat := 0
  /-- The inputs that are assumed to be no better. -/
  assumed : List Nat := []
  deriving ToJson

structure Reply where
  /-- `no`, `yes`, or why the search has no answer. -/
  said : String
  value : Bool
  inputs : Nat := 0
  derivation : String := ""
  /-- Whether a line is a division. -/
  divides : Bool := false
  /-- The inequality about all inputs, the last input first, or the reason for none. -/
  weighted : String := ""
  endings : List Ending := []
  ms : Nat := 0
  deriving ToJson

def srcText : M23Round.Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown i => s!"x{i}"

/-- The whole derivation: `2 l0 + 1 r0 : [0] 1` for a sum and what it says, `r1 / 5 : [1] -3` for a division, and the last line. -/
def text (D : Derivation) : String :=
  let line (l : M23Round.Line) : String :=
    let how := match l.how with
      | .sum ps => " + ".intercalate (ps.map fun (p : Int × M23Round.Src) => s!"{p.1} {srcText p.2}")
      | .div d s => s!"{srcText s} / {d}"
    s!"{how} : {l.says.1} {l.says.2}"
  "; ".intercalate (D.lines.map line ++ [srcText D.last])

/-- A closed term on one line, without the names of its modules. -/
def shown (e : Expr) : MetaM String := do
  let text := (← ppExpr (← withTransparency .all (NegShow.normal NegTableGen.readDepth e))).pretty (width := 100000)
  return ["Cleap.Bridge.M148Short.", "Cleap.Bridge.M23Round.", "Except.error ", "Withheld.", "Int.ofNat "].foldl (fun t x => t.replace x "") text

/-- What the search says at the bound: a plan with the outermost unknown first, or whether there is none. -/
def atBound (ρ body s : Expr) : MetaM (Option (List Nat) × String) := do
  let nums ← mkAppM ``M50Numbers.read #[← mkAppM ``target #[ρ, s]]
  let some (n, gs) ← read? (Nat × List LeastPoint.Con) (← mkAppM ``rows #[nums, body, ← mkAppOptM ``Option.none #[mkConst ``Nat]]) | throwError "the guards at the bound"
  match search n gs equal with
  | .yes y => return (some y.reverse, "exactly")
  | .no _ => return (none, "short")
  | .stopped _ => return (none, "open")

/-- The statement about one input, with `amount_ok` as its proof. -/
def claim (ρ body : Expr) (i : Nat) (D : Expr) (us : Option (List Nat)) (a : Amount) : MetaM Claim := do
  let got ← mkAppM ``amount? #[ρ, body, mkRawNatLit i, D, toExpr us]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Withheld, none, toExpr a]
  return { statement := ← mkAppM ``Amount.Means #[ρ, body, toExpr a], proof := ← mkAppM ``amount_ok #[← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

def ending (ρ body D : Expr) (i : Nat) : MetaM Ending := do
  let got ← mkAppM ``explain? #[ρ, body, mkRawNatLit i, D]
  let some found ← read? (Option (List Bound × Shortfall)) (← mkAppM ``Except.toOption #[got]) | throwError "input {i} can't be read"
  let some (as, s) := found | return { input := i, how := (← shown got) }
  let (us, how) ← if Bound.empty s.bound then pure (none, "never") else atBound ρ body (toExpr s)
  let a : Amount := if Bound.empty s.bound then .never as s.bound else if us.isSome then .exactly s else .atLeast as s
  let how := match ← confirms? (← claim ρ body i D us a) with
    | none => how
    | some w => s!"fault: {w.text}"
  return { input := i, how, atLeast := s.bound.side == .atLeast, number := s.bound.number, amount := s.amount, assumed := as.map (·.input) }

def reply (a : NegShow.Asked) : MetaM Reply := do
  let value := a.isValue
  match ← limited (direct a equal) with
  | .error w => return { said := w.text, value }
  | .ok (.yes ..) => return { said := "yes", value }
  | .ok (.no _ _ _ D) =>
    let base : Reply := { said := "no", value, derivation := text D, divides := D.lines.any (·.how matches .div ..) }
    if value then return base
    let t0 ← IO.monoMsNow
    let (ρ, body, D) := (← a.env, ← a.body, toExpr D)
    let some n ← read? Nat (← mkAppM ``List.length #[← mkAppM ``inputs #[ρ]]) | throwError "the number of inputs"
    let row ← mkAppM ``weighted? #[ρ, body, D]
    let some row? ← read? (Option (List Int × Int)) (← mkAppM ``Except.toOption #[row]) | throwError "the inequality"
    let weighted ← match row? with
      | some (cs, k) => pure s!"{cs} {k}"
      | none => shown row
    let endings ← (List.range n).mapM (ending ρ body D)
    return { base with inputs := n, weighted, endings, ms := (← IO.monoMsNow) - t0 }

end M157

/-- One line for the request, or for the error that it stops with. -/
elab "m157_ask " key:str e:term : command =>
  withScope (fun s => { s with opts := maxHeartbeats.set (NegShow.options s.opts) 0 }) do
    let before := (← get).messages
    let line ← try
        let r ← liftTermElabM do M157.reply (← NegShow.ask e findCmd)
        pure (toJson r)
      catch err => pure (Json.mkObj [("said", s!"error: {← err.toMessageData.toString}")])
    modify fun s => { s with messages := before }
    IO.println s!"M157\t{(Json.mkObj [("key", key.getString), ("reply", line)]).compress}"
