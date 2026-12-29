import Cleap.Bridge.M172Fixed

/-!
# Cleap.Bridge.M172Seek: the search for the second change (step M172, an experiment)

doc/TASK-LEAN-AFTER-1314.md M172; doc/reports/REPORT-M172.md. The search is step M167's, on the rows of today's request with the first change made. `M172Fixed.given?` checks what it proposes, and Lean's kernel checks each statement
(`Given.Means`, or `Given.At` where the first change is enough).
-/

namespace Cleap.Bridge.M172Seek

open Lean Meta
open Cleap.Source (Ctx Tm Env)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums numberAt? reads_read)
open Cleap.Bridge.M148Short (Bound)
open Cleap.Bridge.M167Repair (Answer)
open Cleap.Bridge.M167Seek (Question seek)
open Cleap.Bridge.M172Fixed
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegFind.Change
open Cleap.Bridge.NegShow (Asked Claim)

deriving instance ToExpr for Given

/-- Whether the private numbers `us` are a plan with both changes. -/
def shows {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat) (g : Given) (i m : Nat) (us : List Nat) : Bool := (numberAt? us (putN (putN ns g.j g.b) i m) e).isSome

theorem shows_ok {Γ : Ctx} {input : NegTable.Inp Γ} {ns : Nums Γ} {e : Tm Γ .nat} {g : Given} {i m : Nat} {us : List Nat} (h : Reading input (.any : M33First.Ask .nat) ns none)
    (hs : shows ns e g i m us = true) : g.At (NegTable.Inp.env input) e i m :=
  M50Numbers.anyResult (reads_put (reads_put h.inputs g.j g.b) i m) hs

/-- What is known of the second input. -/
inductive Second where
  /-- **The first change is enough**: there is a result with the second input as today. -/
  | enough
  /-- The first change isn't enough, or that is open. How the second has to change is known as far as the two directions say. -/
  | change (c : Changed)

/-- The statement for one direction, with `given_reading` as its proof. The kernel computes the premise. -/
def claim (t : Target) (k : Known) (g : Given) (i : Nat) (side : Side) (f : M167Repair.Found) (a : Answer) : MetaM Claim := do
  let got ← mkAppM ``given? #[k.nums, t.body, toExpr g, mkRawNatLit i, toExpr side, toExpr f]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Withheld, none, toExpr a]
  return { statement := ← mkAppM ``Given.Means #[toExpr g, ← mkAppM ``NegTable.Inp.env #[t.input], t.body, mkRawNatLit i, toExpr side, toExpr a]
           proof := ← mkAppM ``given_reading #[k.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- One direction: what is known, or `none` where there is a result at today's number, which `enough` has to show. -/
def way (t : Target) (k : Known) (g : Given) (i : Nat) (q : Question) (lim : M92Joint.Limits) : MetaM (Option Way) := do
  let accepted (f : M167Repair.Found) (why : Why) : MetaM (Option Way) := do
    let a := M167Seek.Answer.of f
    return some <| match ← confirms? (← claim t k g i q.side f a), a with
      | some w, _ => .undecided w
      | none, .exactly n => .exactly n
      | none, .atLeast n => .atLeast n why
      | none, .never => .never
  match (seek q lim).2 with
  | .today => return none
  | .stopped w none _ => return some (.undecided (.stopped w))
  | .stopped w (some f) _ => accepted f (.stopped w)
  | .found f => accepted f (.stopped .limit)

/-- Whether the first change is enough, with a plan that the kernel checks. -/
def enough (t : Target) (k : Known) (g : Given) (i : Nat) (q : Question) (lim : M92Joint.Limits) : MetaM Bool := do
  let .yes y := q.ask lim (some 0) | return false
  let args := #[toExpr g, mkRawNatLit i, mkRawNatLit q.today]
  let test ← mkAppM ``shows (#[k.nums, t.body] ++ args ++ #[toExpr (q.plan y).us])
  let yes := mkConst ``true
  return (← confirms? { statement := ← mkAppM ``Given.At #[toExpr g, ← mkAppM ``NegTable.Inp.env #[t.input], t.body, mkRawNatLit i, mkRawNatLit q.today]
                        proof := ← mkAppM ``shows_ok #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)] }).isNone

/-- **How input `i` has to change once input `g.j` is `g.b`**, for a request for any result that has none today. -/
def second (a : Asked) (g : Given) (i : Nat) (lim : M92Joint.Limits) : MetaM Second := do
  if i = g.j then throwError "{findCmd}: the second input has to be another one"
  let t ← Target.of a
  let k ← t.known
  let ns ← mkAppM ``putN #[k.nums, mkRawNatLit g.j, mkRawNatLit g.b]
  let some xs ← read? (List Nat) (← mkAppM ``numbers #[ns]) | throwError "{findCmd}: the inputs couldn't be read"
  let some (n, rows) ← read? (Nat × List Con) (← mkAppM ``rowsN #[ns, t.body, mkRawNatLit i, mkApp (mkConst ``List.nil [0]) (mkConst ``Bound)]) | throwError "{findCmd}: the guards couldn't be read"
  let today := xs.getD i 0
  let q (side : Side) : Question := ⟨n, rows, today, side⟩
  let noted ← IO.mkRef false
  let go (side : Side) : MetaM Way := orStopped do
    match ← way t k g i (q side) lim with
    | some w => return w
    | none => noted.set true; return .undecided .refused
  let more ← go .atLeast
  if ← noted.get then
    if ← enough t k g i (q .atLeast) lim then return .enough
  return .change ⟨today, more, ← go .atMost⟩

/-! ## The words -/

/-- **The condition comes first**, so that no number is read without it. Two numbers that are equally far are said to be. -/
def Second.text (first : String) (b : Nat) (name : String) : Second → String
  | .enough => s!"with {first} = {b}: no change of {name} is needed"
  | .change c =>
    let also := match c.more, c.less with
      | .exactly n, .exactly m => if n - c.today = c.today - m then ". Both are equally far" else ""
      | _, _ => ""
    s!"with {first} = {b}: {c.text name}{also}"

/-- The reply with one line for the second input. It is looked for only where the search has shown that today's request for any result has none. -/
def replyText (a : Asked) (first : String × Nat) (b : Nat) (name : String × Nat) (r : NegFind.Reply) (lim : M92Joint.Limits) : MetaM String := do
  match r with
  | .direct (.no _ _ none _) =>
    unless ← isPlain a do return withLine r.text s!"{name.1}: how it has to change isn't read for this query"
    return withLine r.text ((← second a ⟨first.2, b⟩ name.2 lim).text first.1 b name.1)
  | _ => return r.text

end Cleap.Bridge.M172Seek
