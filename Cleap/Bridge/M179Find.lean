import Cleap.Bridge.M178Find
import Cleap.Bridge.M179Ways

/-!
# Cleap.Bridge.M179Find: how `#logic_neg_find` answers a query with choices where one value is requested (steps M179 and M179A)

doc/reports/REPORT-M179.md, doc/reports/REPORT-M179A.md; doc/trace/M179A.md. The search is `M178Find.search`, as for any result. Here is what differs:

* **The rows** of an alternative are its guards' and the two of the requested value (step M170).
* The first alternative with the value is the reply, and the kernel checks it on the whole query (`M179Ways.shows`).
* **"This value is excluded" is said only with evidence against every alternative** (`M179Ways.excludes`).

The command is in `Cleap.Bridge.NegFind`.
-/

namespace Cleap.Bridge.M179Find

open Lean Meta
open Cleap.Source (Ctx Ty Tm)
open Cleap.Bridge.NegShow (Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.NegFind (Target Known Why Lacking read?)
open Cleap.Bridge.M178Ways (ways count)
open Cleap.Bridge.M178Find (Way Question maxWays names)

/-! ## The request -/

/-- The unknowns of each alternative, with the rows of its guards and of the value. `none` for one that step M170 doesn't read. -/
def rows {Γ : Ctx} {a : Ty} (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) : List (Option (Nat × List Con)) := (ways e).map fun b => M170Value.valueRows ns b m

/-- **The alternatives of a query with choices and the requested number**, or why they aren't searched. -/
def alternatives (k : Known) (body : Expr) (args : Array Expr) : MetaM (Except Why (Nat × List Way)) := do
  let some n ← read? Nat (← mkAppM ``count #[body]) | return .error (.unread "query")
  if n ≤ 1 then return .error (.outside .form)
  if n > maxWays then return .error (.many n)
  let some (some m) ← read? (Option Nat) k.value | return .error (.unread "requested value")
  let some rs ← read? (List (Option (Nat × List Con))) (← mkAppM ``rows #[k.nums, body, k.value]) | return .error (.unread "guards")
  let some rs := rs.mapM id | return .error (.outside .form)
  return .ok (m, (← names (rs.map (·.1)) args).zipWith (fun xs (_, gs) => ⟨xs, gs⟩) rs)

/-! ## What the kernel is asked -/

def claimYes (t : Target) (k : Known) (i : Nat) (us : List Nat) (r : Nat) : MetaM Claim := do
  let args := #[mkRawNatLit i, toExpr us, mkRawNatLit r]
  M178Find.prove k ``M179Ways.shows_sound (← mkAppM ``M179Ways.shows (#[k.nums, t.body, k.value] ++ args)) (← mkAppM ``M179Ways.Shown (#[t.input, t.body, t.ask] ++ args))

/-- About alternative `i` only. -/
def claimPart (t : Target) (k : Known) (r i : Nat) (l : Lacking) : MetaM Claim := do
  let args := #[mkRawNatLit r, mkRawNatLit i, mkRawNatLit l.names.length, toExpr l.rows]
  M178Find.prove k ``M179Ways.lacks_sound (← mkAppM ``M179Ways.lacks (#[k.nums, t.body, k.value] ++ args.push (toExpr l.why))) (← mkAppM ``M179Ways.Without (#[t.input, t.body, t.ask] ++ args))

def claimNo (t : Target) (k : Known) (r : Nat) (ls : List Lacking) : MetaM Claim := do
  let args := #[mkRawNatLit r, toExpr (ls.map fun l => (l.names.length, l.rows))]
  M178Find.prove k ``M179Ways.excludes_sound (← mkAppM ``M179Ways.excludes (#[k.nums, t.body, k.value] ++ args.push (toExpr (ls.map (·.why))))) (← mkAppM ``M179Ways.Excluded (#[t.input, t.body, t.ask] ++ args))

/-- **The value `m`.** An answer of the search has the value's two rows, so its result is `m`. The kernel computes it again. -/
def oneValue (t : Target) (k : Known) (m : Nat) : Question MetaM where
  result _ _ := return some m
  claimYes := claimYes t k
  claimPart := claimPart t k m
  claimNo := claimNo t k m
  no := .excluded m
  lacks := "hasn't this value"
  text := NegFind.Lacking.textFor (some m)

end Cleap.Bridge.M179Find
