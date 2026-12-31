import Cleap.Bridge.M167Repair
import Cleap.Bridge.M182Retry

/-!
# Cleap.Bridge.M167Seek: looking for the repair of one chosen input (steps M167, M189A and M199A)

doc/TASK-LEAN-AFTER-1258.md M167; doc/reports/REPORT-M167.md. `seek` asks `#logic_neg_find`'s own searches, with the command's limits (`M182Retry.look`), about rows with one open input. It is a program without effects and is trusted in nothing:
`M167Repair.answer?` checks what it proposes, and `repair` lets the kernel check the statement. `#logic_neg_find` uses `seek` for an input that the user names (step M167A).

1. **Is there any plan in this direction?** If not, the answer is `never`.
2. Otherwise the range from today's number is widened, by 1, 2, 4 and so on, and halved once a plan is known. A plan that is found ends the range earlier.
3. The last range without a result ends right before the nearest plan.
-/

namespace Cleap.Bridge.M167Seek

open Lean Meta
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M148Short (Bound inputs)
open Cleap.Bridge.M167Repair
open Cleap.Bridge.NegShow (Asked Claim)

/-! ## The search -/

/-- The rows of the guards, where the open input is the last of `n` unknowns, and today's number of it. -/
structure Question where
  n : Nat
  rows : List Con
  today : Nat
  side : Side

/-- The number at the distance `d` from today's. -/
def Question.at_ (q : Question) (d : Nat) : Nat := match q.side with
  | .atLeast => q.today + d
  | .atMost => q.today - d

/-- That the open input is at most `d` away. -/
def Question.within (q : Question) (d : Nat) : Bound := match q.side with
  | .atLeast => ⟨0, .atMost, q.today + d⟩
  | .atMost => ⟨0, .atLeast, (q.today : Int) - d⟩

/-- One question: with every number in this range, or with every number in this direction. It is the plain reply's search: each row is divided by its common divisor first (step M199A), and a small second search follows after a missed division (step M189A). -/
def Question.ask (q : Question) (lim : M92Joint.Limits) (range : Option Nat) : NegFind.Found :=
  (M182Retry.look q.n (q.rows ++ (reach q.side q.today :: (range.map q.within).toList).map (Bound.row q.n (q.n - 1))) lim ()).1

/-- A plan: how far away, and the private numbers, the outermost first. -/
structure Plan where
  distance : Nat
  us : List Nat
  deriving Repr

def Question.plan (q : Question) (y : List Nat) : Plan :=
  let m := y.getD (q.n - 1) 0
  ⟨match q.side with | .atLeast => m - q.today | .atMost => q.today - m, (y.take (q.n - 1)).reverse⟩

/-- How the search ends. -/
inductive Outcome where
  | found (f : Found)
  /-- There is a result today. -/
  | today
  /-- A search stopped. What was excluded before, and the nearest plan that was seen, are kept. -/
  | stopped (why : NegFind.End) (excluded : Option Found) (seen : Option Nat)
  deriving Repr

/-- `done` distances are excluded, the last time by `D`. The next range is `width` wider, but it ends halfway to a known plan. The first component counts the searches. -/
def Question.narrow (q : Question) (lim : M92Joint.Limits) : (fuel done width : Nat) → Option Derivation → Option Plan → Nat → Nat × Outcome
  | 0, done, _, D, plan, asked => (asked, .stopped .limit (D.map fun D => .upTo (q.at_ done) D none) (plan.map (q.at_ ·.distance)))
  | fuel + 1, done, width, D, plan, asked =>
    let next := done + width - 1
    let excluded := D.map fun D => Found.upTo (q.at_ done) D none
    let go (d : Nat) := match q.ask lim (some d) with
      | .no D => q.narrow lim fuel (d + 1) (2 * width) (some D) plan (asked + 1)
      | .yes y => q.narrow lim fuel done width D (some (q.plan y)) (asked + 1)
      | .stopped w => (asked + 1, .stopped w excluded (plan.map (q.at_ ·.distance)))
    match plan with
    -- Downwards there is nothing beyond 0, and a range as far as 0 would be the first question again.
    | none => if q.side = .atMost ∧ q.today ≤ done + 1 then (asked, .stopped .limit excluded none) else go (if q.side = .atMost then min next (q.today - 1) else next)
    | some p =>
      if p.distance ≤ done then (asked, match D with
        | none => .today
        | some D => .found (.upTo (q.at_ p.distance) D (some p.us)))
      else go (min next ((done + p.distance - 1) / 2))

/-- **The search for one direction**, and the number of single searches in it. -/
def seek (q : Question) (lim : M92Joint.Limits := NegFind.limits) : Nat × Outcome := match q.ask lim none with
  | .no D => (1, .found (.never D))
  | .yes y => q.narrow lim 200 0 1 none (some (q.plan y)) 1
  | .stopped _ => q.narrow lim 200 0 1 none none 1

/-! ## With the kernel's check -/

deriving instance ToExpr for Side
deriving instance ToExpr for Found
deriving instance ToExpr for Answer

/-- What comes back for a request, one input and one direction. -/
inductive Repair where
  | answer (a : Answer)
  | today
  /-- With a bound, if the kernel accepted one. -/
  | stopped (why : NegFind.End) (least : Option Answer) (seen : Option Nat)
  /-- The kernel or the checker refuses the proposal, which is an error in the search. -/
  | fault (why : String)
  deriving Repr

/-- **The statement that the kernel checks**, with `answer_ok` as its proof. -/
def claim (ρ body : Expr) (i : Nat) (side : Side) (f : Found) (a : Answer) : MetaM Claim := do
  let got ← mkAppM ``answer? #[ρ, body, mkRawNatLit i, toExpr side, toExpr f]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Withheld, none, toExpr a]
  return { statement := ← mkAppM ``Answer.Means #[ρ, body, mkRawNatLit i, toExpr side, toExpr a], proof := ← mkAppM ``answer_ok #[← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- The answer that goes with a proposal. The kernel decides whether it holds. -/
def Answer.of : Found → Answer
  | .never _ => .never
  | .upTo n _ (some _) => .exactly n
  | .upTo n _ none => .atLeast n

/-- **One chosen input, one direction**, for a request for any result. The first component counts the searches. -/
def repair (a : Asked) (i : Nat) (side : Side) (lim : M92Joint.Limits := NegFind.limits) : MetaM (Nat × Repair) := do
  let (ρ, body) := (← a.env, ← a.body)
  let some (n, rows) ← NegFind.read? (Nat × List Con) (← mkAppM ``oneOpen #[ρ, body, mkRawNatLit i]) | throwError "the guards can't be read"
  let some xs ← NegFind.read? (List Nat) (← mkAppM ``inputs #[ρ]) | throwError "the inputs can't be read"
  let (asked, o) := seek ⟨n, rows, xs.getD i 0, side⟩ lim
  let checked (f : Found) : MetaM (Except String Answer) := do
    let a := Answer.of f
    return match ← NegFind.confirms? (← claim ρ body i side f a) with
      | none => .ok a
      | some w => .error w.text
  match o with
  | .today => return (asked, .today)
  | .found f => return (asked, match ← checked f with | .ok a => .answer a | .error w => .fault w)
  | .stopped w none seen => return (asked, .stopped w none seen)
  | .stopped w (some f) seen => return (asked, match ← checked f with | .ok a => .stopped w (some a) seen | .error w => .fault w)

end Cleap.Bridge.M167Seek
