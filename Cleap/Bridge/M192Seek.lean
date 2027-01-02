import Cleap.Bridge.M178Ways
import Cleap.Bridge.M183Seek
import Cleap.Bridge.M192First

/-!
# Cleap.Bridge.M192Seek: the second change, by the quick reader where it can read the query (step M192, an experiment)

doc/TASK-LEAN-AFTER-1440.md M192; doc/reports/REPORT-M192.md. `isPlain` says whether step M172's reader takes the query, before anything is searched. If not, step M183's is asked. Each reader's search, check and statement stay as they are.

**A query that isn't read and a search that stops are two things** (`Outcome`). For the first nothing was searched, and other limits wouldn't help. For the second there may be a bound, and more time may give an answer. A stopped search isn't tried again with the other reader: both search the same rows.
-/

namespace Cleap.Bridge.M192Seek

open Lean Meta
open Cleap.Bridge.M172Fixed (Given)
open Cleap.Bridge.M172Seek (Second)
open Cleap.Bridge.M192First
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegFind.Change
open Cleap.Bridge.NegShow (Asked)

/-- What neither reader takes. -/
inductive Unsupported where
  /-- A choice between alternatives. -/
  | choice
  /-- Neither guards nor named sums, such as a case on an unknown. -/
  | form
  deriving DecidableEq, Repr

/-- **What came out**: which reader it was and what it found, or that the query isn't read. A search that stops is in `Second`, as an open direction or a bound. -/
inductive Outcome where
  | read (r : Reader) (s : Second)
  | unsupported (u : Unsupported)

/-- **How input `i` has to change once input `g.j` is `g.b`**, for a request for any result that has none today. -/
def second (a : Asked) (g : Given) (i : Nat) (lim : M92Joint.Limits) : MetaM Outcome := do
  if ← isPlain a then return .read .plain (← M172Seek.second a g i lim)
  if (← read? Nat (← mkAppM ``M178Ways.count #[(← Target.of a).body])).any (1 < ·) then return .unsupported .choice
  match ← M183Seek.second a g i lim with
  | some s => return .read .named s
  | none => return .unsupported .form

/-! ## The words -/

def Unsupported.text (name : String) : Unsupported → String
  | .choice => s!"{name}: how it has to change isn't read for a query with a choice. Nothing was searched"
  | .form => s!"{name}: how it has to change isn't read for this query, which isn't only guards and sums. Nothing was searched"

/-- The first new value comes before every number, as in step M172. The reader isn't named: the answer is the same. -/
def Outcome.text (first : String) (b : Nat) (name : String) : Outcome → String
  | .read _ s => s.text first b name
  | .unsupported u => u.text name

/-- The reply with one line for the second input. It is looked for only where the search has shown that today's request for any result has none. -/
def replyText (a : Asked) (first : String × Nat) (b : Nat) (name : String × Nat) (r : NegFind.Reply) (lim : M92Joint.Limits) : MetaM String := do
  let line : MetaM String := match r with
    | .direct (.no _ _ none _) | .choice (.no _) | .cases _ (.no _) => return (← second a ⟨first.2, b⟩ name.2 lim).text first.1 b name.1
    | .direct (.yes ..) | .choice (.yes ..) | .cases _ (.yes ..) => return s!"{name.1}: no change is needed"
    | .direct (.no _ _ (some _) _) | .choice (.excluded ..) | .cases _ (.excluded ..) => return s!"{name.1}: how it has to change is only said for a request for any result (`Request.any`)"
    | .table .. => return s!"{name.1}: how it has to change is only said where the fast search answers"
  return withLine r.text (← line)

end Cleap.Bridge.M192Seek
