import Cleap.Bridge.M135Miss

/-!
# Cleap.Bridge.M194Words: what the message of `#logic_neg_find` says of a search without an answer (steps M194 and M194A)

doc/reports/REPORT-M194.md, doc/reports/REPORT-M194A.md; doc/trace/M194.md, doc/trace/M194A.md. The command may search twice (step M182A), and the two searches have different limits. So its message names both, with the limits that each one reached and their values.

* `End`: how a search ended. `Ended`: the same with its limits and all that was in the way.
* `Stops`: **both searches, where neither has an answer.** The second one stopped too, or it wasn't made, and then the reason is there. `Cleap.Bridge.M194Stops` makes such a value, and it is a reason of `NegFind.Why`.
* `Stops.text`: a pure function. `mem_reached`: each kind of limit that was reached is named once, and no other.
-/

namespace Cleap.Bridge.NegFind

/-- How a search ended without an answer. None of these says anything about the query. -/
inductive End where
  /-- Nothing new followed. -/
  | closed
  /-- A limit was reached: rounds, steps, divisors, facts, or the size of a number. -/
  | limit
  /-- The search refused what it had put together itself. -/
  | fault
  deriving DecidableEq, Repr

end Cleap.Bridge.NegFind

namespace Cleap.Bridge.M194Words

open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M135Miss (Barrier)
open Cleap.Bridge.NegFind (End)

/-! ## Two searches without an answer -/

deriving instance DecidableEq for M51Retire.Limits, M63Joined.Limits, M92Joint.Limits

/-- How one search ended without an answer. -/
structure Ended where
  /-- The limits that it had. -/
  limits : Limits
  why : End
  barriers : List Barrier
  deriving DecidableEq

/-- Why there was no second search. -/
inductive WhyNot where
  /-- The first one used up its steps. -/
  | steps
  /-- The first one met a table with too long numbers. -/
  | table
  /-- The first one left no division out, and a second search is only for those. -/
  | complete
  deriving DecidableEq, Repr

inductive Second where
  | stopped (e : Ended)
  | skipped (w : WhyNot)
  deriving DecidableEq

/-- **Both searches, where neither has an answer.** -/
structure Stops where
  first : Ended
  second : Second
  deriving DecidableEq

/-! ## The words -/

/-- How long the number is that a table was stopped at. -/
def bits? : M92Joint.Halt → Option Nat
  | .start b | .objective b | .step (.long b) => some b
  | .step .zero => none

/-- **The kinds of limits, in the order in which they are named.** -/
inductive Kind where
  | steps | divisions | facts | lines | rounds | table | sum | final | replay | error
  deriving DecidableEq, Repr

def kinds : List Kind := [.steps, .divisions, .facts, .lines, .rounds, .table, .sum, .final, .replay, .error]

/-- Divisions are left out only where no more facts fit, so what was reached then is the limit for facts. -/
def kind : Barrier → Kind
  | .divisor ⟨.exhausted, _⟩ => .divisions
  | .divisor ⟨.skipped, _⟩ | .facts => .facts
  | .rounds => .rounds
  | .steps => .steps
  | .archive => .lines
  | .table _ => .table
  | .sum _ => .sum
  | .final _ => .final
  | .replay _ => .replay
  | .error _ => .error

/-- How long a number would have been. -/
def need? : Barrier → Option Nat
  | .table h => bits? h
  | .sum w => some w.bits
  | .final b | .replay b => some b
  | _ => none

/-- **A limit with its value**, and the most that was needed, if that is known. A search has two halves, and a number can be too long in each. -/
def Kind.text (lim : Limits) (need : Option Nat) : Kind → String
  | .steps => s!"{lim.pivots} steps"
  | .divisions => s!"{lim.divisors} divisions"
  | .facts => s!"{lim.facts} facts"
  | .lines => s!"{lim.archive} derived lines"
  | .rounds => s!"{lim.rounds} rounds"
  | .table => s!"numbers of {lim.caps.table} bits in a table{more}"
  | .sum => s!"sums of {lim.caps.rounds} bits{more}"
  | .final => s!"a last sum of {lim.caps.final} bits{more}"
  | .replay => s!"sums of {lim.caps.rounds} bits in its own check{more}"
  | .error => "a derivation that it refused itself"
where more := (need.map fun b => s!", where about {b} were needed").getD ""

/-- Each kind that was reached, once. -/
def reached (bs : List Barrier) : List Kind := kinds.filter fun k => bs.any fun b => kind b == k

theorem mem_reached {bs : List Barrier} {k : Kind} : k ∈ reached bs ↔ ∃ b ∈ bs, kind b = k := by
  unfold reached
  rw [List.mem_filter, List.any_eq_true]
  constructor
  · rintro ⟨_, b, hb, h⟩
    exact ⟨b, hb, eq_of_beq h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨by cases k <;> decide, b, hb, h ▸ beq_self_eq_true _⟩

def limitsText (lim : Limits) (bs : List Barrier) : String :=
  "; ".intercalate ((reached bs).map fun k => k.text lim ((bs.filter (kind · == k)).filterMap need?).max?)

/-- What one search says of itself, after its name. -/
def Ended.text (e : Ended) : String := match e.why, e.barriers with
  | .fault, _ => "put together something that it refuses itself, which is an error in the search"
  | _, [] => "found nothing more to try"
  | _, bs => s!"reached its limits ({limitsText e.limits bs})"

def WhyNot.text : WhyNot → String
  | .steps => "no second search is made after the limit for steps"
  | .table => "no second search is made after the limit for the numbers in a table"
  | .complete => "there was no second search, since no division was left out"

/-- **After "since".** -/
def Stops.text (s : Stops) : String := match s.second with
  | .stopped e => s!"the first search {s.first.text}, and the second one {e.text}"
  | .skipped w => s!"the first search {s.first.text}, and {w.text}"

instance : Repr Stops := ⟨fun s _ => s.text⟩

end Cleap.Bridge.M194Words
