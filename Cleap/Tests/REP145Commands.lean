import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.G12Claims
import Cleap.Bridge.Printer
import Cleap.Meta.PairEnvEmit
import Cleap.Std.Add

/-!
# Cleap.Tests.REP145Commands: the commands that ask the reader, on a match inside another match (step REP145)

Since `source%` reads a definition without its annotations, every command that asks it meets nested matches. Here they get
`nestedN`, and `letN`, the same query with a name for the inner match, which they could always read.

1. A query on numbers gets everything from its reading to `correct`, and its graph with both directions.
2. A command refuses a nested query for the reason that it gives for the named one.
-/

namespace Cleap.Tests.REP145Commands

open Lean Elab Command
open Cleap.Std (N)

/-- A match on a match, with an unknown number. -/
@[logic] def nestedN : N :=
  let n : N := free
  match (match n with | .zero => N.succ .zero | .succ m => m) with
  | .zero => n
  | .succ k => k

/-- The same query with a name for the inner match. -/
@[logic] def letN : N :=
  let n : N := free
  let d := match n with | .zero => N.succ .zero | .succ m => m
  match d with
  | .zero => n
  | .succ k => k

/-- A match on a match, with a result that `#logic_pairing` doesn't take. -/
@[logic] def nestedB : Bool :=
  let x : Bool := free
  match (match x with | true => false | false => true) with
  | true => x
  | false => false

/-- The same with a name. -/
@[logic] def letB : Bool :=
  let x : Bool := free
  let d := match x with | true => false | false => true
  match d with
  | true => x
  | false => false

/-- A pair with a nested match in its first field. -/
@[logic] def nestedP : N × N :=
  let n : N := free
  (match (match n with | .zero => N.succ .zero | .succ m => m) with | .zero => n | .succ k => k, n)

/-- The same with a name. -/
@[logic] def letP : N × N :=
  let n : N := free
  let d := match n with | .zero => N.succ .zero | .succ m => m
  (match d with | .zero => n | .succ k => k, n)

/-! ## A query on numbers -/

/--
info: nestedN := let n := free; match match n with | 0 => 1 | n_1 + 1 => n_1 with | 0 => n | n_1 + 1 => n_1
-/
#guard_msgs in
#logic_print nestedN

#guard_msgs (drop info) in #logic_pairing nestedN
#guard_msgs (drop info) in #logic_derive_claims nestedN
#guard_msgs (drop info) in #logic_graph nestedN
#guard_msgs (drop info) in #logic_graph_sound nestedN
#guard_msgs (drop info) in #logic_graph_covers nestedN

/-- **The search is correct for what the reader says.** -/
example : Cleap.Bridge.Correct nestedN.ctx Cleap.Bridge.defaultSchedule (source% nestedN) Cleap.Bridge.scalarView nestedN.L :=
  nestedN.correct

/-- info: 'Cleap.Tests.REP145Commands.nestedN.correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nestedN.correct

/-! ## Refusals -/

/-- What a command says of `a` and of `b`, the names of the queries and their programs aside. Both must be refused. -/
def sameRefusal (command : Ident → CommandElabM (TSyntax `command)) (a b : Ident) : CommandElabM Unit := do
  let words (q : Ident) : CommandElabM String := do
    let saved ← get
    let outcome ← try
        elabCommand (← command q)
        let said := (← get).messages.toList.drop saved.messages.toList.length
        let errors ← (said.filter (·.severity == .error)).mapM (·.data.toString)
        pure (if errors.isEmpty then none else some ("\n".intercalate errors))
      catch e => pure (some (← e.toMessageData.toString))
    set saved
    let some m := outcome | throwError "`{q}` isn't refused"
    return m.replace q.getId.toString "QUERY"
  let (x, y) := (← words a, ← words b)
  unless x == y do throwError "different refusals:\n{x}\n{y}"
  logInfo x

/--
info: #logic_pairing: the query's result is not a number (its source term has type
  Source.Tm [] Source.Ty.bit
): a Boolean result or a pair is outside V4's fragment
-/
#guard_msgs in
run_cmd sameRefusal (fun q => `(#logic_pairing $q)) (mkIdent `nestedB) (mkIdent `letB)
/--
info: #logic_pairing: the query's result is not a number (its source term has type
  Source.Tm [] Source.Ty.bit
): a Boolean result or a pair is outside V4's fragment
-/
#guard_msgs in
run_cmd sameRefusal (fun q => `(#logic_graph $q)) (mkIdent `nestedB) (mkIdent `letB)
/--
info: #logic_pair_source: a pair with a recursive field: field [1] changes with fuel (fuel 0 and fuel 1 differ)
-/
#guard_msgs in
run_cmd sameRefusal (fun q => `(#logic_pair_source $q)) (mkIdent `nestedP) (mkIdent `letP)

end Cleap.Tests.REP145Commands
