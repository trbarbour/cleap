import Cleap
import Cleap.Std.Bool
import Cleap.Std.Peano

/-!
# Cleap.Tests.REP178Queries: matches that the generator joins, and their callers (step REP178)

doc/TASK-LEAN-AFTER-1440.md, "REP178". Only queries. `Cleap/Tests/REP178Client.lean` imports them and reads them.
-/

namespace Cleap.Tests.REP178Queries

open Cleap.Std (N)

/-- **The smallest joined match**: on a parameter, and right below it on its first component. -/
@[logic] def joined (p : Bool × Bool) : Bool := match p with | (c, d) => (match c with | true => d | false => false)
/-- The same match behind a `let`. -/
@[logic] def lead (p : Bool × Bool) : Bool := let q := p; match q with | (c, d) => (match c with | true => d | false => false)
/-- The same with a `let` between the two levels. -/
@[logic] def between (p : Bool × Bool) : Bool :=
  match p with | (c, d) => (let e := c; match e with | true => d | false => false)
/-- **Both `let`s.** Now nothing joins, and each match has all the fuel. -/
@[logic] def apart (p : Bool × Bool) : Bool :=
  let q := p; match q with | (c, d) => (let e := c; match e with | true => d | false => false)
/-- The other component. -/
@[logic] def second (p : Bool × Bool) : Bool := match p with | (c, d) => (match d with | true => c | false => false)
/-- **One more level** of nesting. -/
@[logic] def threefold (p : (Bool × Bool) × Bool) : Bool :=
  match p with | (q, d) => (match q with | (a, b) => (match a with | true => d | false => b))

/-- **A match in a branch** of a joined one. It doesn't join, since what it reads doesn't come from the match right above. -/
@[logic] def branch (p : Bool × Bool) : Bool :=
  match p with | (c, d) => (match c with | true => (match d with | true => true | false => false) | false => false)
/-- The same behind a `let`. -/
@[logic] def leadBranch (p : Bool × Bool) : Bool :=
  let q := p
  match q with | (c, d) => (match c with | true => (match d with | true => true | false => false) | false => false)

/-- The same with a `let` in front of the inner match too. -/
@[logic] def twiceLet (p : Bool × Bool) : Bool :=
  let q := p
  match q with
  | (c, d) => (match c with | true => (let e := d; match e with | true => true | false => false) | false => false)

/-- A match on a parameter, with another match in a branch. -/
@[logic] def deep (a b : Bool) : Bool := match a with | true => (match b with | true => true | false => false) | false => false

/-! ### Callers -/

@[logic] def anyJoined : Bool := let p : Bool × Bool := free; joined p
@[logic] def anyLead : Bool := let p : Bool × Bool := free; lead p
/-- A recursive caller. The definition that it calls has a match in a branch. -/
@[logic] def callingDeep (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; (x &> deep b (callingDeep k b))

/-! ### Outside the fragment -/

/-- A called definition in a branch. -/
@[logic] def other (p : Bool × Bool) : Bool := match p with | (c, d) => (match c with | true => deep d c | false => d)
/-- A match on a name that is known. -/
@[logic] def again (a : Bool) : Bool := match a with | true => (match a with | true => true | false => false) | false => false
/-- A number. -/
@[logic] def number (n : N) : Bool := match n with | .zero => true | .succ _ => false

end Cleap.Tests.REP178Queries
