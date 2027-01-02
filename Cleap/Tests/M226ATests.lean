import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M226ATests: `#logic_neg_find` on queries that match on a number (step M226A)

doc/reports/REPORT-M226A.md. Only public commands are used here: the graph is that of `#logic_graph`, whose body is the query as it was written. Step M226's own tests have the cases in the graph.
-/

open Cleap.Std
open Cleap.Source (Ctx Ty Tm Var)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M226Number (Step cases inputs most name)
open Cleap.Bridge.M226Cases (Move Steps steps survey proof? quoteCtx quoteTm same_changed same_steps)

namespace Cleap.Tests.M226ATests

/-! ## The games evening

Two teams play, or three teams with one referee. The second way is a `match`, and the page scripts/lu13/NEAREST.md asks about it. -/

@[logic] def games : N :=
  let seats : N := free
  let team : N := free
  atom!(1 ≤ team) &> atom!(team ≤ seats) &>
    (add team team <|>
      (match add team (add team team) with | .zero => .zero | .succ rest => rest))
#guard_msgs (drop info) in #logic_graph games public seats
#guard_msgs (drop info) in #logic_neg_table games rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runG : RunReport games.ctx games.L := ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 2: team ≤ 4
  the requested value: 14 ≤ 2·team
alternative 2 of 3, since these can't hold together:
  guard 1: 1 ≤ team
  guard 3: 3·team ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 2: team ≤ 4
  guard 3: unknown 2 + 1 ≤ 3·team
  the requested value: 14 ≤ unknown 2
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 3: alternative 1 of the query's 2
  alternative 2 of 3: alternative 2 of the query's 2, number 1 is 0
  alternative 3 of 3: alternative 2 of the query's 2, number 1 is a successor
seats, for the result 14: exactly 1 more is enough (5), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := seats) games.reply (Request.value (games.input 4) (.ofNat 14)) runG

/-! The number that is recommended, and one below the nearest for 16. -/
/--
info: has a result: 14, by alternative 3 of 3, with team = 5 and unknown 2 = 14
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 3: alternative 1 of the query's 2
  alternative 2 of 3: alternative 2 of the query's 2, number 1 is 0
  alternative 3 of 3: alternative 2 of the query's 2, number 1 is a successor
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find games.reply (Request.value (games.input 5) (.ofNat 14)) runG
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 2: team ≤ 7
  the requested value: 16 ≤ 2·team
alternative 2 of 3, since these can't hold together:
  guard 1: 1 ≤ team
  guard 3: 3·team ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 3: 3·team ≤ unknown 2 + 1
  guard 3: unknown 2 + 1 ≤ 3·team
  the requested value: unknown 2 ≤ 16
  the requested value: 16 ≤ unknown 2
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 3: alternative 1 of the query's 2
  alternative 2 of 3: alternative 2 of the query's 2, number 1 is 0
  alternative 3 of 3: alternative 2 of the query's 2, number 1 is a successor
seats, for the result 16: exactly 1 more is enough (8), by alternative 1 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := seats) games.reply (Request.value (games.input 7) (.ofNat 16)) runG

/-! **A result that the first reading finds is said in its words.** No case is made then. -/
/--
info: has a result: 16, by alternative 1 of 2, with team = 8
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find games.reply (Request.value (games.input 8) (.ofNat 16)) runG

/-! ## One alternative stays unread

The second way is a recursion, which no reader reads. The first is searched with its cases. A result by one of them is enough, and "no result" isn't said. -/

/-- The number before `b`, or `a` for 0. -/
@[logic] def under (a : N) : N → N
  | .zero => a
  | .succ w => let _before : N := under a w; w

@[logic] def partly : N :=
  let limit : N := free
  let n : N := free
  atom!(n ≤ limit) &> ((match n with | .zero => .succ (.succ .zero) | .succ p => p) <|> under limit n)
#guard_msgs (drop info) in #logic_graph partly public limit
#guard_msgs (drop info) in #logic_neg_table partly rules [guardAtom, letFree, guardsClash, alternatives]
def runP : RunReport partly.ctx partly.L := ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 3, by alternative 2 of 3, with n = 4 and unknown 2 = 3
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 3: alternative 1 of the query's 2, number 1 is 0
  alternative 2 of 3: alternative 1 of the query's 2, number 1 is a successor
  alternative 3 of 3: alternative 2 of the query's 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find partly.reply (Request.value (partly.input 5) (.ofNat 3)) runP
/--
info: undecided by the fast search:
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 3: alternative 1 of the query's 2, number 1 is 0
  alternative 2 of 3: alternative 1 of the query's 2, number 1 is a successor
  alternative 3 of 3: alternative 2 of the query's 2
alternative 1 of 3 hasn't this value, since these can't hold together (checked by the kernel):
  the requested value: 7 ≤ 2
alternative 2 of 3 hasn't this value, since these can't hold together (checked by the kernel):
  guard 1: unknown 2 + 1 ≤ n
  guard 2: n ≤ 2
  the requested value: 7 ≤ unknown 2
alternative 3 of 3 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
limit, for the result 7: the fast search hasn't decided about 2 itself; 6 more is enough (8), by alternative 2 of 3; whether a smaller change is enough is undecided, since alternative 3 of 3 is open from 3 up to 7 (it isn't a plain list of guards with a sum as its result); whether less helps is undecided, since alternative 3 of 3 is open from 1 down to 0 (it isn't a plain list of guards with a sum as its result)
-/
#guard_msgs in
#logic_neg_find (changing := limit) partly.reply (Request.value (partly.input 2) (.ofNat 7)) runP

/-! ## Names

The unknowns keep the names of the definition, and two with one name are told apart. A predecessor has none, and neither has the unknown `k` of a branch. -/

@[logic] def named : N :=
  let limit : N := free
  let n : N := free
  let y : N := (let n : N := free; atom!(n + 1 ≤ limit) &> n)
  atom!(n + 2 ≤ limit) &> add y (match n with | .zero => .zero | .succ p => let k : N := free; atom!(k ≤ p) &> k)
#guard_msgs (drop info) in #logic_graph named public limit
#guard_msgs (drop info) in #logic_neg_table named rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: n#2 ≤ 4
  the requested value: 7 ≤ n#2
alternative 2 of 2, since these can't hold together:
  guard 1: unknown 2 + 1 ≤ n
  guard 2: n#2 ≤ 4
  guard 3: n ≤ 3
  guard 4: unknown 4 ≤ unknown 2
  the requested value: 7 ≤ n#2 + unknown 4
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 2: number 1 is 0
  alternative 2 of 2: number 1 is a successor
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find named.reply (Request.value (named.input 5) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩

/-! ## A name that one alternative needs

`half` stands before the choice, and only the second way reads it. So its `match` has cases there and none in the first way. -/

@[logic] def halved : N :=
  let limit : N := free
  let n : N := free
  atom!(n ≤ limit) &>
    (let half : N := (match add n n with | .zero => .succ .zero | .succ p => atom!(p + 2 ≤ limit) &> p)
     n <|> add half half)
#guard_msgs (drop info) in #logic_graph halved public limit
#guard_msgs (drop info) in #logic_neg_table halved rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: n ≤ 5
  the requested value: 10 ≤ n
alternative 2 of 3, since these can't hold together:
  the requested value: 10 ≤ 2
alternative 3 of 3, since these can't hold together:
  guard 3: unknown 2 ≤ 3
  the requested value: 10 ≤ 2·unknown 2
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 3: alternative 1 of the query's 2
  alternative 2 of 3: alternative 2 of the query's 2, number 1 is 0
  alternative 3 of 3: alternative 2 of the query's 2, number 1 is a successor
limit, for the result 10: exactly 2 more is enough (7), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := limit) halved.reply (Request.value (halved.input 5) (.ofNat 10)) ⟨0, defaultSchedule, 2⟩

/-! ## More cases than are searched

Four numbers would give sixteen. The query is left as it was. -/

@[logic] def many : N :=
  let limit : N := free
  let a : N := free
  let b : N := free
  let c : N := free
  let d : N := free
  atom!(a ≤ limit) &> add (match a with | .zero => .zero | .succ p => p)
    (add (match b with | .zero => .zero | .succ p => p) (add (match c with | .zero => .zero | .succ p => p) (match d with | .zero => .zero | .succ p => p)))
#guard_msgs (drop info) in #logic_graph many public limit
#guard_msgs (drop info) in #logic_neg_table many rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find many.reply (Request.value (many.input 3) (.ofNat 4)) ⟨0, defaultSchedule, 2⟩

/-! ## The cases are those of step M226, and the marks change none

The command works the cases out with `steps`, which stops early. `M226Number.cases` is what `#m226_graph` writes them with. The names come from a copy of the query with marks. -/

def paths {Γ : Ctx} {a : Ty} (e : Tm Γ a) : List (List Step) := (cases (inputs Γ) most [] (name e)).map (·.1)
def same {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Bool := (steps e).map (·.2.map (·.1)) == some (paths e) && (survey e).2.map (·.1) == paths e

example : same games.body ∧ same partly.body ∧ same named.body ∧ same halved.body := by decide +kernel

/-- `team` stands in every case, and the predecessor in the last one. -/
example : survey games.body = (1, [([.way 0 2], [1]), ([.way 1 2, .zero], [1]), ([.way 1 2, .succ], [1, 0])]) := by decide +kernel

example : (steps many.body).isNone := by decide +kernel

/-! ## The kernel refuses a wrong step

The steps come from compiled code, and the kernel checks each. Here the first number's two cases change places. -/

/-- The steps with the first number's cases in the wrong order, if `wrong`. -/
def moves {Γ : Ctx} {a : Ty} (wrong : Bool) (e : Tm Γ a) : List (Move Γ a) :=
  match (((steps e).map (·.1)).getD [] : List (Move Γ a)), wrong with
  | .front c :: .ways ws :: .split z s :: ms, true => .front c :: .ways ws :: .split s z :: ms
  | ms, _ => ms

open Lean Meta in
/-- Whether the kernel accepts the steps of the query `q`. -/
def accepted (q : Name) (wrong : Bool) : MetaM Bool := withTransparency .all do
  let body ← NegShow.normal 1000 (mkConst (q ++ `body))
  let some e := M137Cheap.readTm 1000 [.nat] .nat body | throwError "not read"
  let some (h, _) := proof? (mkApp (mkConst ``inputs) (quoteCtx [.nat])) (moves wrong e) [quoteTm (name e)] | throwError "no proof"
  return (← NegFind.confirms? { statement := ← inferType h, proof := h }).isNone

/-- info: [true, false] -/
#guard_msgs in
run_meta do Lean.logInfo (repr (← [false, true].mapM (accepted (`Cleap.Tests.M226ATests.named))))

/-! ## What the kernel is told beside a reply: the cases have the query's results at every number of seats -/

example (seats m : Nat) (b c : Tm _ _) (cs : List (Tm _ _)) (hb : name games.body = b) (h : Steps (inputs _) [b] (c :: cs)) :
    M202Front.Same (M157Reached.put (Inp.env (games.input seats)) 0 m) games.body (M211Each.gather c cs) :=
  same_changed (.cons (.number seats) .nil) rfl (same_steps hb h) 0 m

/-- info: 'Cleap.Bridge.M226Cases.same_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_steps
/-- info: 'Cleap.Bridge.M226Cases.same_changed' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_changed
/-- info: 'Cleap.Bridge.M226Cases.same_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms M226Cases.same_cases

end Cleap.Tests.M226ATests
