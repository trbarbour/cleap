import Cleap.Bridge.M121Client
import Cleap.Bridge.M121Long
import Cleap.Bridge.M13Client
import Cleap.Bridge.M166Guards
import Cleap.Bridge.M98Client

/-!
# Cleap.Tests.M166Tests: rows made from the guards without their zeros, against `system`'s rows and the command's former check (step M166)

doc/TASK-LEAN-AFTER-1258.md M166; doc/reports/REPORT-M166.md. `gather_eq`, `thinRows_eq` and `checkGuardRows_eq` prove for every guard, body and piece of evidence what is shown here for some. `#logic_neg_confirm` has this check since step M166A, and `#m159_before` has the one from before. In the words of this step "today" is the time before. Everything runs under Lean's usual limits unless an option says otherwise. Lines and positions are counted from 0.
-/

open Cleap.Source (Val)
open Cleap.Std (N)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation Line)
open Cleap.Bridge.M121Client Cleap.Bridge.M13Client Cleap.Bridge.M98Client
open Cleap.Bridge.M121Long (baked)
open Cleap.Bridge.LeastPoint (Con coefs system)
open Cleap.Bridge.M150Sparse (pack packRow)
open Cleap.Bridge.M166Rows
open Lean Meta Elab Command

namespace Cleap.Tests.M166Tests

/-! ## One guard, by the kernel

An entry of a guard is a coefficient and a position. -/

/-- A position twice, and out of order. -/
example : gather 4 [(1, 3), (2, 0), (1, 3)] = [(0, 2), (3, 2)] := rfl
/-- **Terms that cancel leave nothing**, also after another one, and at the first and the last place. -/
example : gather 4 [(1, 3), (2, 0), (-1, 3), (-2, 0)] = [] := rfl
example : gather 4 [(1, 1), (-1, 1), (5, 1)] = [(1, 5)] := rfl
/-- A coefficient 0 leaves nothing. -/
example : gather 4 [(0, 2), (1, 1)] = [(1, 1)] := rfl
/-- **From the width on, the positions are public** and aren't in the row. No unknowns, and no terms. -/
example : gather 2 [(1, 2), (1, 1), (7, 5)] = [(1, 1)] := rfl
example : gather 0 [(1, 0), (1, 1)] = [] := rfl
example : gather 3 [] = [] := rfl
/-- The other direction of an equation. -/
example : flip (gather 3 [(1, 2), (-4, 0)]) = [(0, 4), (2, -1)] := rfl

/-- **Every list of at most four terms** over three positions, one of them public, with the coefficients -1, 0, 1 and 2: the row is today's, packed. -/
def terms : List (Int × Nat) := [-1, 0, 1, 2].flatMap fun c => [0, 1, 2].map fun i => (c, i)
def lists : Nat → List (List (Int × Nat))
  | 0 => [[]]
  | k + 1 => [] :: terms.flatMap fun t => (lists k).map (t :: ·)
/-- info: (22621, true) -/
#guard_msgs in
#eval let all := lists 4; (all.length, all.all fun ts => gather 2 ts == pack 0 (coefs 2 ts))

/-! ## Whole requests

The rows of a body are today's, packed. -/

/-- A variable twice in a guard, one that cancels, an equation, and a public number. The guards say `2a ≤ n`, `c + 2b = 0`, `n + 1 ≤ a` and nothing. -/
@[logic] def twice : N :=
  let n : N := free
  let c : N := free; let b : N := free; let a : N := free
  atom!(a + b + a ≤ b + n) &> atom!(a + c + b + b = a) &> atom!(n + 1 ≤ a) &> atom!(c ≤ c) &> a
#guard_msgs (drop info) in
#logic_graph twice public n
#guard_msgs (drop info) in
#logic_neg_table twice rules [guardAtom, letFree, guardsClash, valueClash, freeN]
def runTwice : RunReport twice.ctx twice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- The unknowns, today's rows, the new ones, and whether these are today's without the zeros. -/
def rowsOf {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty} (ρ : Cleap.Source.Env Γ) (e : Cleap.Source.Tm Γ a) : Nat × List M23Round.Row × List M150Sparse.Thin × Bool :=
  let old := system (SumFibre.numIx ρ) 0 e
  let new := thinRows (SumFibre.numIx ρ) 0 e
  (new.1, old.2.map fun c => (c.cs, c.k), new.2, new == (old.1, old.2.map thinCon))

/-- The guard that only cancels gives a row without terms. The equation gives two rows. -/
example : rowsOf (Inp.env (twice.input 5)) twice.negQuery.body =
  (3, [([2, 0, 0], -5), ([0, 2, 1], 0), ([0, -2, -1], 0), ([-1, 0, 0], 6), ([0, 0, 0], 0)], [([(0, 2)], -5), ([(1, 2), (2, 1)], 0), ([(1, -2), (2, -1)], 0), ([(0, -1)], 6), ([], 0)], true) := rfl
example : rowsOf (Inp.env oddSame.input) oddSame.negQuery.body =
  (3, [([2, 2, 1], -7), ([-2, -2, -1], 7)], [([(0, 2), (1, 2), (2, 1)], -7), ([(0, -2), (1, -2), (2, -1)], 7)], true) := rfl
/-- Public numbers are in the constants. -/
example : rowsOf (Inp.env (boxes.input 5 1)) boxes.negQuery.body =
  (3, [([0, 0, -1], 5), ([2000, 2000, -2000], 1), ([-2000, -2000, 2000], -1999)], [([(2, -1)], 5), ([(0, 2000), (1, 2000), (2, -2000)], 1), ([(0, -2000), (1, -2000), (2, 2000)], -1999)], true) := rfl
example : rowsOf (Inp.env round3.input) round3.negQuery.body =
  (4, [([0, -1, 1, 1], 9), ([-1, 1, 0, 0], 9), ([1, 0, -1, -1], 0)], [([(1, -1), (2, 1), (3, 1)], 9), ([(0, -1), (1, 1)], 9), ([(0, 1), (2, -1), (3, -1)], 0)], true) := rfl
/-- Eleven guards over ten unknowns. -/
example : (rowsOf (Inp.env (bakery.input 48)) bakery.negQuery.body).2.2.2 = true := rfl

/-! ## The user's theorem -/

/-- Step M121's demand in `bakery`, the innermost unknown first. -/
def ten : List Nat := [40, 50, 61, 37, 71, 47, 52, 66, 43, 58]
/--
info: #m166_confirm Cleap.Tests.M166Tests.twice: Cleap.Tests.M166Tests.twice.rows: there is no result at this input
evidence: Evidence.guards
  { lines := [{ how := M23Round.Rule.sum [(1, M23Round.Src.row 0), (2, M23Round.Src.row 3)], says := ([0, 0, 0], 7) }],
    last := M23Round.Src.line 0 }
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#m166_confirm (twice.replyAny (Request.any (twice.input 5)) runTwice) by (.guards ⟨[⟨.sum [(1, .row 0), (2, .row 3)], ([0, 0, 0], 7)⟩], .line 0⟩) as rows
#guard_msgs (drop info) in
#logic_neg_confirm (twice.replyAny (Request.any (twice.input 5)) runTwice) by (.guards ⟨[⟨.sum [(1, .row 0), (2, .row 3)], ([0, 0, 0], 7)⟩], .line 0⟩) as today
/-- **It is the same theorem**, by the same axioms. -/
example : type_of% twice.today := twice.rows
/-- info: 'Cleap.Tests.M166Tests.twice.rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twice.rows
/-- info: 'Cleap.Tests.M166Tests.twice.today' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twice.today

/-! ## The same words, theorem and axioms

`same` gives each command one request and compares what the user gets: the messages without the command's name, the constant with its statement and axioms, and that a refusal leaves nothing behind. -/

/-- What one command leaves: its messages, the statement and the axioms, and how many constants are new. -/
def left (cmd : Name) (mk : Ident → CommandElabM Syntax) (query : Name) : CommandElabM (String × Option Expr × List Name × Bool) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let count (env : Environment) : Nat := env.constants.map₂.foldl (fun n _ _ => n + 1) 0
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand (← mk (mkIdent `m166))
  let said := "\n".intercalate (← (← get).messages.toList.mapM fun m => return (← m.data.toString).replace cmd.toString "#")
  let env ← getEnv
  let name := query ++ `m166
  let out ← match env.find? name with
    | some i => return (said, some i.type, (← liftCoreM (collectAxioms name)).toList.mergeSort (·.toString ≤ ·.toString), true)
    | none => pure (said, none, [], count env == count s.env)
  set s
  return out

/-- Runs today's command, this step's, this step's without the rule, and the command as it was before step M166A, with this answer and evidence, and shows what they all say. -/
def same (query : Name) (ans : Term) (w? : Option Term) : CommandElabM String := do
  let s ← get
  let one ← left `«#logic_neg_confirm» (fun t => match w? with
    | some w => `(#logic_neg_confirm $ans by $w as $t) | none => `(#logic_neg_confirm $ans as $t)) query
  set s
  let two ← left `«#m166_confirm» (fun t => match w? with
    | some w => `(#m166_confirm $ans by $w as $t) | none => `(#m166_confirm $ans as $t)) query
  set s
  let three ← left `«#m166_always» (fun t => match w? with
    | some w => `(#m166_always $ans by $w as $t) | none => `(#m166_always $ans as $t)) query
  set s
  let four ← left `«#m159_before» (fun t => match w? with
    | some w => `(#m159_before $ans by $w as $t) | none => `(#m159_before $ans as $t)) query
  set s
  unless one == two && one == three && one == four do throwError "not the same:\n{one.1}\n{two.1}\n{three.1}\n{four.1}"
  unless one.2.2.2 do throwError "something is left behind"
  return if one.2.1.isSome then s!"accepted, by {one.2.2.1}" else (one.1.splitOn "\n").head!

/-- `same`, for each piece of evidence. -/
elab "#same " q:ident ans:term:max ws:("|" term)* : command => do
  let query ← liftCoreM (realizeGlobalConstNoOverload (mkIdentFrom q (q.getId ++ `negQuery)))
  let ws := ws.raw.map fun w => (⟨w[1]⟩ : Term)
  if ws.isEmpty then logInfo (← same query.getPrefix ans none)
  else logInfo ("\n".intercalate (← ws.toList.mapM fun w => same query.getPrefix ans (some w)))

/-- Line `i` with another row. -/
def saying (i : Nat) (says : M23Round.Row) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with says } }
/-- A row with a number at place `i`. -/
def at_ (n i : Nat) (c : Int) : List Int := (List.range n).map fun j => if j = i then c else 0

/- **Variables that repeat and cancel, and an equation.** Right; right with both directions of the equation and the empty row; then wrong in a variable that cancels, in the direction of the equation, and in the constant; and a row that isn't there. -/
/--
info: accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 7
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [0, 2, 1] with the constant 0
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 0
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 5, and the request has no such row
-/
#guard_msgs in
#same twice (twice.replyAny (Request.any (twice.input 5)) runTwice) | (.guards ⟨[⟨.sum [(1, .row 0), (2, .row 3)], ([0, 0, 0], 7)⟩], .line 0⟩)
  | (.guards ⟨[⟨.sum [(1, .row 0), (1, .row 1), (3, .row 4)], ([2, 2, 1], -5)⟩, ⟨.sum [(1, .row 2), (2, .row 3), (1, .line 0)], ([0, 0, 0], 7)⟩], .line 1⟩)
  | (.guards ⟨[⟨.sum [(1, .row 0), (2, .row 3)], ([0, 1, 0], 7)⟩], .line 0⟩) | (.guards ⟨[⟨.sum [(1, .row 1)], ([0, -2, -1], 0)⟩], .line 0⟩)
  | (.guards ⟨[⟨.div 1 (.row 4), ([0, 0, 0], 1)⟩], .line 0⟩) | (.guards ⟨[⟨.div 1 (.row 5), ([0, 0, 0], 1)⟩], .line 0⟩)
/- One value: the table's equation is under the guards. With the public number 13, 6 is a value of `a` that the first guard allows and the third doesn't. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-2, 0, 0] with the constant 20
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 7, and the request has no such row
-/
#guard_msgs in
#same twice (twice.reply (Request.make (twice.input 13) (.ofNat 6)) runTwice) | (.value ⟨[⟨.sum [(1, .row 5), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩) | (.value ⟨[⟨.sum [(1, .row 6), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)
  | (.value ⟨[⟨.sum [(1, .row 7), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)

/- Right; then line 0, line 9 and the sum wrong, and of two wrong lines the first is named; a wrong end; no lines; a row that isn't there. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: line 9 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, -1] with the constant 5
#: this evidence is refused: line 10 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 1
#: this evidence is refused: line 3 is the first that doesn't follow: what follows is another row: [0, 0, 0, -1, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 3 has the coefficient -1 there, so a large number satisfies the row
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 0 has the coefficient -12 there, so a large number satisfies the row
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 11, and the request has no such row
-/
#guard_msgs in
#same bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (baked 12 ten 48)) | (.guards (saying 0 (at_ 10 0 (-1), 5) (baked 12 ten 48)))
  | (.guards (saying 9 (at_ 10 8 (-1), 5) (baked 12 ten 48))) | (.guards (saying 10 (at_ 10 0 0, 2) (baked 12 ten 48)))
  | (.guards (saying 3 (at_ 10 3 (-1), 5) (saying 7 (at_ 10 7 (-1), 5) (baked 12 ten 48)))) | (.guards { baked 12 ten 48 with last := .line 3 }) | (.guards ⟨[], .row 0⟩)
  | (.guards ⟨[⟨.div 12 (.row 11), at_ 10 0 (-1), 4⟩], .line 0⟩)

/- **A row of the wrong width** is refused by today's words, also where only zeros are too many or missing, and after a line that is wrong for another reason. -/
/--
info: #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: line 4 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, -1, 0, 0, 0, 0, 0] with the constant 6
#: this evidence is refused: line 10 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 1
#: this evidence is refused: line 2 is the first that doesn't follow: what follows is another row: [0, 0, -1, 0, 0, 0, 0, 0, 0, 0] with the constant 6
-/
#guard_msgs in
#same bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (saying 0 (at_ 9 0 (-1), 4) (baked 12 ten 48))) | (.guards (saying 4 (at_ 11 4 (-1), 6) (baked 12 ten 48)))
  | (.guards (saying 10 ([], 1) (baked 12 ten 48))) | (.guards (saying 2 (at_ 10 2 (-1), 9) (saying 5 (at_ 9 5 (-1), 4) (baked 12 ten 48))))

/- **Scope.** Evidence with the value's equation isn't about every value. Then a table without the rule. -/
/-- info: #: this evidence is refused: it is about one value, and the request is about every value -/
#guard_msgs in
#same bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.value (baked 12 ten 48))
/-- info: #: this evidence is refused: the table doesn't have the rule guardsClash -/
#guard_msgs in
#same boxesBare (boxesBare.replyAny (Request.any (boxesBare.input 5 1)) runBare) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)

/- One value, with its equation and with the guards alone: 2 is even, and `w` is odd. Then the value 3, which is a result. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: the divisor doesn't divide 1, the coefficient of unknown 2
-/
#guard_msgs in
#same oddSame (oddSame.reply (Request.make oddSame.input (.ofNat 2)) runSame) | (.value ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([2, 2, 0], -5)⟩, ⟨.div 2 (.line 0), ([1, 1, 0], -2)⟩, ⟨.sum [(1, .row 1), (1, .row 2)], ([-2, -2, 0], 5)⟩, ⟨.sum [(2, .line 1), (1, .line 2)], ([0, 0, 0], 1)⟩], .line 3⟩)
  | (.guards ⟨[⟨.div 2 (.row 0), ([1, 1, 1], 0)⟩], .line 0⟩)
/-- info: #: this evidence is refused: every line follows, and the end isn't a contradiction: the row says -4 ≤ 0 where every unknown is 0, which is no contradiction -/
#guard_msgs in
#same oddSame (oddSame.reply (Request.make oddSame.input (.ofNat 3)) runSame) | (.value ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([2, 2, 0], -4)⟩], .line 0⟩)

/- **Evidence that is no derivation** goes to today's check: a rule, one that is wrong, and what the finder supplies. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: it doesn't check for this request
#: this evidence is refused: it is for 3 private numbers before the guards, and the term has 4
-/
#guard_msgs in
#same round3 (round3.replyAny (Request.any round3.input) run3) | (.rule (.inl (.freeN 4 [1, 1, 1]))) | (.rule (.inl (.freeN 4 [1, 1, 0]))) | (.rule (.inl (.freeN 3 [1, 1, 1])))
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
#same round3 (round3.replyAny (Request.any round3.input) run3)

/-! ## A check that stops

The public number is counted by either check. -/

/-- Right evidence for `boxes` where the public number divided by 2,000, upwards, is `c`. -/
def by_ (c : Int) : Derivation := ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩

/- **Undecided stays undecided, and a wrong line is still named** by the kernel's proof. -/
/--
info: #: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 500001
-/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) | (.guards (by_ 500001)) | (.guards (by_ 1))
/- With few heartbeats. -/
/--
info: #: The check stopped at the heartbeat limit. Whether this evidence is valid remains undecided.
#: The check stopped at the heartbeat limit. Whether this evidence is valid remains undecided.
-/
#guard_msgs in
set_option maxHeartbeats 100 in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 4001)) runBoxes) | (.guards (by_ 3)) | (.guards (by_ 1))

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M166Rows.confirmRows_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms confirmRows_eq
/-- info: 'Cleap.Bridge.M166Rows.confirmRowsAny_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms confirmRowsAny_eq
/-- info: 'Cleap.Bridge.M166Rows.thinRows_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms thinRows_eq

end Cleap.Tests.M166Tests
