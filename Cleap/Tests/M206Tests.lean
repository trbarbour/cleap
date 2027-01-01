import Cleap.Bridge.M203Pieces
import Cleap.Bridge.M206Confirm
import Cleap.Tests.M203ATests

/-!
# Cleap.Tests.M206Tests: a check that reads only the rows that a line asks for (steps M206, M206A)

doc/TASK-LEAN-AFTER-1570.md M206; doc/reports/REPORT-M206.md, REPORT-M206A.md. `confirmMixed_eq` and `confirmLazy_eq` prove for all requests and all evidence what is shown here for some. The requests and helpers are those of `M166Tests`, `M203Tests` and `M203ATests`. Lines and positions are counted from 0.
-/

open Cleap.Source (Val)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M121Client Cleap.Bridge.M13Client Cleap.Bridge.M98Client
open Cleap.Bridge.M121Long (baked)
open Cleap.Bridge.M150Sparse (Thin ThinLine)
open Cleap.Bridge.M166Rows (rowFirst)
open Cleap.Bridge.M203Fast Cleap.Bridge.M206Lazy Cleap.Bridge.M206Every
open Cleap.Tests.M166Tests Cleap.Tests.M203Tests
open Lean Meta Elab Command

namespace Cleap.Tests.M206Tests

/-! ## The functions, by the kernel -/

/-- **A position is found, or found missing, with any number of halvings**, also where the list is longer than the halves reach. -/
example : ∀ d ∈ List.range 5, ∀ n ∈ List.range 10, ∀ i ∈ List.range 20, atL d (rows n) i = (rows n)[i]? := by decide +kernel

/-- `rows`, made one by one from the front. -/
def made : Nat → Nat → List Thin
  | 0, _ => []
  | n + 1, i => ([(i, 1)], (i : Int)) :: made n (i + 1)

/-- Whether the kernel accepts `b = true` within so many heartbeats and so deep. -/
def within (beats depth : Nat) (b : Expr) : MetaM Bool := do
  let decl := .thmDecl { name := `again, levelParams := [], type := ← mkEq b (mkConst ``Bool.true), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  M128Verdict.countAnew
  return ((← getEnv).addDeclCore beats.toUSize depth.toUSize decl none) matches .ok _

/-- The least limit in steps of `step`, up to a hundred. -/
def leastOf (step : Nat) (f : Nat → MetaM Bool) : MetaM Nat := do
  for k in [1:101] do if ← f (k * step) then return k * step
  throwError "no limit is enough"

/-- Evidence whose first line says that row 0 is something else, and evidence that ends in the last row of `n`. -/
def wrongFirst : Derivation := ⟨[⟨.sum [(1, .row 0)], ([1], 5)⟩], .line 0⟩
noncomputable def treeRefuses (n : Nat) : Bool := !checkF (deep (made n 0) wrongFirst.lines) 1 (made n 0) wrongFirst true
noncomputable def lazyRefuses (n : Nat) : Bool := !checkL halvings 1 (made n 0) wrongFirst true
noncomputable def mixedRefuses (n : Nat) : Bool := !checkM ahead halvings (deep (made n 0) wrongFirst.lines) 1 (made n 0) wrongFirst true
noncomputable def lazyFinds (n : Nat) : Bool := (atL halvings (made n 0) (n - 1)).isSome

/- **A wrong first line costs the same for 10 rows as for 1,000**, and with the trees it doesn't. And **the recursion depth to find the last row doesn't grow with the rows**: without `go` between the steps of `dropF` and `getF` it was 195 for 1,000 rows, of Lean's 512. -/
run_cmd liftTermElabM do
  let beats (f : Name) (n : Nat) : MetaM Nat := leastOf 1000 fun k => within k 10000 (mkApp (mkConst f) (mkRawNatLit n))
  let (few, many) := (← beats ``lazyRefuses 10, ← beats ``lazyRefuses 1000)
  unless few == many do throwError "lazy: {few} and {many}"
  let (few, many) := (← beats ``mixedRefuses 10, ← beats ``mixedRefuses 1000)
  unless few == many do throwError "mixed: {few} and {many}"
  let (few, many) := (← beats ``treeRefuses 10, ← beats ``treeRefuses 1000)
  unless 2 * few < many do throwError "with trees: {few} and {many}"
  unless ← within 0 10 (mkApp (mkConst ``lazyFinds) (mkRawNatLit 1000)) do throwError "deeper than 10"

/-- **The mixed check is the same wherever the trees begin**, also before the first line and after the last, for right lines, for a wrong one at each place, and where the trees are too small. -/
def three (wrong : Nat) : List ThinLine := (List.range 3).map fun i => ⟨.sum [(1, .row i), (1, .row 4)], [(i, 1), (4, 1)], if i = wrong then 9 else i + 4⟩
example : ∀ k ∈ List.range 5, ∀ d ∈ [0, 3], ∀ wrong ∈ List.range 4, linesM 5 2 d (rows 5) (three wrong) k (three wrong) 0 = (rowFirst 5 (rows 5) (three wrong) 0 (three wrong)).isNone := by decide +kernel
example : (List.range 4).map (fun wrong => linesM 5 2 3 (rows 5) (three wrong) 2 (three wrong) 0) = [false, false, false, true] := by decide +kernel

/-! ## The same words, statement and axioms -/

/-- **`#logic_neg_confirm` and `#m206_lazy` say the same as the command until step M206A (`#m203_one`) and until step M203A (`#m203_before`), prove the same by the same axioms, and leave nothing after a refusal.** -/
def alike (query : Name) (ans w : Term) : CommandElabM String := do
  let s ← get
  let t := mkIdent `m203
  let before ← left "#m203_before" (← `(#m203_before $ans by $w as $t)) query
  set s
  let trees ← left "#m203_one" (← `(#m203_one $ans by $w as $t)) query
  set s
  let lazy ← left "#m206_lazy" (← `(#m206_lazy $ans by $w as $t)) query
  set s
  let now ← left "#logic_neg_confirm" (← `(#logic_neg_confirm $ans by $w as $t)) query
  set s
  for x in [trees, lazy, now] do
    unless x == before do throwError "not the same:\n{before.1}\n{x.1}"
    if x.2.1.isNone && x.2.2.2 != 0 then throwError "something is left behind"
  return if before.2.1.isSome then s!"accepted, by {before.2.2.1}" else (before.1.splitOn "\n").head!

elab "#alike " q:ident ans:term:max ws:("|" term)+ : command => do
  let query ← liftCoreM (realizeGlobalConstNoOverload (mkIdentFrom q (q.getId ++ `negQuery)))
  logInfo ("\n".intercalate (← ws.raw.toList.mapM fun w => alike query.getPrefix ans ⟨w[1]⟩))

/- **Rows and lines that are there and that aren't.** Right; then a row beyond the last, a row of 5,000, a line that isn't earlier, division by zero, a negative multiplier. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 5, and the request has no such row
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 5000, and the request has no such row
#: this evidence is refused: line 0 is the first that doesn't follow: it uses line 0, which isn't an earlier line
#: this evidence is refused: line 0 is the first that doesn't follow: it divides by zero
#: this evidence is refused: line 0 is the first that doesn't follow: the multiplier -1 is negative
-/
#guard_msgs in
#alike twice (twice.replyAny (Request.any (twice.input 5)) runTwice) | (.guards ⟨[⟨.sum [(1, .row 0), (2, .row 3)], ([0, 0, 0], 7)⟩], .line 0⟩)
  | (.guards ⟨[⟨.div 1 (.row 5), ([0, 0, 0], 1)⟩], .line 0⟩) | (.guards ⟨[⟨.div 1 (.row 5000), ([0, 0, 0], 1)⟩], .line 0⟩)
  | (.guards ⟨[⟨.sum [(1, .line 0)], ([0, 0, 0], 7)⟩], .line 0⟩) | (.guards ⟨[⟨.div 0 (.row 0), ([0, 0, 0], 1)⟩], .line 0⟩) | (.guards ⟨[⟨.sum [(-1, .row 0)], ([-2, 0, 0], 5)⟩], .line 0⟩)

/- **A later line that uses an early row and an early line**, right and wrong. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 1 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 7
-/
#guard_msgs in
#alike twice (twice.replyAny (Request.any (twice.input 5)) runTwice)
  | (.guards ⟨[⟨.sum [(1, .row 4)], ([0, 0, 0], 0)⟩, ⟨.sum [(1, .row 0), (2, .row 3), (1, .line 0)], ([0, 0, 0], 7)⟩], .line 1⟩)
  | (.guards ⟨[⟨.sum [(1, .row 4)], ([0, 0, 0], 0)⟩, ⟨.sum [(1, .row 0), (2, .row 3), (1, .line 0)], ([0, 0, 0], 8)⟩], .line 1⟩)

/- **One value, with its equation**: right, wrong, and a row that isn't there. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-2, 0, 0] with the constant 20
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 7, and the request has no such row
-/
#guard_msgs in
#alike twice (twice.reply (Request.make (twice.input 13) (.ofNat 6)) runTwice) | (.value ⟨[⟨.sum [(1, .row 5), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)
  | (.value ⟨[⟨.sum [(1, .row 6), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩) | (.value ⟨[⟨.sum [(1, .row 7), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)

/- **A longer derivation.** Right; the first, a middle and the last line wrong; two wrong lines; four wrong ends; no lines; then rows of a wrong width, in the first and in the last line. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: line 7 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, -1, 0, 0] with the constant 6
#: this evidence is refused: line 10 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 1
#: this evidence is refused: line 3 is the first that doesn't follow: what follows is another row: [0, 0, 0, -1, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 3 has the coefficient -1 there, so a large number satisfies the row
#: this evidence is refused: every line follows, and the end isn't a contradiction: it uses line 11, which isn't an earlier line
#: this evidence is refused: every line follows, and the end isn't a contradiction: it uses unknown 10, and the request has no such unknown
#: this evidence is refused: every line follows, and the end isn't a contradiction: it uses row 40, and the request has no such row
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 0 has the coefficient -12 there, so a large number satisfies the row
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: line 10 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 1
-/
#guard_msgs in
#alike bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (baked 12 ten 48)) | (.guards (saying 0 (at_ 10 0 (-1), 5) (baked 12 ten 48)))
  | (.guards (saying 7 (at_ 10 7 (-1), 7) (baked 12 ten 48))) | (.guards (saying 10 (at_ 10 0 0, 2) (baked 12 ten 48))) | (.guards (saying 3 (at_ 10 3 (-1), 5) (saying 9 (at_ 10 7 (-1), 5) (baked 12 ten 48))))
  | (.guards { baked 12 ten 48 with last := .line 3 }) | (.guards { baked 12 ten 48 with last := .line 11 }) | (.guards { baked 12 ten 48 with last := .unknown 10 }) | (.guards { baked 12 ten 48 with last := .row 40 })
  | (.guards ⟨[], .row 0⟩) | (.guards (saying 0 (at_ 9 0 (-1), 4) (baked 12 ten 48))) | (.guards (saying 10 ([], 1) (baked 12 ten 48)))

/- **Evidence that is no derivation**, or for one value only. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: it doesn't check for this request
#: this evidence is refused: it is about one value, and the request is about every value
-/
#guard_msgs in
#alike round3 (round3.replyAny (Request.any round3.input) run3) | (.rule (.inl (.freeN 4 [1, 1, 1]))) | (.rule (.inl (.freeN 4 [1, 1, 0]))) | (.value ⟨[], .row 0⟩)

/-! ## A check that stops -/

/- A public number that is too deep to count; and a line that adds up 1,300 rows, where the check before step M203A decides, and 2,600, where both stop. -/
/--
info: #: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 500001
-/
#guard_msgs in
#alike boxes (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) | (.guards (by_ 500001)) | (.guards (by_ 1))
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused, but the reason can't be read:
#: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
-/
#guard_msgs in
#alike bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (M203ATests.longSum 1300 0)) | (.guards (M203ATests.longSum 1300 1)) | (.guards (M203ATests.longSum 2600 0))
/- With few heartbeats. -/
/-- info: #: The check stopped at the heartbeat limit. Whether this evidence is valid remains undecided. -/
#guard_msgs in
set_option maxHeartbeats 100 in
#alike boxes (boxes.replyAny (Request.any (boxes.input 5 4001)) runBoxes) | (.guards (by_ 3))

/-! ## The kernel computes the new check, and the theorem doesn't mention it -/

/-- info: [Cleap.Bridge.M206Lazy.confirmMixedAny] -/
#guard_msgs in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (baked 12 ten 48)) as t
/-- info: [Cleap.Bridge.M206Every.confirmLazyAny] -/
#guard_msgs in
#accepted_by #m206_lazy (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (baked 12 ten 48)) as t

#guard_msgs (drop info) in
#m206_lazy (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (baked 12 ten 48)) as readLazily
example : M19Cert.AbsentBy bakery.negTable (bakery.input 48).env bakery.negQuery.body (.guards (baked 12 ten 48)) := bakery.readLazily
/-- info: 'Cleap.Bridge.M121Client.bakery.readLazily' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bakery.readLazily

end Cleap.Tests.M206Tests
