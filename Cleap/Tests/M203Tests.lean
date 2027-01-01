import Cleap.Bridge.M203Pieces
import Cleap.Tests.M166Tests

/-!
# Cleap.Tests.M203Tests: a check in one computation and in pieces, against `#logic_neg_confirm` (steps M203 and M203A)

doc/TASK-LEAN-AFTER-1508.md M203; doc/reports/REPORT-M203.md. `confirmFast_eq`, `guards_of_pieces` and `value_of_pieces` prove for all requests what is shown here for some. The requests and helpers are those of `M166Tests`. Lines and positions are counted from 0.
-/

open Cleap.Source (Val Var Tm)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation Src Rule)
open Cleap.Bridge.M121Client Cleap.Bridge.M13Client Cleap.Bridge.M98Client
open Cleap.Bridge.M121Long (baked)
open Cleap.Bridge.M150Sparse (Terms Thin ThinLine)
open Cleap.Bridge.M203Fast
open Cleap.Bridge.M203Pieces (perBlock blocks)
open Cleap.Tests.M166Tests
open Lean Meta Elab Command

namespace Cleap.Tests.M203Tests

/-! ## The functions, by the kernel -/

/-- **A tree finds what the list has**, at every place, and nothing beyond, also where the list fills the tree. -/
def rows (n : Nat) : List Thin := (List.range n).map fun i => ([(i, 1)], (i : Int))
example : ∀ n ∈ List.range 9, ∀ i ∈ List.range 10, look (grow 3 (rows n)).1 3 i = (rows n)[i]? := by decide +kernel
/-- What doesn't fit is left over, so a tree that is too small is noticed. -/
example : (grow 2 (rows 5)).2 = [([(4, 1)], 4)] := rfl
example : isNil (grow 2 (rows 4)).2 = true := rfl
/-- **The recursion depth doesn't grow with the rows**: 40 is enough for 1,000 rows. The first version of `grow` needed over 384, and so 13 exams reached Lean's limit of 512. -/
def growsAt (depth : Nat) : CommandElabM Bool := liftTermElabM do
  let all ← mkAppM ``isNil #[← mkAppM ``Prod.snd #[← mkAppM ``grow #[mkRawNatLit 10, ← mkAppM ``rows #[mkRawNatLit 1000]]]]
  let decl := .thmDecl { name := `again, levelParams := [], type := ← mkEq all (mkConst ``Bool.true), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  return ((← getEnv).addDeclCore 0 depth.toUSize decl none) matches .ok _
run_cmd unless ← growsAt 40 do throwError "deeper than 40"
/-- With such a tree the check is step M166's, so it is right all the same. -/
example : rowCheckF 0 1 [([(0, 1)], 1), ([(0, -1)], 0)] ⟨[⟨.sum [(1, .row 0), (1, .row 1)], [], 1⟩], .line 0⟩ = true := rfl
example : rowCheckF 0 1 [([(0, 1)], 1), ([(0, -1)], 0)] ⟨[⟨.sum [(1, .row 0), (1, .row 1)], [], 2⟩], .line 0⟩ = false := rfl
/-- The depth is enough. -/
example : ∀ n ∈ List.range 9, 2 ^ deep (rows n) [] ≥ n := by decide +kernel

/-- Terms at positions 0 and 1 with the coefficients -1 to 2. -/
def small : List Terms := [[]] ++ ([-1, 1, 2].flatMap fun a => [[(0, a)], [(1, a)]]) ++ ([-1, 1, 2].flatMap fun a => [-1, 1, 2].map fun b => [(0, a), (1, b)])
/-- **Adding, comparing and dividing are the functions that they stand for**, on all 256 pairs of small rows. -/
example : ∀ a ∈ small, ∀ b ∈ small, addToF 2 a b = M150Sparse.addTo 2 a b ∧ (pairs intBeq a b = true ↔ a = b) ∧
    (divides 2 a b = true ↔ M150Sparse.thinLeft 2 a = none ∧ a.map (fun p => (p.1, p.2 / 2)) = b) := by decide +kernel

/-- The rows of a body: variables that repeat and cancel, an equation, and public numbers. -/
example : guardRowsF (Inp.env (twice.input 5)) twice.negQuery.body = (3, [([(0, 2)], -5), ([(1, 2), (2, 1)], 0), ([(1, -2), (2, -1)], 0), ([(0, -1)], 6), ([], 0)]) := rfl
example : guardRowsF (Inp.env (boxes.input 5 1)) boxes.negQuery.body = (3, [([(2, -1)], 5), ([(0, 2000), (1, 2000), (2, -2000)], 1), ([(0, -2000), (1, -2000), (2, 2000)], -1999)]) := rfl
/-- After its fuel the function that it stands for goes on. -/
example : ∀ fuel ∈ List.range 6, rowsF (SumFibre.numIx (Inp.env (twice.input 5))) fuel twice.negQuery.body 0 = guardRowsF (Inp.env (twice.input 5)) twice.negQuery.body := by decide +kernel

/-! ## The same words, statement and axioms -/

/-- What one command leaves: its messages, the statement, the axioms, and how many constants are new. -/
def left (cmd : String) (stx : Syntax) (query : Name) : CommandElabM (String × Option Expr × List Name × Nat) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let count (env : Environment) : Nat := env.constants.map₂.foldl (fun n _ _ => n + 1) 0
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand stx
  let said := "\n".intercalate (← (← get).messages.toList.mapM fun m => return (← m.data.toString).replace cmd "#")
  let env ← getEnv
  let name := query ++ `m203
  let out ← match env.find? name with
    | some i => return (said, some i.type, (← liftCoreM (collectAxioms name)).toList.mergeSort (·.toString ≤ ·.toString), count env - count s.env)
    | none => pure (said, none, [], count env - count s.env)
  set s
  return out

/-- **The public command, as it is since step M203A and as it was before (`#m203_before`), and the three private ones say the same, prove the same by the same axioms, and leave nothing after a refusal.** The answer names how many constants the pieces are, where there are more than for one computation. -/
def same (query : Name) (ans w : Term) : CommandElabM String := do
  let s ← get
  let t := mkIdent `m203
  let before ← left "#m203_before" (← `(#m203_before $ans by $w as $t)) query
  set s
  let now ← left "#logic_neg_confirm" (← `(#logic_neg_confirm $ans by $w as $t)) query
  set s
  let one ← left "#m203_one" (← `(#m203_one $ans by $w as $t)) query
  set s
  let pieces ← left "#m203_pieces" (← `(#m203_pieces $ans by $w as $t)) query
  set s
  let split ← left "#m203_split" (← `(#m203_split $ans by $w as $t)) query
  set s
  for x in [now, one, pieces, split] do
    unless (x.1, x.2.1, x.2.2.1) == (before.1, before.2.1, before.2.2.1) do throwError "not the same:\n{before.1}\n{x.1}"
    if x.2.1.isNone && x.2.2.2 != 0 then throwError "something is left behind"
  let more := if pieces.2.2.2 > one.2.2.2 then s!", {pieces.2.2.2} constants in pieces" else ""
  return if before.2.1.isSome then s!"accepted, by {before.2.2.1}{more}" else (before.1.splitOn "\n").head!

elab "#equal " q:ident ans:term:max ws:("|" term)+ : command => do
  let query ← liftCoreM (realizeGlobalConstNoOverload (mkIdentFrom q (q.getId ++ `negQuery)))
  logInfo ("\n".intercalate (← ws.raw.toList.mapM fun w => same query.getPrefix ans ⟨w[1]⟩))

/- **Variables that repeat and cancel, an equation, public numbers.** Right, twice; then five kinds of wrong lines. -/
/--
info: accepted, by [Quot.sound, propext], 10 constants in pieces
accepted, by [Quot.sound, propext], 10 constants in pieces
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 7
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 5, and the request has no such row
#: this evidence is refused: line 0 is the first that doesn't follow: it divides by zero
#: this evidence is refused: line 0 is the first that doesn't follow: the multiplier -1 is negative
#: this evidence is refused: line 0 is the first that doesn't follow: it uses line 0, which isn't an earlier line
-/
#guard_msgs in
#equal twice (twice.replyAny (Request.any (twice.input 5)) runTwice) | (.guards ⟨[⟨.sum [(1, .row 0), (2, .row 3)], ([0, 0, 0], 7)⟩], .line 0⟩)
  | (.guards ⟨[⟨.sum [(1, .row 0), (1, .row 1), (3, .row 4)], ([2, 2, 1], -5)⟩, ⟨.sum [(1, .row 2), (2, .row 3), (1, .line 0)], ([0, 0, 0], 7)⟩], .line 1⟩)
  | (.guards ⟨[⟨.sum [(1, .row 0), (2, .row 3)], ([0, 1, 0], 7)⟩], .line 0⟩) | (.guards ⟨[⟨.div 1 (.row 5), ([0, 0, 0], 1)⟩], .line 0⟩)
  | (.guards ⟨[⟨.div 0 (.row 0), ([0, 0, 0], 1)⟩], .line 0⟩) | (.guards ⟨[⟨.sum [(-1, .row 0)], ([-2, 0, 0], 5)⟩], .line 0⟩) | (.guards ⟨[⟨.sum [(1, .line 0)], ([0, 0, 0], 7)⟩], .line 0⟩)

/- **One value, with its equation**: right, wrong, and a row that isn't there. -/
/--
info: accepted, by [Quot.sound, propext], 10 constants in pieces
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-2, 0, 0] with the constant 20
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 7, and the request has no such row
-/
#guard_msgs in
#equal twice (twice.reply (Request.make (twice.input 13) (.ofNat 6)) runTwice) | (.value ⟨[⟨.sum [(1, .row 5), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩) | (.value ⟨[⟨.sum [(1, .row 6), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)
  | (.value ⟨[⟨.sum [(1, .row 7), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)

/- One value, by the guards alone, and by its equation; a divisor that doesn't divide; an end that is no contradiction. -/
/--
info: accepted, by [Quot.sound, propext], 10 constants in pieces
#: this evidence is refused: line 0 is the first that doesn't follow: the divisor doesn't divide 1, the coefficient of unknown 2
-/
#guard_msgs in
#equal oddSame (oddSame.reply (Request.make oddSame.input (.ofNat 2)) runSame) | (.value ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([2, 2, 0], -5)⟩, ⟨.div 2 (.line 0), ([1, 1, 0], -2)⟩, ⟨.sum [(1, .row 1), (1, .row 2)], ([-2, -2, 0], 5)⟩, ⟨.sum [(2, .line 1), (1, .line 2)], ([0, 0, 0], 1)⟩], .line 3⟩)
  | (.guards ⟨[⟨.div 2 (.row 0), ([1, 1, 1], 0)⟩], .line 0⟩)
/-- info: #: this evidence is refused: every line follows, and the end isn't a contradiction: the row says -4 ≤ 0 where every unknown is 0, which is no contradiction -/
#guard_msgs in
#equal oddSame (oddSame.reply (Request.make oddSame.input (.ofNat 3)) runSame) | (.value ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([2, 2, 0], -4)⟩], .line 0⟩)

/- **Two blocks.** Right; then the first line, the last of the first block, the first of the second, and the last line wrong; two wrong lines, one in each block; three wrong ends; no lines. -/
/--
info: accepted, by [Quot.sound, propext], 12 constants in pieces
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: line 7 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, -1, 0, 0] with the constant 6
#: this evidence is refused: line 8 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, -1, 0] with the constant 4
#: this evidence is refused: line 10 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 1
#: this evidence is refused: line 3 is the first that doesn't follow: what follows is another row: [0, 0, 0, -1, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 3 has the coefficient -1 there, so a large number satisfies the row
#: this evidence is refused: every line follows, and the end isn't a contradiction: it uses line 11, which isn't an earlier line
#: this evidence is refused: every line follows, and the end isn't a contradiction: it uses unknown 10, and the request has no such unknown
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 0 has the coefficient -12 there, so a large number satisfies the row
-/
#guard_msgs in
#equal bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (baked 12 ten 48)) | (.guards (saying 0 (at_ 10 0 (-1), 5) (baked 12 ten 48)))
  | (.guards (saying 7 (at_ 10 7 (-1), 7) (baked 12 ten 48))) | (.guards (saying 8 (at_ 10 7 (-1), 4) (baked 12 ten 48))) | (.guards (saying 10 (at_ 10 0 0, 2) (baked 12 ten 48)))
  | (.guards (saying 3 (at_ 10 3 (-1), 5) (saying 9 (at_ 10 7 (-1), 5) (baked 12 ten 48)))) | (.guards { baked 12 ten 48 with last := .line 3 })
  | (.guards { baked 12 ten 48 with last := .line 11 }) | (.guards { baked 12 ten 48 with last := .unknown 10 }) | (.guards ⟨[], .row 0⟩)

/- **A row of the wrong width** is never packed, so no pieces are made, and the words are today's. -/
/--
info: #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: line 10 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 1
#: this evidence is refused: line 2 is the first that doesn't follow: what follows is another row: [0, 0, -1, 0, 0, 0, 0, 0, 0, 0] with the constant 6
-/
#guard_msgs in
#equal bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (saying 0 (at_ 9 0 (-1), 4) (baked 12 ten 48))) | (.guards (saying 10 ([], 1) (baked 12 ten 48)))
  | (.guards (saying 2 (at_ 10 2 (-1), 9) (saying 5 (at_ 9 5 (-1), 4) (baked 12 ten 48))))

/- Evidence that is no derivation, or not for this request, and a table without the rule. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: it doesn't check for this request
-/
#guard_msgs in
#equal round3 (round3.replyAny (Request.any round3.input) run3) | (.rule (.inl (.freeN 4 [1, 1, 1]))) | (.rule (.inl (.freeN 4 [1, 1, 0])))
/-- info: #: this evidence is refused: it is about one value, and the request is about every value -/
#guard_msgs in
#equal bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.value (baked 12 ten 48))
/-- info: #: this evidence is refused: the table doesn't have the rule guardsClash -/
#guard_msgs in
#equal boxesBare (boxesBare.replyAny (Request.any (boxesBare.input 5 1)) runBare) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)

/-! ## A check that stops -/

/- A public number that is too deep to count, with right and wrong evidence. -/
/--
info: #: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 500001
-/
#guard_msgs in
#equal boxes (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) | (.guards (by_ 500001)) | (.guards (by_ 1))
/- With few heartbeats. -/
/--
info: #: The check stopped at the heartbeat limit. Whether this evidence is valid remains undecided.
#: The check stopped at the heartbeat limit. Whether this evidence is valid remains undecided.
-/
#guard_msgs in
set_option maxHeartbeats 100 in
#equal boxes (boxes.replyAny (Request.any (boxes.input 5 4001)) runBoxes) | (.guards (by_ 3)) | (.guards (by_ 1))

/-- **All pieces share one count of heartbeats**, the kernel's own, which no function of Lean shows. So this looks for the least limits: for all pieces together, and for the same pieces where each has the limit for itself. -/
def least : CommandElabM (Nat × Nat) := do
  let s ← get
  let out ← liftTermElabM do
    let r ← M19Confirm.readAsked (← `((bakery.replyAny (Request.any (bakery.input 48)) runBakery)))
    let w ← M176Written.elabByLean (← `((.guards (baked 12 ten 48))))
    let some x ← M203Pieces.readParts r w | throwError "not read"
    let env ← getEnv
    M128Verdict.countAnew
    let .ok (_, after) ← (M203Pieces.fastPieces r w x).run env |>.run | throwError "not accepted"
    let news := after.constants.map₂.foldl (fun out n c => if env.contains n then out else out.push c) (#[] : Array ConstantInfo)
    let together (limit : Nat) : MetaM Bool := withOptions (maxHeartbeats.set · limit) do
      M128Verdict.countAnew
      return (← (M203Pieces.fastPieces r w x).run env |>.run) matches .ok _
    -- Each is checked again beside all others, with a count of its own.
    let alone (limit : Nat) : MetaM Bool := news.allM fun c => do
      M128Verdict.countAnew
      let decl ← match c with
        | .thmInfo t => pure (.thmDecl { t with name := `again })
        | .defnInfo d => pure (.defnDecl { d with name := `again })
        | _ => throwError "another kind"
      return (after.addDeclCore (limit * 1000).toUSize 10000 decl none) matches .ok _
    let search (f : Nat → MetaM Bool) : MetaM Nat := do
      for limit in [1:2000] do if ← f limit then return limit
      throwError "no limit is enough"
    return (← search together, ← search alone)
  set s
  return out
run_cmd
  let (together, alone) ← least
  unless 2 * alone ≤ together do throwError "together {together}, alone {alone}"

/-! ## Pieces that a wrong reading makes

The reader is a guess. Here it is wrong on purpose. Then `whole` decides, and only the command's own lemma is new. -/

/-- How the pieces for the bakery end if `f` changes what was read: first with the new functions, then with today's. -/
def misled (f : M203Pieces.Parts → M203Pieces.Parts) : CommandElabM String := do
  let s ← get
  let asked ← IO.mkRef ""
  liftTermElabM do
    let r ← M19Confirm.readAsked (← `((bakery.replyAny (Request.any (bakery.input 48)) runBakery)))
    let w ← M176Written.elabByLean (← `((.guards (baked 12 ten 48))))
    let some x ← M203Pieces.readParts r w | throwError "not read"
    let env ← getEnv
    for make in [M203Pieces.fastPieces, M203Pieces.splitPieces] do
      let said ← match ← (make r w (f x)).run env |>.run with
        | .ok (ok, env') => do
          unless env'.find? ok.constName! |>.isSome do throwError "no proof"
          pure "made"
        | .error .misread => pure "misread"
        | .error (.verdict (.rejected _)) => pure "rejected"
        | .error (.verdict _) => pure "another verdict"
      -- The command's environment has none of them.
      let count (env : Environment) : Nat := env.constants.map₂.foldl (fun n _ _ => n + 1) 0
      unless count (← getEnv) == count env do throwError "something is left behind"
      asked.modify (· ++ said ++ " ")
  set s
  return (← asked.get).trimAscii.toString

/--
info: [as read: made made,
 another width: misread misread,
 a row less: misread misread,
 a row more: misread misread,
 another row: misread misread,
 a line less: misread misread,
 another line: misread misread,
 another rule: misread misread]
-/
#guard_msgs in
run_cmd logInfo m!"{← [("as read", id), ("another width", fun x => { x with n := 11 }), ("a row less", fun x => { x with rows := x.rows.tail }),
  ("a row more", fun x => { x with rows := x.rows ++ [([], 1)] }), ("another row", fun x => { x with rows := x.rows.modify 3 fun t => (t.1, t.2 + 1) }),
  ("a line less", fun x => { x with lines := x.lines.tail }), ("another line", fun x => { x with lines := x.lines.modify 9 fun l => { l with says := ([], 1) } }),
  ("another rule", fun x => { x with lines := x.lines.modify 9 fun l => { l with how := .div 1 (.row 9) } })].mapM fun (name, f) => return s!"{name}: {← misled f}"}"

/-! ## Blocks -/

/-- Every line is in one block, in order, and no block is empty or too long. -/
example : ∀ n ∈ List.range 40, (blocks perBlock (List.range n)).flatten = List.range n ∧ ∀ b ∈ blocks perBlock (List.range n), 0 < b.length ∧ b.length ≤ 8 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M203Fast.confirmFast_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms confirmFast_eq
/-- info: 'Cleap.Bridge.M203Fast.confirmFastAny_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms confirmFastAny_eq
/-- info: 'Cleap.Bridge.M203Cuts.guards_of_pieces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M203Cuts.guards_of_pieces
/-- info: 'Cleap.Bridge.M203Cuts.value_of_pieces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M203Cuts.value_of_pieces
/-- info: 'Cleap.Bridge.M203Cuts.guards_of_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M203Cuts.guards_of_split

end Cleap.Tests.M203Tests
