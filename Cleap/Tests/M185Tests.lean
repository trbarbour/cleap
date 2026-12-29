import Cleap.Bridge.M121Client
import Cleap.Bridge.M98Client
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M176Read

/-!
# Cleap.Tests.M185Tests: where the evidence reader stops (step M185)

doc/TASK-LEAN-AFTER-1379.md M185; doc/reports/REPORT-M185.md. `written% w` reads evidence from its syntax, or leaves it to Lean. Here both ways are compared at the places where the reader stops, or builds a term in another way. Only the term `written%` is used, none of the reader's functions, so these tests hold for any reader behind it.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M121Client Cleap.Bridge.M98Client
open Lean Meta Elab Command

namespace Cleap.Tests.M185Tests

/-! ## The same term -/

/-- The term and what it looks like, or the messages. -/
def term (w : Term) : CommandElabM (Except String (Expr × String)) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let e ← liftTermElabM do
    try
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTermEnsuringType w (mkConst ``Evidence)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      return Except.ok (e, (← ppExpr e).pretty)
    catch x => return .error (← x.toMessageData.toString)
  set s
  return e

/-- What came out both ways, or an error if it isn't the same. -/
def compare (w : Term) : CommandElabM (Except String Expr) := do
  match ← term w, ← term (← `(written% $w)) with
  | .ok (a, x), .ok (b, y) =>
    unless a == b && x == y do throwError "another term:\n{x}\n{y}"
    return .ok a
  | .error a, .error b =>
    unless a == b do throwError "other messages:\n{a}\n{b}"
    return .error a
  | .ok (a, _), .error b => throwError "only by Lean: {a}\n{b}"
  | .error a, .ok (b, _) => throwError "only by written%: {b}\n{a}"

elab "#edge " w:term:max : command => do
  match ← compare w with
  | .ok _ => logInfo "the same term"
  | .error e => logInfo m!"the same message: {(e.splitOn "\n").head!}"

/-- Evidence given as text. -/
def read (text : String) : CommandElabM Term := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok s => return ⟨s⟩
  | .error e => throwError "{e}"

/-- Each text has to be accepted, with the same term. -/
def all (texts : List String) : CommandElabM Unit := do
  for t in texts do
    if let .error e ← compare (← read t) then throwError "{t}\n{e}"
  logInfo m!"{texts.length} the same"

def inside (n : Nat) (x : String) : String := "".pushn '(' n ++ x ++ "".pushn ')' n
/-- One line with these numbers, and this constant. -/
def row (cs : List String) (k : String := "1") : String := s!"(.guards ⟨[⟨.div 2 (.row 1), ([{", ".intercalate cs}], {k})⟩], .line 0⟩)"

/- **16 pairs of brackets and 17**, around each part that the reader takes out of its brackets. -/
/-- info: 15 the same -/
#guard_msgs in
run_cmd all <| [1, 16, 17].flatMap fun n =>
  [row ["0", inside n "5"], row ["0", inside n "-5"], s!"(.guards ⟨[], {inside n ".row 1"}⟩)", s!"(.guards ⟨[⟨{inside n ".div 2 (.row 1)"}, ([0], 1)⟩], .row 1⟩)", inside (n + 1) ".value ⟨[], .row 1⟩"]
/- One pair around a line, a row, the two together, a part of a sum and the derivation. -/
/-- info: 5 the same -/
#guard_msgs in
run_cmd all ["(.guards ⟨[(⟨.div 2 (.row 1), ([0], 1)⟩)], .row 1⟩)", "(.guards ⟨[⟨.div 2 (.row 1), (([0]), 1)⟩], .row 1⟩)", "(.guards ⟨[⟨.div 2 (.row 1), (([0], 1))⟩], .row 1⟩)",
  "(.guards ⟨[⟨.sum [((1, .row 1))], ([0], 1)⟩], .row 1⟩)", "(.guards (⟨[], .row 1⟩))"]

/-- `n` numbers, `n` parts of a sum, `n` lines, and the last entry of each list. -/
def lists (n : Nat) (number := "-1") (part := "(1, .row 0)") (line := "⟨.div 2 (.row 1), ([0], 1)⟩") : List String :=
  let numbers := ", ".intercalate ((List.range (n - 1)).map (fun i => toString i) ++ [number])
  let parts := ", ".intercalate ((List.range (n - 1)).map (fun i => s!"({i}, .row {i})") ++ [part])
  let lines := ", ".intercalate ((List.range (n - 1)).map (fun i => s!"⟨.div 2 (.row {i}), ([{i}, 0], 1)⟩") ++ [line])
  [s!"(.guards ⟨[⟨.div 2 (.row 1), ([{numbers}], 1)⟩], .line 0⟩)", s!"(.guards ⟨[⟨.sum [{parts}], ([0], 1)⟩], .line 0⟩)", s!"(.guards ⟨[{lines}], .line 0⟩)",
   s!"(.guards ⟨[{lines}, ⟨.sum [{parts}], ([{numbers}], 1)⟩], .line 0⟩)"]
/- **32 entries and 33**: numbers, parts, lines, and all of them. Lean builds the longer ones in parts bound by `let`. Written out, and with the last entry computed. -/
/-- info: 32 the same -/
#guard_msgs in
run_cmd all <| [31, 32, 33, 34].flatMap fun n => lists n ++ lists n "(1 - 2)" "(1, .row (0 + 1))" "⟨.div (1 + 1) (.row 1), ([0], 1)⟩"
/-- info: [(32, false), (33, true)] -/
#guard_msgs in
run_cmd do
  let mut found := []
  for n in [32, 33] do
    for t in lists n do
      let .ok e ← compare (← read t) | throwError "refused"
      -- The last text has one line more, so its lines are in parts from 32 on.
      if t != (lists n).getLast! then found := found ++ [(n, (e.find? (·.isLet)).isSome)]
  logInfo m!"{found.eraseDups}"

/- **`-0`, and other ways to write a number**: among others, as the constant and as a multiplier. -/
/-- info: 17 the same -/
#guard_msgs in
run_cmd all <| (["-0", "(-0)", "-(0)", "-00", "-0x0", "0x0", "00", "0 - 0", "- 1", "-(1)", "1_000", "0b11", "--1"].map fun c => row ["2", if c == "--1" then "- -1" else c, "-3"]) ++
  [row ["1"] "-0", row ["-0"] "-0", "(.guards ⟨[⟨.sum [(-0, .row 1)], ([0], 1)⟩], .row 1⟩)", "(.value ⟨[⟨.sum [(0, .unknown 0), (-0, .row 0)], ([0, -0], 0)⟩], .row 0⟩)"]
/- `-0` stays another term than `0`. -/
example : (written% (.guards ⟨[⟨.div 2 (.row 1), ([-0], 1)⟩], .line 0⟩)) = .guards ⟨[⟨.div 2 (.row 1), ([0], 1)⟩], .line 0⟩ := rfl
/-- info: false -/
#guard_msgs in
run_cmd do
  let .ok a ← compare (← read (row ["-0"])) | throwError "refused"
  let .ok b ← compare (← read (row ["0"])) | throwError "refused"
  logInfo m!"{a == b}"

/- **Large numbers**, in each place where one can be. -/
/-- info: 16 the same -/
#guard_msgs in
run_cmd all <| [20, 309, 1000, 3000].flatMap fun d =>
  let n := toString (10 ^ d + 7)
  [row [n, s!"-{n}", "0"], row ["1"] s!"-{n}", s!"(.guards ⟨[⟨.div {n} (.row {n}), ([1], 1)⟩], .line {n}⟩)", s!"(.guards ⟨[⟨.sum [({n}, .line 0), (-{n}, .row 2)], ([1], 1)⟩], .line 0⟩)"]

/- **Computed entries among written ones**, in every place. -/
def number : Int := 3
def place : Nat := 0
/-- info: 25 the same -/
#guard_msgs in
run_cmd all <| (["1 + 1", "(2 : Int)", "number", "id (-3)", "Int.negSucc 2", "if place = 0 then 1 else 2"].flatMap fun c => [row [c, "0", "-1"], row ["0", c, "-1"], row ["0", "-1", c]]) ++
  [row ["0"] "number", "(.guards ⟨[⟨.div place.succ (.row 1), ([0], 1)⟩], .line 0⟩)", "(.guards ⟨[⟨.div 2 (.row place), ([0], 1)⟩], .line 0⟩)", "(.guards ⟨[⟨.sum [(1, .row 0), (number, .row 1)], ([0], 1)⟩], .line 0⟩)",
   "(.guards ⟨[⟨.div 2 (.row 1), ([0], 1)⟩], .line place⟩)", "(.guards ⟨[⟨.div 2 (.row 1), (0 :: [1, 2], 1)⟩], .line 0⟩)", "(let z := -1; .guards ⟨[⟨.div 2 (.row 1), ([0, z], 1)⟩], .line 0⟩)"]

/-! ### Instances -/

section
/-- 7 is 3 here, and a minus sign does nothing. -/
local instance seven : OfNat Int 7 := ⟨3⟩
local instance seventh : OfNat Nat 7 := ⟨2⟩
local instance same : Neg Int := ⟨id⟩
/-- info: the same term -/
#guard_msgs in
#edge (.guards ⟨[⟨.div 7 (.row 7), ([0, 7, -7, -1], 7)⟩], .line 7⟩)
/-- info: the same term -/
#guard_msgs in
#edge (.guards ⟨[⟨.div 7 (.row 7), ([0, 7, -7, 3 + 4], 7)⟩], .line 7⟩)
example : (written% (.guards ⟨[⟨.div 7 (.row 7), ([7, -7], 1)⟩], .line 0⟩)) = .guards ⟨[⟨.div 2 (.row 2), ([Int.ofNat 3, Int.ofNat 3], Int.ofNat 1)⟩], .line 0⟩ := rfl
end
/- Instances that are variables, in a list of 33, so that they are used inside the parts bound by `let`. -/
example (one : OfNat Int 1) (neg : Neg Int) :
    (written% (.guards ⟨[⟨.div 2 (.row 1), ([0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1], 1)⟩], .line 0⟩)) =
      .guards ⟨[⟨.div 2 (.row 1), ([0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1], 1)⟩], .line 0⟩ := by with_reducible rfl
section
attribute [-instance] Int.instNegInt Lean.Grind.Ring.toNeg Lean.Grind.AddCommGroup.toNeg
/- **No instance for the last number**: what was read before it is thrown away, and the message is Lean's. -/
/-- info: the same message: failed to synthesize instance of type class -/
#guard_msgs in
#edge (.guards ⟨[⟨.div 2 (.row 1), ([0, 1, 2, 3], -1)⟩], .line 0⟩)
end

/-! ### Notation with another meaning

**The reader takes `[…]`, `(…, …)` and `⟨…⟩` as Lean defines them.** Where a client's `macro_rules` gives one of them another meaning, Lean's term has it and that of `written%` doesn't. A number is always what it means here, also a negative one. -/

section
local macro_rules | `(-$n:num) => `(Int.negSucc $n)
/-- info: the same term -/
#guard_msgs in
#edge (.guards ⟨[⟨.div 2 (.row 1), ([0, -1], 1)⟩], .line 0⟩)
example : (written% (.guards ⟨[⟨.div 2 (.row 1), ([-1], 1)⟩], .line 0⟩)) = .guards ⟨[⟨.div 2 (.row 1), ([Int.negSucc 1], 1)⟩], .line 0⟩ := rfl
end
section
local macro_rules | `([$x, $y]) => `([$y, $x, 5])
example : (.guards ⟨[⟨.div 2 (.row 1), ([0, 1], 1)⟩], .line 0⟩ : Evidence) = .guards ⟨[⟨.div 2 (.row 1), (1 :: 0 :: 5 :: .nil, 1)⟩], .line 0⟩ := rfl
example : (written% (.guards ⟨[⟨.div 2 (.row 1), ([0, 1], 1)⟩], .line 0⟩)) = .guards ⟨[⟨.div 2 (.row 1), (0 :: 1 :: .nil, 1)⟩], .line 0⟩ := rfl
end
section
local macro_rules | `(($x, $_)) => `(Prod.mk $x 9)
example : (.guards ⟨[⟨.div 2 (.row 1), ([0], 1)⟩], .line 0⟩ : Evidence) = .guards ⟨[⟨.div 2 (.row 1), .mk [0] 9⟩], .line 0⟩ := rfl
example : (written% (.guards ⟨[⟨.div 2 (.row 1), ([0], 1)⟩], .line 0⟩)) = .guards ⟨[⟨.div 2 (.row 1), .mk [0] 1⟩], .line 0⟩ := rfl
end

/-! ## The same theorem -/

/-- What `#logic_neg_confirm` leaves: its messages, the statement and the axioms. A refusal has to leave nothing. -/
def left (query : Name) (ans w : Term) : CommandElabM (String × Option Expr × List Name) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let count (env : Environment) : Nat := env.constants.map₂.foldl (fun n _ _ => n + 1) 0
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand (← `(#logic_neg_confirm $ans by $w as $(mkIdent `m185)))
  let said := "\n".intercalate (← (← get).messages.toList.mapM fun m => m.data.toString)
  let env ← getEnv
  let name := query ++ `m185
  let out ← match env.find? name with
    | some i => pure (said, some i.type, (← liftCoreM (collectAxioms name)).toList.mergeSort (·.toString ≤ ·.toString))
    | none => do
      unless count env == count s.env do throwError "something is left behind"
      pure (said, none, [])
  set s
  return out

def request : String := "(boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes)"

/-- Five boxes: `boxes.input 5 1` has no result. The same messages, statement and axioms both ways. -/
def theorem? (w : Term) : CommandElabM Unit := do
  let ans ← read request
  let one ← left `Cleap.Bridge.M98Client.boxes ans w
  let two ← left `Cleap.Bridge.M98Client.boxes ans (← `((written% $w)))
  unless one == two do throwError "not the same:\n{one.1}\n{two.1}"
  logInfo (if one.2.1.isSome then s!"accepted, by {one.2.2}" else (one.1.splitOn "\n").head!)
elab "#theorem " w:term:max : command => theorem? w

/-- The evidence: twice the second row, divided, and `m` times the sum with the third. -/
def boxesBy (first := "([1, 1, -1], 1)") (more := "") (factor := "") (last := s!"([0, 0, 0], 1{factor})") : String :=
  s!"(.guards ⟨[⟨.div 2000 (.row 1), {first}⟩, ⟨.sum [(2000{factor}, .line 0), (1{factor}, .row 2)], {last}⟩{more}], .line 1⟩)"

/- **Accepted**: as it is; 17 brackets; `-0`; a computed number; numbers of 40 digits; 33 lines and 41. -/
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
run_cmd theorem? (← read boxesBy)
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
run_cmd theorem? (← read (boxesBy (first := s!"([1, {inside 17 "1"}, -1], 1)")))
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
run_cmd theorem? (← read (boxesBy (last := "([0, -0, 0], 1)")))
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
run_cmd theorem? (← read (boxesBy (last := "([0, 0, 2 - 2], 1)")))
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
run_cmd theorem? (← read (boxesBy (factor := "".pushn '0' 40)))
def again (n : Nat) : String := String.join (List.replicate n ", ⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩")
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
run_cmd theorem? (← read (boxesBy (more := again 31)))
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
run_cmd theorem? (← read (boxesBy (more := again 39)))
/- **Refused**: a wrong number in 17 brackets, a wrong last line of 33, and a number that a local instance changes. -/
/-- info: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
run_cmd theorem? (← read (boxesBy (first := s!"([1, {inside 17 "2"}, -1], 1)")))
/-- info: #logic_neg_confirm: this evidence is refused: line 32 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
run_cmd theorem? (← read (boxesBy (more := again 30 ++ ", ⟨.div 2000 (.row 1), ([1, 1, 1], 1)⟩")))
section
local instance two : OfNat Int 1 := ⟨Int.ofNat 2⟩
/-- info: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
run_cmd theorem? (← read boxesBy)
end
section
/- An instance that gives the same number in another way. -/
local instance one : OfNat Int 1 := ⟨Int.ofNat 1⟩
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
run_cmd theorem? (← read boxesBy)
end
/- **Under notation with another meaning the kernel checks what each way has read.** Lean's reading of this evidence is refused here, and that of `written%` accepted. The theorem is the one about this request, and its proof is right. -/
section
local macro_rules | `([$x, $y, $z]) => `([$z, $y, $x, 5])
/-- info: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
run_cmd do
  let ans ← read request
  let w ← read boxesBy
  let one ← left `Cleap.Bridge.M98Client.boxes ans w
  let two ← left `Cleap.Bridge.M98Client.boxes ans (← `((written% $w)))
  unless two.2.1.isSome && two.2.2 == [``Quot.sound, ``propext] do throwError "not accepted"
  logInfo (one.1.splitOn "\n").head!
end

end Cleap.Tests.M185Tests
