import Cleap.Bridge.M117Early
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M98Client

/-!
# Cleap.Bridge.M117Tests: multipliers refused without a look at the numbers (step M117)

doc/TASK-LEAN-AFTER-976.md M117; doc/reports/REPORT-M117.md. The requests are those of public commands (step M98). Rows and unknowns are counted from 0. `boxes` has three guards over `a`, `b` and `t`, and
only the second reads the public number `k`. Its result is `a`.
-/

open Cleap.Source (Val Tm Total)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M98Client Cleap.Bridge.M117Early

namespace Cleap.Bridge.M117Tests

local notation "boxes!" => boxes.negQuery.body
local notation "bare!" => boxesBare.negQuery.body

/-- `freeN` over `n` unknowns. -/
abbrev guards (n : Nat) (ls : List Int) : Evidence := .rule (.inl (.freeN n ls))

/-! ## The order of the reasons -/

/-- **Guards alone**: the number of unknowns, the number of multipliers, the first negative one, and then the last question. Each row of this list has the later faults too. -/
theorem order : [guards 4 [-1, 1], guards 3 [-1, 1], guards 3 [-1, 1, -1], guards 3 [0, 0, 0]].map (early? boxes.negTable boxes!) =
    [some (.unknowns 3 4), some (.length 3 2), some (.negative 0 (-1)), none] := by decide +kernel

/-- **With the equation**, which has two rows: the number of multipliers, the first negative one, the first coefficient left over, and then the last question. -/
theorem order_sum : [[-1, 1], [-1, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1, 1]].map (fun ls => early? boxes.negTable boxes! (.sum ls)) =
    [some (.sum (.length 5 2)), some (.sum (.negative 0 (-1))), some (.sum (.leftover 0 (-1))), none] := by decide +kernel

/-- **The table comes first**, and for a request about every value the claim comes before it. -/
theorem table_first : early? boxesBare.negTable bare! (.sum [-1]) = some (.notEnabled (.inr .valueClash)) ∧
    earlyAny? boxesBare.negTable bare! (.sum [-1]) = some .oneValue := by decide +kernel

/-- An equation that isn't read is refused before anything is counted. -/
theorem not_read : early? boxes.negTable (.failed : Tm [] .nat) (.sum []) = some (.sum .unread) := by decide +kernel

/-! ## At any number -/

/-- **A wrong count at a thousand million and one**, about every value and about one as large. No kernel counts here. -/
theorem large : refusalAny? boxes.negTable (Inp.env (boxes.input 5 1000000001)) boxes! (guards 3 [-1, 1]) = some (.length 3 2) :=
  refusalAny?_early (by decide +kernel)
theorem large_value : refusal? boxes.negTable (Inp.env (boxes.input 5 1000000001)) boxes! (.ofNat 1000000001) (.sum [0, 0, 0, 0, 1]) = some (.sum (.leftover 0 (-1))) :=
  refusal?_early (.inr (Total.ofNat _)) (by decide +kernel)

/-! ## The last question does need them -/

/-- **The first read that can't be left out.** The same table, term and evidence, all counts and signs right: 1,999 is refused and 2,000 is accepted. So nothing computed without the input decides this. -/
theorem needs_input : refusalAny? boxes.negTable (Inp.env (boxes.input 5 1999)) boxes! (guards 3 [0, 1, 1]) = some .fails ∧
    refusalAny? boxes.negTable (Inp.env (boxes.input 5 2000)) boxes! (guards 3 [0, 1, 1]) = none := by decide +kernel
/-- With the equation the reason has the value in it: the row `a - 7 ≤ 0` alone says `-7 ≤ 0`. -/
theorem needs_value : [3, 7].map (fun k => refusal? boxes.negTable (Inp.env (boxes.input 5 1)) boxes! (.ofNat k) (.sum [0, 0, 0, 1, 0])) =
    [some (.sum (.holds (-3))), some (.sum (.holds (-7)))] := by decide +kernel
/-- **Totality is needed** where the evidence is about a value: `⊥` is no number, and then the equation isn't read. -/
theorem needs_total : refusal? boxes.negTable (Inp.env (boxes.input 5 1)) boxes! .bot (.sum [1]) = some (.sum .unread) ∧
    early? boxes.negTable boxes! (.sum [1]) = some (.sum (.length 5 1)) := by decide +kernel
/-- A derivation is no list of multipliers. `early?` says nothing about its lines. -/
theorem derivations : early? boxes.negTable boxes! (.guards ⟨[], .line 0⟩) = none ∧
    refusalAny? boxes.negTable (Inp.env (boxes.input 5 1)) boxes! (.guards ⟨[], .line 0⟩) ≠ some .fails := by decide +kernel

/-! ## The readers, under Lean's usual limits -/

open Lean Meta Elab in
/-- What the command's reading says about evidence for a request, and what the reading of `early?` says. -/
elab "#m117_read " ans:term:max " by " w:term:max : command => Command.liftTermElabM do
  let r ← M19Confirm.readAsked ans
  let w ← Term.elabTermEnsuringType w (mkConst ``Evidence)
  Term.synthesizeSyntheticMVarsNoPostponing
  let w ← instantiateMVars w
  let whole ← r.at_ ``refusal? ``refusalAny? w
  let early ← mkAppM (if r.point?.isSome then ``early? else ``earlyAny?) #[r.tbl, r.body, w]
  let read (x : Expr) : MetaM String :=
    tryCatchRuntimeEx (return ((← M19Confirm.readRefusal x).map (·.text)).getD "nothing to read") fun _ => return "the depth limit"
  logInfo m!"command: {← read whole}\nearly: {← read early}"

/- A wrong count, and a negative multiplier of the first guard. Where a later guard with a public number is used, the command counts that number before it sees the sign. -/
/--
info: command: 3 rows need a multiplier each, and there are 2
early: 3 rows need a multiplier each, and there are 2
-/
#guard_msgs in
#m117_read (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (guards 3 [0, 1])
/--
info: command: row 0 is an inequality, and its multiplier -1 is negative
early: row 0 is an inequality, and its multiplier -1 is negative
-/
#guard_msgs in
#m117_read (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (guards 3 [-1, 0, 1])
/--
info: command: the depth limit
early: row 0 is an inequality, and its multiplier -1 is negative
-/
#guard_msgs in
#m117_read (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (guards 3 [-1, 1, 1])
/- The last question, at 100 and at 1,999. -/
/--
info: command: it doesn't check for this request
early: nothing to read
-/
#guard_msgs in
#m117_read (boxes.replyAny (Request.any (boxes.input 5 100)) runBoxes) by (guards 3 [0, 1, 1])
/--
info: command: the depth limit
early: nothing to read
-/
#guard_msgs in
#m117_read (boxes.replyAny (Request.any (boxes.input 5 1999)) runBoxes) by (guards 3 [0, 1, 1])
/- A missing rule, and evidence about one value for a request about all. -/
/--
info: command: the table doesn't have the rule valueClash
early: the table doesn't have the rule valueClash
-/
#guard_msgs in
#m117_read (boxesBare.reply (Request.make (boxesBare.input 5 2001) (.ofNat 2001) ((isTotal_iff _).mpr (.ofNat 2001))) runBare) by (.sum [0, 1])
/--
info: command: it is about one value, and the request is about every value
early: it is about one value, and the request is about every value
-/
#guard_msgs in
#m117_read (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.sum [0, 1])
/- With the equation the command counts the value before anything else, so even a wrong count is lost. -/
/--
info: command: the depth limit
early: 5 rows need a multiplier each, and there are 2
-/
#guard_msgs in
#m117_read (boxes.reply (Request.make (boxes.input 5 1) (.ofNat 2001) ((isTotal_iff _).mpr (.ofNat 2001))) runBoxes) by (.sum [0, 1])
/--
info: command: the depth limit
early: row 0 is an inequality, and its multiplier -1 is negative
-/
#guard_msgs in
#m117_read (boxes.reply (Request.make (boxes.input 5 1) (.ofNat 2001) ((isTotal_iff _).mpr (.ofNat 2001))) runBoxes) by (.sum [-1, 0, 0, 0, 1])
/--
info: command: the depth limit
early: the sum has unknown 0 with the coefficient -1, so a large number satisfies it
-/
#guard_msgs in
#m117_read (boxes.reply (Request.make (boxes.input 5 1) (.ofNat 2001) ((isTotal_iff _).mpr (.ofNat 2001))) runBoxes) by (.sum [0, 0, 0, 0, 1])
/--
info: command: the depth limit
early: nothing to read
-/
#guard_msgs in
#m117_read (boxes.reply (Request.make (boxes.input 5 1) (.ofNat 2001) ((isTotal_iff _).mpr (.ofNat 2001))) runBoxes) by (.sum [0, 0, 0, 1, 1])
/--
info: command: the sum says 0 ≤ 0, which is no contradiction
early: nothing to read
-/
#guard_msgs in
#m117_read (boxes.reply (Request.make (boxes.input 5 1) (.ofNat 3) ((isTotal_iff _).mpr (.ofNat 3))) runBoxes) by (.sum [0, 0, 0, 1, 1])

/-- info: 'Cleap.Bridge.M117Early.refusal?_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms refusal?_early
/-- info: 'Cleap.Bridge.M117Early.only_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms only_last
/-- info: 'Cleap.Bridge.M117Early.refusalAny?_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms refusalAny?_early
/-- info: 'Cleap.Bridge.M117Early.same_everywhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_everywhere
/-- info: 'Cleap.Bridge.M117Tests.large_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms large_value

end Cleap.Bridge.M117Tests
