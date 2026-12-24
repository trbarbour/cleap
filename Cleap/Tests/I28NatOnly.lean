import Cleap.Bridge.I28Trial
import Cleap.Bridge.PairComplete
import Cleap.Meta.PairGen
import Cleap.Tests.Basic

/-!
# Cleap.Tests.I28NatOnly: controls of the row-by-row check of `NatOnly` (step I28)

doc/TASK-LEAN-PARALLEL-478.md, I28; the check is `Cleap/Bridge/I28Trial.lean`, its rule `Cleap/Bridge/I28NatOnly.lean`.
`#i28_answer c` prints what the check says of the context `c`, and nothing stays declared. A proof is added by the
production function `addGenTheorem`, so `proved` means that `Meta` and the kernel accept it with that very statement,
and `rejected` that they accept the proof of its negation.
-/

open Lean Meta Elab Command
open KicsLean (Site TypingCtx)
open Cleap.Meta.Atomic (dryRun)
open Cleap.Bridge.I28
open Cleap.Std (N)

namespace Cleap.Tests.I28NatOnly

/-! ## The answer to a request -/

/-- What a request ends with. A limit that was reached isn't an answer about the context. -/
inductive Answer where
  | proved (axioms : Array Name)
  | rejected (path : List Nat) (site : String)
  | uncovered (table : Name) (why : String)
  | exhausted (why : String)
  | refused (why : String)

/-- Whether an exception says that a limit was reached, in the elaborator or in the kernel. -/
def isLimit (e : Exception) : MetaM Bool := do
  if e.isRuntime then return true
  let s ← e.toMessageData.toString
  return s.startsWith "(kernel) deterministic timeout" || s.startsWith "(kernel) deep recursion"

/-- Examines `ctx`, and adds what is found as the theorem `n`. -/
def answer (ctx n : Name) (known : List (Name × Expr) := []) : MetaM Answer :=
  tryCatchRuntimeEx
    (do match ← examine ctx known with
        | .proved pf =>
          Cleap.Meta.PairGen.addGenTheorem n (statement ctx) pf
          return .proved (← collectAxioms n)
        | .rejected path site pf =>
          Cleap.Meta.PairGen.addGenTheorem n (mkNot (statement ctx)) pf
          return .rejected path (← textOf m!"{site}")
        | .uncovered T why => return .uncovered T why)
    (fun e => do
      if ← isLimit e then return .exhausted (← textOf e.toMessageData) else return .refused (← textOf e.toMessageData))

def Answer.message : Answer → MessageData
  | .proved axs => m!"proved; axioms: {axs}"
  | .rejected path site => m!"rejected: the site read at {path} has the type {site}"
  | .uncovered T why => m!"uncovered: the table {T} {why}"
  | .exhausted _ => m!"exhausted"
  | .refused why => m!"refused: {why}"

/-- Prints the answer for a context, and undoes the theorem. -/
elab "#i28_answer " c:ident : command => do
  let ctx ← liftCoreM <| realizeGlobalConstNoOverload c
  logInfo (← dryRun <| liftTermElabM <| do addMessageContextFull (← answer ctx (ctx ++ `trial)).message)

/-! ## Contexts of the lifter -/

@[logic] def coin : N := N.zero <|> N.succ N.zero

/-- No call. -/
@[logic] def plain : N := let x : N := free; (x <|> N.zero) <|> failed

/-- No site. -/
@[logic] def noSite : N := N.succ N.zero

/-- One call, read by the table `coin.ctxR`. -/
@[logic] def oneCall : N := let x : N := free; let y := coin; x <|> y

/-- It reads its own table, and `coin`'s. -/
@[logic] def pay : N → N
  | .zero => coin
  | .succ n => let x : N := free; x <|> pay n

/-- Two calls of `pay`, and one of `coin`, which `pay` reads too. -/
@[logic] def twice : N := let x : N := free; let y := pay x; let z := pay y; let c := coin; (y <|> z) <|> c

/-- Its table has a call and a site, and so has the next one's: Lean gives both tables the matcher of the first. -/
@[logic] def link : N := let y := coin; y <|> N.zero
@[logic] def linked : N := let y := link; y <|> N.zero

/-- A Boolean root: a flat context, and not one of numbers only. -/
@[logic] def flag : Bool := let b : Bool := free; b <|> true

/-- A number of its own, and a Boolean root one call below. -/
@[logic] def below : Bool := let x : N := free; flag <|> atom!(x ≤ 3) &> true

/-- A pair root. -/
@[logic] def pair : N × N := let p : N × N := free; p

/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer plain.ctx
/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer noSite.ctx
/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer oneCall.ctx
/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer pay.ctx
/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer twice.ctx
/-- info: proved; axioms: [propext] -/
#guard_msgs in #i28_answer linked.ctx
/--
info: rejected: the site read at [0] has the type KicsLean.TypeCode.bool
-/
#guard_msgs in #i28_answer flag.ctx
/--
info: rejected: the site read at [1, 0] has the type KicsLean.TypeCode.bool
-/
#guard_msgs in #i28_answer below.ctx
/--
info: rejected: the site read at [0] has the type KicsLean.TypeCode.nat.prod KicsLean.TypeCode.nat
-/
#guard_msgs in #i28_answer pair.ctx

/-! ### The production proof on the same contexts

It refuses a recursive table, for which no number of splits is enough, in the words that it has for a Boolean root. -/

/-- What `emitNatOnly` says. Nothing stays declared. -/
def production (q : Name) : CommandElabM MessageData := do
  try
    dryRun <| liftTermElabM <| Cleap.Meta.PairGen.emitNatOnly q
    return m!"proved"
  catch e => return m!"refused: {e.toMessageData}"

/--
info: proved
-/
#guard_msgs in run_cmd logInfo (← production `Cleap.Tests.I28NatOnly.oneCall)
/--
info: refused: #logic_pairing: the typing context `Cleap.Tests.I28NatOnly.pay.ctx` is not number-only: outside V4's fragment
-/
#guard_msgs in run_cmd logInfo (← production `Cleap.Tests.I28NatOnly.pay)
/--
info: refused: #logic_pairing: the typing context `Cleap.Tests.I28NatOnly.flag.ctx` is not number-only: outside V4's fragment
-/
#guard_msgs in run_cmd logInfo (← production `Cleap.Tests.I28NatOnly.flag)

/-! ## Tables by hand

They have shapes that the lifter's tables may have, and shapes that they don't. -/

/-- A context as the lifter writes it. -/
abbrev ctxOf (T : Table) : TypingCtx := fun p => T p.reverse

def emptyR : Table := fun _ => none
def empty : TypingCtx := fun p => emptyR p.reverse
/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer empty

/-- Gaps between the sites. -/
def sparseR : Table
  | [2] => some (.data .nat)
  | [40] => some .branch
  | 90 :: r => sparseR r
  | _ => none
def sparse : TypingCtx := fun p => sparseR p.reverse
/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer sparse

/-- Two rows with one number. The first counts, so the Boolean is at no path. -/
def firstNatR : Table := fun p =>
  match p with
  | [1] => some (.data .nat)
  | _ => match p with
    | [1] => some (.data .bool)
    | _ => none
def firstNat : TypingCtx := fun p => firstNatR p.reverse
/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer firstNat

def twoRowsR : Table
  | 1 :: r => coin.ctxR r
  | 2 :: r => coin.ctxR r
  | _ => none
def twoRows : TypingCtx := fun p => twoRowsR p.reverse
/--
info: proved; axioms: [propext]
-/
#guard_msgs in #i28_answer twoRows

/-- The direction of a path: site 1, and in it site 0. The context has the Boolean at the reversed path. -/
def innerR : Table
  | [0] => some (.data .bool)
  | _ => none
def outerR : Table
  | [0] => some (.data .nat)
  | 1 :: r => innerR r
  | _ => none
def nested : TypingCtx := fun p => outerR p.reverse
/--
info: rejected: the site read at [1, 0] has the type KicsLean.TypeCode.bool
-/
#guard_msgs in #i28_answer nested
example : nested [0, 1] = some (.data .bool) ∧ nested [1, 0] = none := ⟨rfl, rfl⟩

/-- A site at the empty path. -/
def atRootR : Table
  | [] => some (.data .bool)
  | _ => none
def atRoot : TypingCtx := fun p => atRootR p.reverse
/--
info: rejected: the site read at [] has the type KicsLean.TypeCode.bool
-/
#guard_msgs in #i28_answer atRoot

/-! ### Refused by name -/

/-- **A Boolean beyond the guessed bound**: site 4, and no number above 3 occurs. All rows below 4 are allowed. -/
def hiddenR : Table
  | [n + 1] => match n with
    | 3 => some (.data .bool)
    | _ => none
  | _ => none
def hidden : TypingCtx := fun p => hiddenR p.reverse
/--
info: uncovered: the table Cleap.Tests.I28NatOnly.hiddenR isn't shown to be empty at every number from 4 on
-/
#guard_msgs in #i28_answer hidden

/-- Every number has a site. The property holds, and the check says that it can't show it. -/
def everywhereR : Table
  | [_] => some (.data .nat)
  | _ => none
def everywhere : TypingCtx := fun p => everywhereR p.reverse
/--
info: uncovered: the table Cleap.Tests.I28NatOnly.everywhereR isn't shown to be empty at every number from 1 on
-/
#guard_msgs in #i28_answer everywhere
theorem everywhere_natOnly : Cleap.Bridge.PairComplete.NatOnly everywhere :=
  natOnly_of_all (R := everywhereR) fun
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl

/-- A site with a call below it. -/
def mixedR : Table
  | [0] => some (.data .nat)
  | 0 :: r => coin.ctxR r
  | _ => none
def mixed : TypingCtx := fun p => mixedR p.reverse
/--
info: uncovered: the table Cleap.Tests.I28NatOnly.mixedR at site 0, has a site of its own, and reads Cleap.Tests.I28NatOnly.coin.ctxR below it
-/
#guard_msgs in #i28_answer mixed

def deepR : Table
  | [0, 0] => some (.data .nat)
  | _ => none
def deep : TypingCtx := fun p => deepR p.reverse
/--
info: uncovered: the table Cleap.Tests.I28NatOnly.deepR at site 0, has below the site
  match 0 :: a :: r with
  | [0, 0] => some (KicsLean.Site.data KicsLean.TypeCode.nat)
  | x => none
-/
#guard_msgs in #i28_answer deep

def farR : Table
  | [1000000] => some .branch
  | _ => none
def far : TypingCtx := fun p => farR p.reverse
/--
info: uncovered: the table Cleap.Tests.I28NatOnly.farR has the number 1000000; at most 4096 rows are tried
-/
#guard_msgs in #i28_answer far

/-- The path isn't reversed. -/
def direct : TypingCtx := fun p => outerR p
/--
info: uncovered: the table Cleap.Tests.I28NatOnly.direct is not a table read at the reversed path
-/
#guard_msgs in #i28_answer direct

/-! ## A bound that is too small

The proof is written with each bound from 1 on, as if it were the guess. The kernel alone decides (`addDecl`): it
accepts the true bound and a greater one, and none below it. So the prefix of a table certifies nothing. -/

/-- The answers of the kernel for the bounds `1..top` of a table that calls only `coin`. -/
def boundsAccepted (ctx T : Name) (top : Nat) : MetaM (List Nat) := do
  let mut ok := []
  let coinRows := #[← readRow ``coin.ctxR 0]
  for B in [1:top + 1] do
    let rows ← (Array.range B).mapM (readRow T)
    let reads : List Read := [{ table := T, bound := B, rows }, { table := ``coin.ctxR, bound := 1, rows := coinRows }]
    let names := reads.map (mkConst ·.table)
    let pf := mkAppN (mkConst ``natOnly_of_closed) #[tablesTerm names, ← closedProof [] reads, mkConst T, ← memOf T names]
    let accepted ← withoutModifyingEnv <| withOptions (Elab.async.set · false) do
      try addDecl (.thmDecl { name := ctx ++ `bound, levelParams := [], type := statement ctx, value := pf }); pure true
      catch _ => pure false
    if accepted then ok := ok ++ [B]
  return ok

/-- `oneCall` has the sites 0 to 2. -/
def oneCallBounds : MetaM (List Nat) := boundsAccepted ``oneCall.ctx ``oneCall.ctxR 5
/--
info: [3, 4, 5]
-/
#guard_msgs in run_meta logInfo m!"{← oneCallBounds}"

/-- For the context with the hidden Boolean no bound is accepted: its true bound has the bad row. -/
def hiddenBounds : MetaM (List Nat) := boundsAccepted ``hidden ``hiddenR 7
/--
info: []
-/
#guard_msgs in run_meta logInfo m!"{← hiddenBounds}"

/-! ## A limit is not a rejection -/

/--
info: exhausted
-/
#guard_msgs in set_option maxHeartbeats 1 in #i28_answer twice.ctx

/-! ## A table with its own theorem -/

/-- The theorem of `pay.ctxR` is used for `twice`, and its table isn't read again. -/
def reuse : MetaM MessageData := do
  let some (ty, pf) ← proveTable ``pay.ctxR | throwError "pay.ctxR has no theorem"
  Cleap.Meta.PairGen.addGenTheorem `payOk ty pf
  let known := [(``pay.ctxR, mkConst `payOk)]
  -- Asked again for the same table, or for its context, the known theorem is the answer.
  let some (_, again) ← proveTable ``pay.ctxR known | throwError "pay.ctxR has no theorem the second time"
  unless again.isConstOf `payOk do throwError "pay.ctxR is proved again"
  let .proved _ ← answer ``pay.ctx `payCtxOk known | throwError "pay.ctx isn't proved from its table's theorem"
  let a ← answer ``twice.ctx `twiceOk known
  let some (.thmInfo t) := (← getEnv).find? `twiceOk | throwError "no theorem"
  let used := t.value.getUsedConstants.filter (·.getString! == "ctxR")
  addMessageContextFull m!"{a.message}; tables: {used}"
/--
info: proved; axioms: [propext]; tables: [Cleap.Tests.I28NatOnly.twice.ctxR,
 Cleap.Tests.I28NatOnly.coin.ctxR,
 Cleap.Tests.I28NatOnly.pay.ctxR]
-/
#guard_msgs in run_cmd logInfo (← dryRun (liftTermElabM reuse))

/-! ## Pins -/

/--
info: 'Cleap.Bridge.I28.natOnly_of_closed' does not depend on any axioms
-/
#guard_msgs in #print axioms natOnly_of_closed
/--
info: 'Cleap.Bridge.I28.not_natOnly_reverse' depends on axioms: [propext]
-/
#guard_msgs in #print axioms not_natOnly_reverse
/--
info: 'Cleap.Bridge.I28.table_of_rows' depends on axioms: [propext]
-/
#guard_msgs in #print axioms table_of_rows
/--
info: 'Cleap.Bridge.I28.flat_not_natOnly' does not depend on any axioms
-/
#guard_msgs in #print axioms flat_not_natOnly

end Cleap.Tests.I28NatOnly
