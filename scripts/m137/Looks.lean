import Cleap.Bridge.M137Cheap
import Command
import Requests

/-!
# Whether the finder is asked, and its rows: as step LU2 reads them, and as `M137Cheap` does (step M137, private to this directory)

`m137_look ROUND "KEY" ANSWER` does both, and `M137Cheap.know`, in an order that turns with the round, for a request of the command. `m137_term ROUND "KEY" (alone, input, term, ask)` does it for a term that no command generated. Each stage has the command's limit of heartbeats for itself, and one that
passes it is `stopped`. A line has: the round, the key, the verdict as it is and the new one, whether both have the same rows, and microseconds to take the request apart (both ways need it), for the test as it is, the new test, the rows as they are, the new rows, and for the test and the rows together, as it is and new; then for both together by `know`, which reads the term once, and whether it was `read` or `stopped`. Every stage starts with empty caches. The rows are
read where the new test asks the finder, also if the test as it is stopped.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Source (Val Env Tm Ty Total)
open Cleap.Bridge.LeastPoint (Con)

namespace M137

/-- A number that isn't written as one. -/
def up : Nat → Val .nat
  | 0 => .nzero
  | n + 1 => .succ (up n)

/-- `lo ≤ a`, and `a` is the result, beside a pair that nothing reads. -/
def beside : Tm [.nat, .pair .nat .nat] .nat := .let_ .free (.guard (.atom .le [(1, .there .here), (-1, .here)] 0) (.var .here))
/-- The same with two numbers. -/
def above : Tm [.nat, .nat] .nat := .let_ .free (.guard (.atom .le [(1, .there .here), (-1, .here)] 0) (.var .here))
/-- A choice: outside the grammar. -/
def either : Tm [.nat, .nat] .nat := .choice (.var .here) (.var (.there .here))

/-- A stage: what it gave, or `none` if it passed the limits, and microseconds. **It starts with empty caches**: what another stage has reduced isn't there. -/
def stage {α : Type} (act : MetaM α) : MetaM (Option α × Nat) := do
  modifyCache fun _ => {}
  let t ← (IO.monoNanosNow : BaseIO Nat)
  let r ← tryCatchRuntimeEx (some <$> LU2.within 200000 act) fun _ => return none
  return (r, ((← (IO.monoNanosNow : BaseIO Nat)) - t) / 1000)

/-- Both ways, the first one first if `inOrder`. -/
def both {α β : Type} (inOrder : Bool) (old : MetaM α) (new : MetaM β) : MetaM (α × β) := do
  if inOrder then
    let x ← old
    return (x, ← new)
  let y ← new
  return (← old, y)

def report (round : Nat) (key : String) (t : LU2.Target) (apart : Nat) : MetaM Unit := do
  let s : M137Cheap.Target := { input := t.input, body := t.body, ask := t.ask, alone := t.alone }
  let old := stage do
    let e ← withTransparency .all (whnf (← s.eligible))
    unless e.isConstOf ``true || e.isConstOf ``false do throwError "not a truth value"
    return e.isConstOf ``true
  let new := stage (M137Cheap.look s)
  let know := stage (M137Cheap.know s)
  let early ← if round % 2 == 0 then some <$> know else pure none
  let whole (rows : MetaM Expr) : MetaM Unit := do let _ ← LU2.read (Nat × List Con) (← rows)
  let ((a, ta), (b, tb)) ← both (round % 2 == 0) old new
  let verdict := match b with | none => "stopped" | some (.asked _) => "asked" | some (.refused w) => (repr w).pretty.splitOn "." |>.getLast!
  if let (some a, some b) := (a, b) then unless a == (b matches M137Cheap.Seen.asked _) do throwError "{key}: two verdicts"
  let (c, tc) ← match early with | some x => pure x | none => know
  if let (some b, some c) := (b, c) then unless (b matches M137Cheap.Seen.asked _) == (c matches M137Cheap.Known.rows ..) do throwError "{key}: the term that was read has another verdict"
  let mut line := s!"LOOK\t{round}\t{key}\t{match a with | none => "stopped" | some true => "asked" | some false => "refused"}\t{verdict}"
  if let some (.asked ps) := b then
    let old := stage do LU2.read (Nat × List Con) (← mkAppM ``M137Cheap.plainRows #[← s.env, s.body, s.ask])
    let new := stage do LU2.read (Nat × List Con) (← M137Cheap.rowsOf s ps)
    let ((x, tx), (y, ty)) ← both (round % 2 == 0) old new
    if let (some y, some (.rows n gs)) := (y, c) then unless y == (n, gs) do throwError "{key}: other rows from the term that was read"
    if let (some x, some y) := (x, y) then unless x == y do throwError "{key}: other rows"
    line := line ++ s!"\t{if y.isNone then "new rows stopped" else if x.isNone then "stopped" else "same"}\t{apart}\t{ta}\t{tb}\t{tx}\t{ty}"
    -- As in a command: the rows after the test, with the caches that it leaves.
    let old := stage do
      let _ ← withTransparency .all (whnf (← s.eligible))
      whole do mkAppM ``M137Cheap.plainRows #[← s.env, s.body, s.ask]
    let new := stage do if let .asked ps ← M137Cheap.look s then whole (M137Cheap.rowsOf s ps)
    let ((_, tx), (_, ty)) ← both (round % 2 == 0) old new
    line := line ++ s!"\t{tx}\t{ty}"
  else line := line ++ s!"\t-\t{apart}\t{ta}\t{tb}\t0\t0\t{ta}\t{tb}"
  IO.println (line ++ s!"\t{tc}\t{if c.isNone then "stopped" else "read"}")

elab "m137_look " round:num key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  let a ← NegShow.ask e
  let (t, apart) ← stage (LU2.Target.of a)
  let some t := t | throwError "the request isn't taken apart"
  report round.getNat key.getString t apart

elab "m137_term " round:num key:str "(" alone:term ", " input:term ", " body:term ", " ask:term ")" : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
    let body ← Term.elabTermAndSynthesize body none
    let .app (.app _ Γ) a ← whnf (← inferType body) | throwError "no term"
    let input ← Term.elabTermEnsuringType input (← mkAppM ``NegTable.Inp #[Γ])
    Term.synthesizeSyntheticMVarsNoPostponing
    let t : LU2.Target := { alone := ← Term.elabTermAndSynthesize alone (mkConst ``Bool), input := ← instantiateMVars input, body
                            ask := ← Term.elabTermAndSynthesize ask (mkApp (mkConst ``M33First.Ask) a) }
    report round.getNat key.getString t 0

end M137
