import Cleap.Bridge.AuditAllImports

/-!
Step I28 (doc/TASK-LEAN-PARALLEL-478.md): the production proof of `NatOnly q.ctx` and the trial's, on the same
statement, each added by the same `addGenTheorem`. Run by `scripts/i28/measure.py`, one process for a case, or by hand after
`lake build` and `lake test`:

    I28_CASE="sites 16" lake -q lean scripts/i28/measure.lean

Cases (each defined by `@[logic] def`, so the tables are the lifter's):

* `sites k`: `let x := free; x <|> (0 <|> (1 <|> ...))`, `k` choices and one unknown, no call.
* `calls k`: `k` calls of one definition with a choice.
* `chain k`: a definition that calls one that calls ..., `k` deep, each with a choice.
* `library`: every context `q.ctx` in the library and its tests. `new` marks a context without a
  theorem `q.natOnly`. A splitter is private to the module that derives it, so the old proof derives all of them again.

A line is `case <tab> side <tab> what <tab> value`. Sides: `old`, `trial`. Times are in nanoseconds, heartbeats in Lean's
own unit (a limit of 200000 is 200000000 of them). An outcome is `proved`, `rejected`, `refused` (the old one's word for all
it can't prove), `uncovered` or `exhausted`.
-/

open Lean Meta Elab Command Term
open Cleap.Meta.Atomic (dryRun)
open Cleap.Meta.PairGen (ctxTables addGenTheorem)
open Cleap.Bridge.I28
open Cleap.Tests.I28NatOnly (isLimit)

namespace Cleap.I28.Measure

/-- **The proof that `Cleap.Meta.PairGen.emitNatOnly` makes**: a copy of its text without the addition, since the
function gives no term back. `library` compares its result with each registered theorem. -/
def oldProof (q : Name) : TermElabM Expr := do
  let tables ← ctxTables (q ++ `ctxR) #[]
  let ids : Array Ident := (#[q ++ `ctx] ++ tables).map mkCIdent
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  let stx ← `(by
      intro p s h
      simp only [$lemmas,*] at h
      repeat' (first | (cases h; done) | (cases h; rfl) | split at h))
  let pf ← Elab.Term.withoutErrToSorry do
    let e ← Elab.Term.elabTermEnsuringType stx (statement (q ++ `ctx))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  -- A goal that is left over is logged, and closed by `sorry`.
  if pf.hasMVar || pf.hasSyntheticSorry then throwError "not number-only"
  return pf

/-- Nodes as a tree, each distinct subterm visited once. -/
partial def treeSize (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => pure ((← treeSize f) + (← treeSize a) + 1)
    | .lam _ t b _ | .forallE _ t b _ => pure ((← treeSize t) + (← treeSize b) + 1)
    | .letE _ t v b _ => pure ((← treeSize t) + (← treeSize v) + (← treeSize b) + 1)
    | .mdata _ e => treeSize e
    | .proj _ _ e => pure ((← treeSize e) + 1)
    | _ => pure 1
  modify (·.insert e n)
  return n

/-- What one attempt gives. -/
structure Run where
  outcome : String
  numbers : Array (String × Nat) := #[]
  proof? : Option Expr := none

def timed {α : Type} (x : TermElabM α) : TermElabM (α × Nat × Nat) := do
  let t ← IO.monoNanosNow
  let h ← IO.getNumHeartbeats
  let a ← x
  return (a, (← IO.monoNanosNow) - t, (← IO.getNumHeartbeats) - h)

/-- How many constants were added in this process. -/
def here (env : Environment) : Nat := env.constants.foldStage2 (fun n _ _ => n + 1) 0

/-- Makes a proof, adds it by the production function, and asks the kernel alone again. All constants that the attempt
adds beside the theorem are counted: the splitters of the old proof, for the most part. -/
def attempt (q : Name) (make : TermElabM (Expr ⊕ String)) : TermElabM Run := do
  let start ← IO.monoNanosNow
  let beats ← IO.getNumHeartbeats
  let spent : TermElabM (Array (String × Nat)) := do
    return #[("all.ns", (← IO.monoNanosNow) - start), ("all.heartbeats", (← IO.getNumHeartbeats) - beats)]
  tryCatchRuntimeEx
    (withOptions (Elab.async.set · false) do
      let before := here (← getEnv)
      let (made, t, h) ← timed make
      match made with
      | .inr what => return { outcome := what, numbers := #[("construct.ns", t), ("construct.heartbeats", h)] }
      | .inl pf =>
        let ty := statement (q ++ `ctx)
        let n := q ++ `i28
        let ((), t', h') ← timed (addGenTheorem n ty pf)
        let whole ← spent
        let added := here (← getEnv) - before - 1
        let env ← getEnv
        let t0 ← IO.monoNanosNow
        let .ok _ := env.addDeclCore 0 0 (.thmDecl { name := n ++ `k, levelParams := [], type := ty, value := pf }) none
          | throwError "the kernel refuses the proof"
        let kernel := (← IO.monoNanosNow) - t0
        let (tree, seen) := (treeSize pf).run {}
        let numbers := whole ++ #[("construct.ns", t), ("construct.heartbeats", h), ("register.ns", t'),
          ("register.heartbeats", h'), ("kernel.ns", kernel), ("proof.tree", tree), ("proof.distinct", seen.size),
          ("other.constants", added)]
        return { outcome := "proved", numbers, proof? := some pf })
    (fun e => do
      return { outcome := if ← isLimit e then "exhausted" else "refused", numbers := ← spent })

def old (q : Name) : TermElabM Run := attempt q (.inl <$> oldProof q)

def trial (q : Name) : TermElabM Run := attempt q do
  match ← examine (q ++ `ctx) with
  | .proved pf => return .inl pf
  | .rejected _ _ pf =>
    -- The proof of the negation is checked too, by the same function.
    addGenTheorem (q ++ `i28not) (mkNot (statement (q ++ `ctx))) pf
    return .inr "rejected"
  | .uncovered _ why => return .inr s!"uncovered: {why.takeWhile (· != '\n')}"

def emit (case side : String) (r : Run) : IO Unit := do
  IO.println s!"{case}\t{side}\toutcome\t{r.outcome}"
  for (what, n) in r.numbers do IO.println s!"{case}\t{side}\t{what}\t{n}"

/-! ## The families -/

def command (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .error e => throwError "{e}\n{src}"
  | .ok stx =>
    withScope (fun sc => { sc with opts := maxHeartbeats.set (maxRecDepth.set sc.opts 100000) 0 }) (elabCommand stx)
    if (← get).messages.hasErrors then throwError "{src}: not accepted"

def two : String := "@[logic] def two : Cleap.Std.N := Cleap.Std.N.zero <|> Cleap.Std.N.succ Cleap.Std.N.zero"

def sites (k : Nat) : CommandElabM Unit := do
  let rest := k.fold (fun i _ s => s!"({if i % 2 == 0 then "Cleap.Std.N.zero" else "Cleap.Std.N.succ Cleap.Std.N.zero"} <|> {s})")
    "Cleap.Std.N.zero"
  command s!"@[logic] def q : Cleap.Std.N := let x : Cleap.Std.N := free; x <|> {rest}"

def calls (k : Nat) : CommandElabM Unit := do
  command two
  let lets := k.fold (fun i _ s => s ++ s!"let y{i} := two; ") ""
  let body := k.fold (fun i _ s => if i == 0 then "y0" else s!"(y{i} <|> {s})") "Cleap.Std.N.zero"
  command s!"@[logic] def q : Cleap.Std.N := {lets}{body}"

def chain (k : Nat) : CommandElabM Unit := do
  command "@[logic] def c0 : Cleap.Std.N := Cleap.Std.N.zero <|> Cleap.Std.N.succ Cleap.Std.N.zero"
  for i in [1:k + 1] do
    command s!"@[logic] def {if i == k then "q" else s!"c{i}"} : Cleap.Std.N := let y := c{i - 1}; y <|> Cleap.Std.N.zero"

/-- Both proofs, `repeats` times each, every time from the same environment, with Lean's default limits. -/
def compare (case : String) (q : Name) (repeats : Nat) : CommandElabM Unit := do
  for _ in [0:repeats] do
    for (side, f) in [("old", old), ("trial", trial)] do
      emit case side (← dryRun (liftTermElabM (f q)))

/-- A term with the names of private constants as written: a splitter is private to the module that derived it. -/
def userNames (e : Expr) : Expr := e.replace fun
  | .const n us => (privateToUserName? n).map (.const · us)
  | _ => none

def library : CommandElabM Unit := do
  let env ← getEnv
  let ctxs := env.constants.fold (init := #[]) fun acc n c =>
    if c.type.isConstOf ``KicsLean.TypingCtx && c matches .defnInfo _ then
      match n with | .str q "ctx" => acc.push q | _ => acc
    else acc
  for q in ctxs.qsort (·.toString < ·.toString) do
    unless ← liftTermElabM (return (← tableOfCtx? (q ++ `ctx)).isSome) do
      IO.println s!"{q}\tboth\toutcome\tno table"
      continue
    let before? := match env.find? (q ++ `natOnly) with
      | some (.thmInfo t) => if t.type == statement (q ++ `ctx) then some t.value else none
      | _ => none
    if before?.isNone then IO.println s!"{q}\tboth\tnew\t1"
    let o ← dryRun (liftTermElabM (old q))
    emit q.toString "old" o
    if let (some a, some b) := (before?, o.proof?) then
      IO.println s!"{q}\told\tsame.as.registered\t{if userNames a == userNames b then 1 else 0}"
    emit q.toString "trial" (← dryRun (liftTermElabM (trial q)))

run_cmd do
  -- The option decides how the tables of the families are compiled, and the matchers that `split` makes.
  if (← getOptions).getBool `backward.match.sparseCases true then throwError "start this with `lake lean`: `lake env lean` ignores the options of lakefile.toml"
  let some case ← IO.getEnv "I28_CASE" | throwError "set I28_CASE, such as \"sites 16\""
  let repeats := ((← IO.getEnv "I28_REPEATS").bind String.toNat?).getD 1
  withScope (fun sc => { sc with currNamespace := .anonymous }) do
    match case.splitOn " " with
    | ["library"] => library
    | [family, k] =>
      let some k := k.toNat? | throwError "{case}: no size"
      match family with
      | "sites" => sites k
      | "calls" => calls k
      | "chain" => chain k
      | _ => throwError "{case}: no such family"
      compare case `q repeats
    | _ => throwError "{case}: no such case"

end Cleap.I28.Measure
