import Cleap.Bridge.I31Emit
import Cleap
import Cleap.Std.Bool

/-!
Step I31 (doc/TASK-LEAN-PARALLEL-501.md): where the kernel's time goes in the proofs that a context is flat. Run by `scripts/i31/measure.py`,
one process for each case, or by hand after `lake build`:

    I31_CASE="dense 32" I31_WARM=2 lake lean scripts/i31/measure.lean

The families: `dense k` has the sites 0 to k - 1 in order; `permuted k` the same sites in another order; `sparse k` has the sites 0, 4, 8 and so
on; `right k` is the generated query of step I24 with k choices nested to the right. The first three are tables of the generator's shape, whose
values take turns: a choice, a number, a Boolean.

Each line is `kind phase value`: `cold` (the first run in the process), `warm` (a repeat) or `size`. Times are in nanoseconds. Every run
declares the function anew, because Lean keeps a splitter that it has derived, and is undone.
-/

open Lean Meta Elab Command
open Cleap.Meta.Atomic (dryRun)
open Cleap.Bridge.I26Emit Cleap.Bridge.I31Emit

namespace Cleap.I31.Measure

/-! ## The families -/

def right : Nat → Nat → String
  | 0, i => if i % 2 == 0 then "false" else "true"
  | k + 1, i => s!"({if i % 2 == 0 then "false" else "true"} <|> {right k (i + 1)})"

/-- The numbers of the sites, in the order of the alternatives. -/
def numbers (family : String) (k : Nat) : Option (List Nat) :=
  match family with
  | "dense" => some (List.range k)
  -- 5 has no factor in common with a power of two, so every number occurs once.
  | "permuted" => some ((List.range k).map fun i => (5 * i + 3) % k)
  | "sparse" => some ((List.range k).map (4 * ·))
  | _ => none

def define (family : String) (k : Nat) : Option (List String) :=
  match numbers family k with
  | some ns =>
    let value (i : Nat) := ["KicsLean.Site.branch", "(KicsLean.Site.data .nat)", "(KicsLean.Site.data .bool)"][i % 3]!
    let alternatives := String.join (ns.zipIdx.map fun (n, i) => s!" | {n}, [] => some {value i}")
    some [s!"def q.ctxR : List Nat → Option KicsLean.Site := fun | [] => none | m :: rest => match m, rest with{alternatives} | _, _ => none",
      "def q.ctx : KicsLean.TypingCtx := fun p => q.ctxR (List.reverse p)"]
  | none => if family == "right" then some [s!"@[logic] def q : Bool := {right k 0}"] else none

/-! ## Tools, as in `scripts/i26/measure.lean` -/

def timed {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (x : m α) : m (α × Nat) := do
  let start ← IO.monoNanosNow
  let a ← x
  return (a, (← IO.monoNanosNow) - start)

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

def emit (kind phase : String) (value : Nat) : IO Unit := IO.println s!"{kind} {phase} {value}"

def run (src : String) : CommandElabM Unit := do
  let .ok stx := Parser.runParserCategory (← getEnv) `command src | throwError "no command: {src}"
  let before ← modifyGet fun s => (s.messages, { s with messages := {} })
  withReader ({ · with suppressElabErrors := false }) <|
    withScope (fun sc => { sc with opts := Cleap.Meta.cleap.typing.set sc.opts false }) (elabCommand stx)
  let now ← modifyGet fun s => (s.messages, { s with messages := before })
  for m in now.toList do
    if m.severity == .error then throwError "{← m.data.toString}"

/-- What the kernel does for one theorem, without a limit: nanoseconds, heartbeats, and how often it unfolds which definition. The
counting is a run of its own, so that it doesn't disturb the clock. -/
structure Work where
  time : Nat
  heartbeats : Nat
  unfolded : PHashMap Name Nat

def kernelWork (type proof : Expr) : CommandElabM Work := do
  let check (env : Environment) : CommandElabM Environment := do
    match env.addDeclCore 0 0 (.thmDecl { name := `i31.proof, levelParams := [], type, value := proof }) none with
    | .ok env => return env
    | .error e => throwError (e.toMessageData (← getOptions))
  let env ← getEnv
  let beats ← IO.getNumHeartbeats
  let (_, time) ← timed (check env)
  let heartbeats := (← IO.getNumHeartbeats) - beats
  let counted ← check (Kernel.resetDiag (Kernel.enableDiag env true))
  return { time, heartbeats, unfolded := (Kernel.getDiagnostics counted).unfoldCounter }

def Work.emit (w : Work) (kind phase : String) : IO Unit := do
  Measure.emit kind phase w.time
  Measure.emit "size" s!"{phase}.unfoldings" (w.unfolded.foldl (fun n _ k => n + k) 0)
  -- One for each test of a number against a site's.
  Measure.emit "size" s!"{phase}.tests" ((w.unfolded.find? ``Nat.decEq).getD 0)

/-! ## The proofs and their parts -/

/-- The premises of the theorem that `proof` applies, each with its statement: the arguments that are proofs. -/
def premises (proof : Expr) : MetaM (List (Name × Expr × Expr)) := do
  let mut type ← inferType proof.getAppFn
  let mut out := []
  for arg in proof.getAppArgs do
    let .forallE name d b _ := type | throwError "too many arguments"
    if ← isProp d then out := out ++ [(name, d, arg)]
    type := b.instantiate1 arg
  return out

/-- Reading and writing the proof, the kernel's work on it as a whole and on each premise, and the whole command that declares it. -/
def oneRoute (kind label : String) (read : MetaM Table) (write : Table → MetaM Expr) (command : CommandElabM (Option String)) :
    CommandElabM Unit := do
  let (t, reading) ← timed (liftTermElabM read)
  let (proof, writing) ← timed (liftTermElabM (write t))
  emit kind s!"{label}.read" reading
  emit kind s!"{label}.write" writing
  let type := mkApp (mkConst ``KicsLean.FlatCtx) (mkConst `q.ctx)
  let whole ← kernelWork type proof
  whole.emit kind s!"{label}.kernel"
  emit "beats" s!"{label}.kernel.heartbeats" whole.heartbeats
  let (tree, seen) := (treeSize proof).run {}
  emit "size" s!"{label}.proof.tree" tree
  emit "size" s!"{label}.proof.distinct" seen.size
  -- The list's proof has its premises about the function inside `Reads.mk`.
  let parts ← liftTermElabM do
    let ps ← premises proof
    return (← ps.mapM fun (n, d, p) => do if p.isAppOf ``Cleap.Bridge.I26Flat.Reads.mk then premises p else pure [(n, d, p)]).flatten
  for (name, type, proof) in parts do (← kernelWork type proof).emit kind s!"{label}.kernel.{name}"
  if label == "walk" then
    -- The walk itself, about the chain as it is written, without the comparison of the chain with the function.
    let some cons := (parts.find? (·.1 == `cons)).map (·.2.2) | throwError "no premise about the walk"
    (← kernelWork (← liftTermElabM do instantiateMVars (← inferType cons)) cons).emit kind "walk.kernel.chain-only"
  let before := (← getEnv).constants.map₂.foldl (fun n _ _ => n + 1) 0
  let (why, time) ← timed command
  if let some why := why then throwError "{label}: {why}"
  emit kind s!"{label}.command" time
  emit "size" s!"{label}.declarations" ((← getEnv).constants.map₂.foldl (fun n _ _ => n + 1) 0 - before)

/-- One reading of the function, by the kernel: at the first alternative, at the last, and past every site for an unknown number. The mean
of twenty. -/
def lookups (kind : String) : CommandElabM Unit := do
  let t ← liftTermElabM (readTable `q.ctxR)
  let env ← getEnv
  let (some first, some last) := (t.sites[0]?, t.sites.back?) | throwError "no sites"
  let lctx := (LocalContext.mkLocalDecl {} ⟨`k⟩ `k (mkConst ``Nat)).mkLocalDecl ⟨`r⟩ `r (mkApp (mkConst ``List [0]) (mkConst ``Nat))
  let cons (n r : Expr) := mkApp (mkConst `q.ctxR) (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) n r)
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
  let past ← liftTermElabM <| mkAppM ``HAdd.hAdd #[mkRawNatLit 0, mkRawNatLit t.bound]
  let past := past.replace fun e => if e == mkRawNatLit 0 then some (.fvar ⟨`k⟩) else none
  for (what, e) in [("first", cons (mkRawNatLit first.1) nil), ("last", cons (mkRawNatLit last.1) nil), ("past", cons past (.fvar ⟨`r⟩))] do
    let start ← IO.monoNanosNow
    for _ in [:20] do
      match Kernel.whnf env lctx e with
      | .ok v => unless v.isAppOf (if what == "past" then ``none else ``some) do throwError "{what}: {v}"
      | .error e => throwError (e.toMessageData (← getOptions))
    emit kind s!"lookup.{what}" (((← IO.monoNanosNow) - start) / 20)

run_cmd do
  let some case ← IO.getEnv "I31_CASE" | throwError "set I31_CASE to a family and a size, such as \"dense 32\""
  let warm := ((← IO.getEnv "I31_WARM").bind String.toNat?).getD 2
  let [family, k] := case.splitOn " " | throwError "{case}: a family and a size"
  let some commands := k.toNat?.bind (define family) | throwError "{case}: no such case"
  withScope (fun sc => { sc with currNamespace := .anonymous }) do
    for i in [:warm + 1] do
      let kind := if i == 0 then "cold" else "warm"
      let routes : List (CommandElabM Unit) := [
        oneRoute kind "walk" (return { sites := #[], bound := 0 }) (fun _ => proofByWalk `q.ctxR) (emitFlatByWalk `q),
        oneRoute kind "values" (readTable `q.ctxR) (fun t => return proofByValues `q.ctxR t.bound) (emitFlat .values `q),
        oneRoute kind "sites" (readTable `q.ctxR) (proofBySites `q.ctxR) (emitFlat .sites `q)]
      -- The routes take turns, and the first one changes from run to run.
      for route in routes.drop (i % 3) ++ routes.take (i % 3) do dryRun do
        for c in commands do run c
        route
      dryRun do
        for c in commands do run c
        lookups kind
      -- Production's proof, under Lean's own limit: it can fail.
      if i == 0 then dryRun do
        for c in commands do run c
        let (why, time) ← timed (emitFlat .cases `q)
        emit kind "cases.command" time
        emit "size" "cases.proved" (if why.isNone then 1 else 0)

end Cleap.I31.Measure
