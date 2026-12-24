import Cleap.Bridge.M12Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M14Client
import Cleap.Bridge.M19Client
import Cleap.Bridge.M19Confirm

/-!
# The measurement of step M19 (doc/TASK-LEAN-AFTER-476.md, M19)

The same requests, answered by replay of the search and by checking the certificate alone. `run.sh` says how to use it. The systems are
those of `scripts/m14` with the names there, copied from what `m14 gen` prints. The multipliers are found here, not copied.

One line for each request and statement, its fields separated by tabs, all times in microseconds:
`time NAME STATEMENT META-READ PROPOSE REGISTER KERNEL TREE-NODES SHARED-NODES`. The last four are of the lemma with the computation
and the theorem together. `REGISTER` is what `addGenTheorem` does before the kernel: `Meta.check` and the comparison of the statements.
-/

open Lean Meta Elab Command
open Cleap.Source (Ctx Ty Tm Var Env Rel)
open Cleap.Bridge.AbsCases (natCtx lets)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M14Find

namespace M19Measure

/-! ## A system as a query, as in `scripts/m14` -/

def unknown? : (n : Nat) → Nat → Option (Var (natCtx n []) .nat)
  | 0, _ => none
  | _ + 1, 0 => some .here
  | n + 1, j + 1 => (unknown? n j).map .there

def terms (n : Nat) (cs : List Int) : List (Int × Var (natCtx n []) .nat) :=
  (cs.zipIdx).filterMap fun (c, j) => if c == 0 then none else (unknown? n j).map (c, ·)

def query (n : Nat) (s : List (List Int × Int)) : Tm [] .nat :=
  lets n (s.foldr (fun (cs, k) e => .guard (.atom .le (terms n cs) k) e) (match unknown? n 0 with | some x => .var x | none => .failed))

/-- The table's search, then the elimination with the advised budget (step M14). -/
def searching : TableChecker libXV := afterTable (elimSharp Cleap.Bridge.M19Confirm.advised)

def table : Table libXV.Root := ⟨[.inl .guardAtom, .inl .letFree, .inr .guardsClash, .inl .freeN], by decide⟩

/-! ## The requests -/

/-- A request about every value: its name, the table, the environment, the term, and the reply of the present command, if there is one. -/
structure Case where
  name : String
  tbl : String := "M19Measure.table"
  ρ : String := ".nil"
  body : String
  reply? : Option String := none

def system (name : String) (n : Nat) (s : String) : Case := { name, body := s!"(M19Measure.query {n} {s})" }

def client (space q run : String) : Case :=
  let q' := s!"Cleap.Bridge.{space}.{q}"
  { name := q, tbl := s!"{q'}.negTable", ρ := s!"(Cleap.Bridge.NegTable.Inp.env {q'}.input)", body := s!"{q'}.negQuery.body",
    reply? := some s!"({q'}.replyAny (Cleap.Bridge.NegTable.Request.any {q'}.input) {run})" }

/-- Four systems that a sum refutes and two that no sum refutes; then queries of the library, the last one without a certificate. -/
def cases : List Case := [
  system "A:1813" 4 "[([1, -2, 0, -2], 5), ([-1, -1, 0, 1], 1), ([0, -1, -2, -3], -7), ([-1, 2, 1, 1], -4), ([1, -2, 2, 1], 4)]",
  system "E:7495" 3 "[([2, -1, -2], 0), ([1, -2, 2], 1), ([-2, 1, 2], -1), ([1, 2, -2], -1), ([-1, 1, -1], 2), ([0, 0, 1], 0)]",
  system "E:1362" 5 "[([1, -2, -2, 1, 0], 3), ([-1, 2, 0, 1, 1], 2), ([1, 1, 2, -1, -2], 2), ([-1, 2, 2, 0, -1], -2), ([1, 0, 1, -1, 0], -2)]",
  system "E:5951" 5 "[([1, -1, 0, -1, -2], 0), ([-1, -2, 2, -2, -1], -2), ([2, 1, 1, 2, 1], -3), ([-2, 1, 1, 0, 2], 2), ([-2, -1, 2, 0, -1], 0), ([-1, 2, 1, -1, 0], 1), ([-2, 2, 0, 1, -2], 3)]",
  system "A:64" 3 "[([2, -2, 2], 7), ([0, -2, -1], -3), ([0, -2, 1], 6), ([-1, 2, 2], -9)]",
  system "E:3786" 5 "[([1, 0, -2, -1, 2], 3), ([1, -1, 1, -2, 2], 2), ([-2, 0, -2, -1, 1], -3), ([1, 1, 0, -1, -2], 3), ([-1, -2, -1, -1, 2], -3), ([0, -1, -1, -2, 0], 3), ([-2, 0, 0, 2, 0], 3)]",
  client "M12Client" "gapSum" "Cleap.Bridge.M12Client.runS", client "M19Client" "equation" "Cleap.Bridge.M19Client.runE", client "M19Client" "summed" "Cleap.Bridge.M19Client.runS",
  client "M14Client" "both" "⟨0, Cleap.Bridge.defaultSchedule, 2⟩",
  client "M13Client" "round3" "Cleap.Bridge.M13Client.run3", client "M13Client" "control" "Cleap.Bridge.M13Client.runC"]

/-! ## The phases -/

def elab' (text : String) (type : Option Expr := none) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term text with
    | .ok s => pure s
    | .error e => throwError e
  Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType stx type
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

def timed {α : Type} (x : MetaM α) : MetaM (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← x
  let t1 ← IO.monoNanosNow
  return (a, (t1 - t0) / 1000)

/-- The time of a pure computation. The thunk is forced between the two readings of the clock, as in `scripts/m14`. -/
@[noinline] def timedPure {α : Type} (f : Unit → α) : MetaM (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← force f
  let t1 ← IO.monoNanosNow
  return (a, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

structure Cost where
  register : Nat := 0
  kernel : Nat := 0
  tree : Nat := 0
  shared : Nat := 0

def Cost.add (a b : Cost) : Cost := ⟨a.register + b.register, a.kernel + b.kernel, a.tree + b.tree, a.shared + b.shared⟩

/-- The kernel on one theorem, in this thread. An error is thrown here. -/
def kernel (n : Name) (type value : Expr) : MetaM Cost := do
  let (env, k) ← timed <| do
    ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name := n, levelParams := [], type, value }) none
  setEnv env
  return { kernel := k, tree := value.sizeWithoutSharing, shared := ← value.numObjs }

/-- A theorem as `addGenTheorem` adds it. -/
def register (n : Name) (type value : Expr) : MetaM Cost := do
  let (_, r) ← timed do
    Meta.check value
    unless ← isDefEq (← inferType value) type do throwError "{n}: not its statement"
  return { (← kernel n type value) with register := r }

def line (name what : String) (read propose : Nat) (c : Cost) : IO Unit :=
  IO.println s!"time\t{name}\t{what}\t{read}\t{propose}\t{c.register}\t{c.kernel}\t{c.tree}\t{c.shared}"

/-- `P` by `of_decide_eq_true (Eq.refl true)`, the kernel's part alone: how the present command confirms a status. -/
def decided (n : Name) (P : Expr) : MetaM Cost := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) P)
  kernel n P (mkApp3 (mkConst ``of_decide_eq_true) P inst (← mkEqRefl (mkConst ``Bool.true)))

/-- What the search returns, by evaluation outside the kernel. It is only what the kernel is asked to confirm. -/
unsafe def evaluatedImpl (e : Expr) : MetaM (Option libXV.Cert) := do evalExpr (Option libXV.Cert) (← inferType e) e
@[implemented_by evaluatedImpl] opaque evaluated (e : Expr) : MetaM (Option libXV.Cert)

def measure (i : Nat) (c : Case) : TermElabM Unit := do
  let name (s : String) : Name := .mkSimple s!"case{i}{s}"
  let request := s!"{c.tbl} {c.ρ} {c.body}"
  -- the finder on the rows, and how long the rows took to read
  let rowsE ← elab' s!"Cleap.Bridge.M19Cert.guardRows {c.ρ} {c.body}"
  let (rows?, read) ← timed (Cleap.Bridge.M19Confirm.readRows rowsE)
  let some (n, rows) := rows? | throwError "{c.name}: no rows"
  let (vector?, propose) ← timedPure fun _ => (answer (elimSharp Cleap.Bridge.M19Confirm.advised) n rows).vector
  -- replay of the search, with the finder of step M14 behind the table. What to expect comes from evaluation; `#eval` can't run a
  -- generated query, so there the kernel is asked first
  let found ← elab' s!"M19Measure.searching.absent {request}"
  let known ← if c.reply?.isSome then ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} found) else do
    let t ← match ← evaluated found with
      | some x => `(some $(Cleap.Bridge.NegTableGen.certStx x))
      | none => `(none)
    let e ← Term.elabTermEnsuringType t (← inferType found)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let what := if known.isAppOf ``Option.none then "search: none"
    else if known.find? (·.isConstOf ``Cleap.Bridge.AbsCases.CertX.freeN) |>.isSome then "search: this sum" else "search: another certificate"
  line c.name what 0 0 (← decided (name "s") (← mkEq found known))
  -- the search of the one rule `freeN`, which is what REPORT-M14 section 4 times
  let one ← elab' s!"(Cleap.Bridge.AbsCases.findAtXS true (pairsThenSharp Cleap.Bridge.M19Confirm.advised) [] .freeN {c.ρ} {c.body}).isSome"
  let hit := toExpr vector?.isSome
  line c.name "search of freeN alone" 0 0 (← kernel (name "e") (← mkEq one hit) (← mkEqRefl hit))
  -- the present command: the status read by Meta, then the kernel
  if let some reply := c.reply? then
    let status ← elab' s!"{reply}.outcome.status"
    let (st, m) ← timed (Cleap.Bridge.NegTableGen.readAnyStatus status)
    let stx := match st with
      | some (.absent t) => some t
      | _ => none
    if let some t := stx then
      let stmt ← Term.elabTerm (← `($(← Term.exprToSyntax status) = .absent $(Cleap.Bridge.NegTableGen.certStx t))) none
      Term.synthesizeSyntheticMVarsNoPostponing
      line c.name "command: this status" m 0 (← decided (name "c") (← instantiateMVars stmt))
      let w ← Term.elabTerm (← `(Cleap.Bridge.M19Cert.Evidence.rule $(Cleap.Bridge.NegTableGen.certStx t))) none
      Term.synthesizeSyntheticMVarsNoPostponing
      let check ← mkEq (mkApp (← elab' s!"Cleap.Bridge.M19Cert.confirmAny {request}") (← instantiateMVars w)) (mkConst ``Bool.true)
      line c.name "the command's certificate, checked alone" 0 0 (← kernel (name "d") check (← mkEqRefl (mkConst ``Bool.true)))
    else line c.name "command: unanswered" m 0 {}
  -- the certificate alone, in two shapes
  match vector? with
  | none => IO.println s!"time\t{c.name}\tcertificate: none\t{read}\t{propose}\t-\t-\t-\t-"
  | some ls =>
    let w := s!"(.rule (.inl (.freeN {n} {ls})))"
    let type ← elab' s!"Cleap.Bridge.M19Cert.AbsentBy {request} {w}"
    let check ← elab' s!"Cleap.Bridge.M19Cert.confirmAny {request} {w} = true"
    let rfl' ← mkEqRefl (mkConst ``Bool.true)
    let lemma ← kernel (name "l") check rfl'
    let thm ← register (name "t") type (← mkAppM ``Cleap.Bridge.M19Cert.AbsentBy.of #[mkConst (name "l")])
    line c.name "certificate" read propose (lemma.add thm)
    line c.name "certificate, in one theorem" read propose
      (← register (name "o") type (← mkAppM ``Cleap.Bridge.M19Cert.AbsentBy.of #[mkExpectedPropHint rfl' check]))
    let raw ← elab' s!"Cleap.Bridge.M19Cert.confirmAny {request} (.rule (.inl (.freeN {n} {List.replicate ls.length (0 : Int)}))) = false"
    line c.name "certificate: refused" 0 0 (← kernel (name "f") raw (← mkEqRefl (mkConst ``Bool.false)))
    for t in [name "s", name "e", name "t", name "o"] do
      for ax in ← collectAxioms t do
        unless [``propext, ``Quot.sound].contains ax do throwError "{c.name}: {ax}"

/-- **One value**: `pinned` at 1, which the present command leaves open, and the sum with the value's equation. -/
def measureValue : TermElabM Unit := do
  let q := "Cleap.Bridge.M13Client.pinned"
  let status ← elab' s!"({q}.reply (Cleap.Bridge.NegTable.Request.value {q}.input (.ofNat 1)) Cleap.Bridge.M13Client.runP).outcome.status"
  let (_, m) ← timed (Cleap.Bridge.NegTableGen.readStatus status)
  line "pinned at 1" "command: unanswered" m 0 {}
  let request := s!"{q}.negTable {q}.input.env {q}.negQuery.body (.ofNat 1)"
  let (rows?, read) ← timed (Cleap.Bridge.M19Confirm.readRows (← elab' s!"Cleap.Bridge.M19Cert.valueRows {q}.input.env {q}.negQuery.body (.ofNat 1)"))
  let some (n, rows) := rows? | throwError "no rows"
  let (some ls, propose) ← timedPure (fun _ => (answer (elimSharp Cleap.Bridge.M19Confirm.advised) n rows).vector) | throwError "no sum"
  let lemma ← kernel `valueL (← elab' s!"Cleap.Bridge.M19Cert.confirm {request} (.sum {ls}) = true") (← mkEqRefl (mkConst ``Bool.true))
  let thm ← register `valueT (← elab' s!"Cleap.Bridge.M19Cert.ExcludedBy {request} (.sum {ls})")
    (← elab' s!"Cleap.Bridge.M19Cert.ExcludedBy.of valueL (Cleap.Source.Total.ofNat 1)")
  line "pinned at 1" "certificate" read propose (lemma.add thm)

/-- The cases that `M19_CASES` names, separated by commas, or all. -/
elab "measure_all" : command => do
  let wanted := (← IO.getEnv "M19_CASES").map (·.splitOn ",")
  liftTermElabM do
    for (c, i) in cases.zipIdx do
      if wanted.all (·.contains c.name) then measure i c
    if wanted.all (·.contains "pinned") then measureValue

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
measure_all

end M19Measure
