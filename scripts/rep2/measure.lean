import Cleap.Bridge.REP2Follows
import Cleap.Tests.GeneratedTrace

/-!
Measurements of `#logic_follows` (doc/TASK-REP2.md, item 5; results in doc/reports/REPORT-REP2.md). By hand,
after `lake build` and `lake test`, from the repository's root:

    lake env lean scripts/rep2/measure.lean

One line for each proof: the tree size and the number of distinct subterms of the proof, the median time of five
kernel checks of the finished theorem, and the time of the whole command (a single run). First the two baseline
clients, by hand (step REP1) and by the command. Then three families that this file writes as text and elaborates,
at growing size `k`:

* `right k`: `false <|> (true <|> (false <|> ...))`, `k` choices, one inside the other's second alternative;
* `full k`: a complete tree of choices of depth `k`, so `2 ^ k - 1` sites;
* `share k`: `let x1 := (false <|> true); let x2 := (x1 <|> x1); ...`, `k` sites and one body for each, used twice.
-/

open Lean Elab Command Cleap.Trace Cleap.Tests.TraceCount Cleap.Tests.GeneratedTrace

namespace Cleap.Rep2.Measure

/-- Nodes of `e` as a tree. A subterm that occurs twice counts twice, and is visited once. -/
partial def treeSize (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => return (← treeSize f) + (← treeSize a) + 1
    | .lam _ t b _ | .forallE _ t b _ => return (← treeSize t) + (← treeSize b) + 1
    | .letE _ t v b _ => return (← treeSize t) + (← treeSize v) + (← treeSize b) + 1
    | .mdata _ e => treeSize e
    | .proj _ _ e => return (← treeSize e) + 1
    | _ => pure 1
  modify (·.insert e n)
  return n

/-- Milliseconds, with one decimal. -/
def ms (ns : Nat) : String := s!"{ns / 1000000}.{ns / 100000 % 10} ms"

/-- The kernel's time on a finished theorem, checked again under another name: the median of five. -/
def kernelTime (n : Name) : CommandElabM Nat := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? n | throwError "{n} is no theorem"
  let mut times := #[]
  for i in [0:5] do
    let d := Declaration.thmDecl { t with name := .num n i }
    let start ← IO.monoNanosNow
    match env.addDeclCore 0 0 d none with
    | .ok _ => times := times.push ((← IO.monoNanosNow) - start)
    | .error e => throwError "the kernel refuses {n}: {e.toMessageData (← getOptions)}"
  return (times.qsort (· < ·))[2]!

def line (label : String) (n : Name) (whole : Option Nat) : CommandElabM Unit := do
  let some (.thmInfo t) := (← getEnv).find? n | throwError "{n} is no theorem"
  let (size, seen) := (treeSize t.value).run {}
  let time := match whole with | some t => s!", command {ms t}" | none => ""
  IO.println s!"{label}: proof {size} nodes, {seen.size} distinct; kernel {ms (← kernelTime n)}{time}"

/-- Elaborates one command given as text, and stops at its first error. -/
def run (src : String) : CommandElabM Nat := do
  let stx ← match Parser.runParserCategory (← getEnv) `command src with
    | .ok s => pure s
    | .error e => throwError "{e}\n{src}"
  let before ← modifyGet fun s => (s.messages, { s with messages := {} })
  let start ← IO.monoNanosNow
  withReader ({ · with suppressElabErrors := false }) (elabCommand stx)
  let time := (← IO.monoNanosNow) - start
  let now ← modifyGet fun s => (s.messages, { s with messages := before })
  for m in now.toList do
    if m.severity == .error then throwError "{← m.data.toString}\n{src}"
  return time

/-- A query and its term, both as text, compared by the command. -/
def pair (label q def_ term : String) : CommandElabM Unit := do
  let lift ← run s!"@[logic] def {q} : Bool := {def_}"
  discard <| run s!"def {q}T : Tm [] .bit := {term}"
  let t ← run s!"#logic_follows {q} against {q}T as follows"
  line s!"{label} (lift {ms lift})" ((← getCurrNamespace) ++ q.toName ++ `follows) (some t)

def bit (k : Nat) : String := if k % 2 == 0 then "false" else "true"

def right : Nat → Nat → String × String
  | 0, i => (bit i, s!"(.lit {bit i})")
  | k + 1, i => let (q, t) := right k (i + 1); (s!"({bit i} <|> {q})", s!"(.choice {i + 1} (.lit {bit i}) {t})")

/-- Sites from `i` on, and the next free one. -/
def full : Nat → Nat → String × String × Nat
  | 0, i => (bit i, s!"(.lit {bit i})", i)
  | k + 1, i =>
    let (q, t, j) := full k (i + 1)
    let (q', t', l) := full k j
    (s!"({q} <|> {q'})", s!"(.choice {i} {t} {t'})", l)

def share (k : Nat) : String × String := Id.run do
  let mut q := "let x1 := (false <|> true); "
  let mut t := "(.choice 1 (.lit false) (.lit true))"
  let mut close := ""
  for i in [2:k + 1] do
    q := q ++ s!"let x{i} := (x{i - 1} <|> x{i - 1}); "
    t := s!"{t} (.letS (.choice {i} (.var .here) (.var .here))"
    close := close ++ ")"
  return (q ++ s!"x{k}", s!".letS {t} (.var .here){close}")

run_cmd
  for (q, term, hand) in [("gShared", "p4", ``shared_follows), ("gTwo", "p5", ``two_follows)] do
    line s!"{q}, by hand" hand none
    let t ← run s!"#logic_follows {q} against {term} as follows"
    line s!"{q}, by the command" ((`Cleap.Tests.TraceCount).str q ++ `follows) (some t)
  for k in [1, 2, 4, 8, 16, 32] do
    let (q, t) := right k 0
    pair s!"right {k}" s!"right{k}" q t
  for k in [1, 2, 3, 4, 5, 6] do
    let (q, t, _) := full k 1
    pair s!"full {k}" s!"full{k}" q t
  for k in [1, 2, 4, 6, 8, 10, 12] do
    let (q, t) := share k
    pair s!"share {k}" s!"share{k}" q t

end Cleap.Rep2.Measure
