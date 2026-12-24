import Cleap.Bridge.REP6Follows

/-!
Measurements of `#logic_follows_match` (doc/TASK-LEAN-AFTER-451.md, REP6, item 4; results in
doc/reports/REPORT-REP6.md). By hand, after `lake build`, from the repository's root:

    lake env lean scripts/rep6/measure.lean

One line for each query: the time of the generator and of the whole command (single runs), and for the helper and the
theorem apart the tree size of the proof, its distinct subterms and the kernel's time (the median of five checks). The
queries are written as text, at growing size `k`:

* `match k`: `match` on `k` nested choices of pairs of bits, returning the second field;
* `open k`: the same pair, with `p.2` instead of the `match`, so with no helper;
* `share k`: `match` on `(x_k, x_k)`, where each `x_(i+1)` is `x_i <|> x_i`.
-/

open Lean Elab Command Cleap.Trace

namespace Cleap.Rep6.Measure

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

/-- Size and kernel time of a finished theorem, checked again under other names. -/
def account (n : Name) : CommandElabM String := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? n | return "none"
  let mut times := #[]
  for i in [0:5] do
    let start ← IO.monoNanosNow
    match env.addDeclCore 0 0 (.thmDecl { t with name := .num n i }) none with
    | .ok _ => times := times.push ((← IO.monoNanosNow) - start)
    | .error e => throwError "the kernel refuses {n}: {e.toMessageData (← getOptions)}"
  let (size, seen) := (treeSize t.value).run {}
  return s!"{size} nodes, {seen.size} distinct, kernel {ms (times.qsort (· < ·))[2]!}"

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

def compare (label q body term : String) : CommandElabM Unit := do
  let lift ← run s!"@[logic] def {q} : Bool := {body}"
  discard <| run s!"def {q}T : Tm [] .bit := {term}"
  let t ← run s!"#logic_follows_match {q} against {q}T as follows"
  let name := (← getCurrNamespace) ++ q.toName ++ `follows
  IO.println s!"{label}: generator {ms lift}, command {ms t}; helper {← account (name ++ `reads)}; \
    theorem {← account name}"

def bit (k : Nat) : String := if k % 2 == 0 then "false" else "true"

def pairs : Nat → Nat → String × String
  | 0, i => (s!"({bit i}, false)", s!"(.pair (.lit {bit i}) (.lit false))")
  | k + 1, i =>
    let (q, t) := pairs k (i + 1)
    (s!"(({bit i}, false) <|> {q})", s!"(.choice {i + 1} (.pair (.lit {bit i}) (.lit false)) {t})")

def share (k : Nat) : String × String := Id.run do
  let mut q := "let x1 := (false <|> true); "
  let mut t := "(.choice 1 (.lit false) (.lit true))"
  let mut close := ""
  for i in [2:k + 1] do
    q := q ++ s!"let x{i} := (x{i - 1} <|> x{i - 1}); "
    t := s!"{t} (.letS (.choice {i} (.var .here) (.var .here))"
    close := close ++ ")"
  return (q ++ s!"match (x{k}, x{k}) with | (_, b) => b", s!".letS {t} (.snd (.pair (.var .here) (.var .here))){close}")

run_cmd
  for k in [1, 2, 4, 8, 16] do
    let (q, t) := pairs k 0
    compare s!"match {k}" s!"match{k}" s!"match {q} with | (_, b) => b" s!".snd {t}"
    compare s!"open {k}" s!"open{k}" s!"let p := {q}; p.2" s!".snd {t}"
  for k in [1, 2, 4, 6, 8, 10] do
    let (q, t) := share k
    compare s!"share {k}" s!"share{k}" q t

end Cleap.Rep6.Measure
