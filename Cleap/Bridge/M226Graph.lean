import Cleap.Bridge.Binder
import Cleap.Bridge.M225Graph
import Cleap.Bridge.M226Number

/-!
# Cleap.Bridge.M226Graph: the graph of a query with a case for each number that it matches on (step M226, an experiment)

doc/TASK-LEAN-AFTER-1702.md M226; doc/reports/REPORT-M226.md. `#logic_graph` accepts a `match` on a number, but no reader of the "no result" proofs reads one. `#m226_graph` is private. It is step M225's command with another body:

```
#m226_graph games public seats
#logic_neg_table games rules [guardAtom, letFree, guardsClash, alternatives]
#logic_neg_find (changing := seats) games.reply (Request.value (games.input 4) (.ofNat 14)) ⟨0, defaultSchedule, 2⟩
```

* `q.body` is `M226Number.split` of the body as it was written: an alternative for 0 and one for a successor, with one predecessor for all matches on the number.
* **`q.source`: for total inputs a result is in the graph exactly where the source has it.** Every input of a request is a numeral, and so total.
* With more than eight alternatives the body stays as it was written.
-/

namespace Cleap.Bridge.M226Graph

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.Graph (PEnvTotal Sel OpenAt Fixed selGraph selGraph_iff_fixed)
open Cleap.Bridge.M226Number (Sure Step inputs split split_iff cases most name)

theorem extend_total : ∀ (s : Sel) {Γ : Ctx} {u : Sel.PEnv s} {ρ : Env Γ}, PEnvTotal s u → (inputs Γ).Holds ρ → (inputs (Sel.ctx s Γ)).Holds (Sel.extend s u ρ)
  | [], _, _, _, _, hρ => hρ
  | _ :: s, _, (_, _), _, ⟨h, hs⟩, hρ => extend_total s hs fun
    | _, .here, _ => h
    | _, .there x, h => hρ _ x h

/-- **The graph is the source's** where the public numbers are total. -/
theorem graph_source {s : Sel} {a : Ty} {e : Tm [] a} {Q : Tm (Sel.ctx s []) a} (h : OpenAt s e Q) {u : Sel.PEnv s} (hu : PEnvTotal s u) (v : Val a) : selGraph s (split Q) u v ↔ Total v ∧ Fixed s u .nil e v :=
  (show selGraph s (split Q) u v ↔ selGraph s Q u v from and_congr_right fun hv => split_iff Q (extend_total s hu fun _ x => by cases x) hv).trans (selGraph_iff_fixed h u v)

/-! ## The command -/

open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG)

def cmd : Name := .mkSimple "#m226_graph"

/-- As pairs of numbers, which the command reads back. -/
def codes (ps : List (List Step)) : List (List (Nat × Nat)) := ps.map (·.map fun | .way i n => (i, n) | .zero => (0, 0) | .succ => (1, 0))

def decode : Nat × Nat → Step
  | (0, 0) => .zero
  | (_, 0) => .succ
  | (i, n) => .way i n

/-- How each case of the graph came about. -/
def steps {Γ : Ctx} {a : Ty} (e : Tm Γ a) : List (List Step) := (cases (inputs Γ) most [] (name e)).map (·.1)

/-- The path in words. Its numbers are counted in the order in which they are taken, which is from the outside. -/
def text (p : List Step) : String := ", ".intercalate (go 1 p) where
  go : Nat → List Step → List String
    | _, [] => []
    | k, .way i n :: p => s!"alternative {i + 1} of {n}" :: go k p
    | k, .zero :: p => s!"number {k} is 0" :: go (k + 1) p
    | k, .succ :: p => s!"number {k} is a successor" :: go (k + 1) p

/-- **`#m226_graph q public x y …`.** -/
def numbers : M225Graph.Way TermElabM where
  cmd := cmd
  draw := ``split
  legend q written := do
    let some paths ← NegFind.read? (List (List (Nat × Nat))) (← mkAppM ``codes #[← mkAppM ``steps #[written]]) | refuseG cmd m!"the alternatives of `{q}` couldn't be read"
    let paths := paths.map (·.map decode)
    return (paths.length, "\n".intercalate (paths.zipIdx.map fun (p, i) => s!"{NegFind.alternativeText i paths.length}: {if p.isEmpty then "the query" else text p}"))
  source q src split := do
    let id (n : Name) : Ident := mkCIdent (q ++ n)
    let stated ← `(∀ u, Cleap.Bridge.Graph.PEnvTotal $(id `sel) u → ∀ v, Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) u v ↔ Cleap.Source.Total v ∧ Cleap.Bridge.Graph.Fixed $(id `sel) u .nil $src v)
    return (stated, ← if split then `(fun _ hu v => $(id `cases) ▸ Cleap.Bridge.M226Graph.graph_source $(id `opened) hu v) else `(fun u _ v => Cleap.Bridge.Graph.selGraph_iff_fixed $(id `opened) u v))

syntax (name := m226Graph) "#m226_graph " ident " public " ident+ : command

@[command_elab m226Graph] def elabGraph : Command.CommandElab := fun stx => Cleap.Meta.Atomic.atomically do
  logInfo (← Command.liftTermElabM do M225Graph.write numbers (← Cleap.Meta.PairGen.queryOf stx[1]) (stx[3].getArgs.map (·.getId)))

end Cleap.Bridge.M226Graph
