import Cleap.Bridge.M226Graph
import Cleap.Bridge.M234Open

/-!
# Cleap.Bridge.M234Graph: the graph of a query whose `match` is on a sum with a part that may have no value (step M234, an experiment)

doc/TASK-LEAN-AFTER-1763.md M234; doc/reports/REPORT-M234.md. `#m234_graph` is private. It is `#m226_graph` with another body, `M234Open.split`:

```
#m234_graph lazy public hi n
#logic_neg_table lazy rules [guardAtom, letFree, guardsClash, alternatives]
#logic_neg_find lazy.replyAny (Request.any (lazy.input 1 1)) ⟨0, defaultSchedule, 2⟩
```

* **`q.source`: for total inputs a result is in the graph exactly where the source has it.** Every input of a request is a numeral, and so total.
* With more than eight alternatives the body stays as it was written. The message says nine then, since nobody goes on counting.
-/

namespace Cleap.Bridge.M234Graph

open Cleap.Source (Ctx Ty Tm Var Val Env Total)
open Cleap.Bridge.Graph (PEnvTotal Sel OpenAt Fixed selGraph selGraph_iff_fixed)
open Cleap.Bridge.M234Open (split split_iff cases)

/-- **The graph is the source's** where the public numbers are total. -/
theorem graph_source {s : Sel} {a : Ty} {e : Tm [] a} {Q : Tm (Sel.ctx s []) a} (h : OpenAt s e Q) {u : Sel.PEnv s} (hu : PEnvTotal s u) (v : Val a) : selGraph s (split Q) u v ↔ Total v ∧ Fixed s u .nil e v :=
  (show selGraph s (split Q) u v ↔ selGraph s Q u v from and_congr_right fun hv => split_iff Q (M226Graph.extend_total s hu fun _ x => by cases x) hv).trans (selGraph_iff_fixed h u v)

/-! ## The command -/

open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG)

def cmd : Name := .mkSimple "#m234_graph"

/-- How each case of the graph came about, or none if there are too many. -/
def codes {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Option (List (List (Nat × Nat))) := (cases e).map (·.map (·.path.map M226Cases.code))

/-- **`#m234_graph q public x y …`.** -/
def opened : M225Graph.Way TermElabM where
  cmd := cmd
  draw := ``split
  legend q written := do
    let some paths ← NegFind.read? (Option (List (List (Nat × Nat)))) (← mkAppM ``codes #[written]) | refuseG cmd m!"the alternatives of `{q}` couldn't be read"
    let some paths := paths | return (M178Find.maxWays + 1, "")
    let paths := paths.map (·.map M226Cases.decode)
    return (paths.length, "\n".intercalate (paths.zipIdx.map fun (p, i) => s!"{NegFind.alternativeText i paths.length}: {if p.isEmpty then "the query" else M226Cases.text p}"))
  source q src split := do
    let id (n : Name) : Ident := mkCIdent (q ++ n)
    let stated ← `(∀ u, Cleap.Bridge.Graph.PEnvTotal $(id `sel) u → ∀ v, Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) u v ↔ Cleap.Source.Total v ∧ Cleap.Bridge.Graph.Fixed $(id `sel) u .nil $src v)
    return (stated, ← if split then `(fun _ hu v => $(id `cases) ▸ Cleap.Bridge.M234Graph.graph_source $(id `opened) hu v) else `(fun u _ v => Cleap.Bridge.Graph.selGraph_iff_fixed $(id `opened) u v))

syntax (name := m234Graph) "#m234_graph " ident " public " ident+ : command

@[command_elab m234Graph] def elabGraph : Command.CommandElab := fun stx => Cleap.Meta.Atomic.atomically do
  logInfo (← Command.liftTermElabM do M225Graph.write opened (← Cleap.Meta.PairGen.queryOf stx[1]) (stx[3].getArgs.map (·.getId)))

end Cleap.Bridge.M234Graph
