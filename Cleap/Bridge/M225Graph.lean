import Cleap.Bridge.M219Reply
import Cleap.Bridge.M225Lower

/-!
# Cleap.Bridge.M225Graph: the graph of a query with a `match` on a `Bool` unknown (step M225, an experiment)

doc/TASK-LEAN-AFTER-1702.md M225; doc/reports/REPORT-M225.md. `#logic_graph` refuses such a query, since the translation behind it has no `match` on a `Bool` (`#logic_pairing`). But the "no result" side needs less than that command proves: the public numbers, the query's body after
them, and their roots. `#m225_graph` is private. It writes these, and then `#logic_neg_table` and every request behind it work as they are:

```
#m225_graph shift public hours
#logic_neg_table shift rules [guardAtom, letFree, guardsClash, alternatives]
#logic_neg_find shift.reply (Request.value (shift.input 2) (.ofNat 4)) ⟨0, defaultSchedule, 2⟩
```

* `q.written` is the body as it was written, and `q.opened` says that it is the source's.
* **`q.body` has one alternative for each value of the unknown** (`draw`). The unknown is drawn once, where it is bound, and each `match` on it is the branch of that value. Then the unknown isn't used any more, and is left out (`M225Lower.drop`), since the table can't read a query with a name of type `Bool`. `q.cases`: it is that term, by computation.
* **`q.source`: a result is in the graph exactly where the source has it**, for both values of the unknown, at every input.
* With more than eight alternatives the body stays as it was written.

What is not written: the facts that `#logic_graph_sound` and `#logic_graph_covers` need about the compiled query. They go through the translation that refuses. No reply here is about the compiled query.
-/

namespace Cleap.Bridge.M225Graph

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.Graph (Sel OpenAt Fixed selGraph selGraph_iff_fixed)
open Cleap.Bridge.M219Split (split split_iff pick pick_iff free_bit)

/-! ## The graph is the source's -/

/-- **One draw**: a query behind a `Bool` unknown has a value exactly where it has it for `false` or for `true`, and there every `match` on the unknown is the branch of that value. -/
theorem outcomes {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.bit :: Γ) a} {v : Val a} :
    Derives ρ (.let_ .free body) v ↔ Derives (.cons .zero ρ) (pick .here false body) v ∨ Derives (.cons .one ρ) (pick .here true body) v := by
  rw [pick_iff (ρ := .cons .zero ρ) .here false body rfl, pick_iff (ρ := .cons .one ρ) .here true body rfl, free_bit, Derives.let_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    rcases Derives.choice_iff.mp hu with hu | hu
    · exact .inl (Derives.env_mono h (.cons (Derives.zero_iff.mp hu) fun _ _ => .refl _))
    · exact .inr (Derives.env_mono h (.cons (Derives.one_iff.mp hu) fun _ _ => .refl _))
  · rintro (h | h)
    · exact ⟨.zero, .choiceL .zero, h⟩
    · exact ⟨.one, .choiceR .one, h⟩

/-- **The query with a case for each value of its `Bool` unknowns**, and without the unknowns. -/
def draw {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := M225Lower.drop (split e)

/-- The same total values, in the same environment: both directions. -/
theorem draw_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) {ρ : Env Γ} {v : Val a} (hv : Total v) : Derives ρ (draw e) v ↔ Derives ρ e v := (M225Lower.drop_iff _).trans (split_iff e hv)

/-- **The graph is the source's**: `v` is a total result of the query with its public numbers fixed. -/
theorem graph_source {s : Sel} {a : Ty} {e : Tm [] a} {Q : Tm (Sel.ctx s []) a} (h : OpenAt s e Q) (u : Sel.PEnv s) (v : Val a) : selGraph s (draw Q) u v ↔ Total v ∧ Fixed s u .nil e v :=
  (show selGraph s (draw Q) u v ↔ selGraph s Q u v from and_congr_right fun hv => draw_iff Q hv).trans (selGraph_iff_fixed h u v)

/-! ## The command -/

open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG addGenDef addGenThm addGenClaim publicPositions allocRoot openSel pubsExpr PubBinder)
open Cleap.Bridge.GraphGenPair (writeRecord selectionRecord)

def cmd : Name := .mkSimple "#m225_graph"

/-- The names that it writes. -/
def names (q : Name) : List Name := [`pubs, `sel, `written, `opened, `body, `cases, `source, `graph, `pubsTyped, `pubsNodup].map (q ++ ·)

/-- **Which case each alternative is**: `alternative 1 of 2 is the query with long = false`. The names are those of the definition, and they are outside the proof. -/
def legend (names : List M219Reply.Unknowns) (origins : List (Nat × List (Option Bool))) : String :=
  let many := origins.any (·.1 != 0)
  "\n".intercalate <| origins.zipIdx.map fun ((w, bits), i) =>
    let bools := ((names[w]?.map (·.all)).getD []).filter (·.2) |>.map (·.1)
    -- Without a name for each value none is given.
    let named := if bools.length = bits.length then (NegFind.apart bools).zip bits else []
    let values := " and ".intercalate (named.filterMap fun (x, b) => b.map fun b => s!"{x} = {b}")
    s!"{NegFind.alternativeText i origins.length} is {if many then s!"alternative {w + 1} of the query" else "the query"}{if values.isEmpty then "" else s!" with {values}"}"

/-- **How the body is drawn.** Step M226's command for numbers is the same with another `draw`. `μ` is always `TermElabM`. It is a parameter so that the theorems which Lean makes for this type don't speak of `TermElabM`. -/
structure Way (μ : Type → Type) where
  cmd : Name
  /-- The function from the body as it was written to the body of the graph. -/
  draw : Name
  /-- From the body as it was written: how many alternatives the drawn one has, and which case each of them is. -/
  legend : Name → Expr → μ (Nat × String)
  /-- From the query, its source, and whether the body is the drawn one: what is said of the graph, and the proof. -/
  source : Name → Term → Bool → μ (Term × Term)

/-- **The graph of `q` with its public numbers `x y …`**, which are leading unknowns of the query. -/
def write (way : Way TermElabM) (q : Name) (xs : Array Name) : TermElabM MessageData := do
  let cmd := way.cmd
  for n in names q do if (← getEnv).contains n then refuseG cmd m!"`{n}` already exists"
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let pubs ← (← publicPositions q xs).mapM fun (x, j) => return { name := x, pos := j, root := ← allocRoot q j x : PubBinder }
  let pos := pubs.map (·.pos)
  let (Q, opened) ← openSel ((pos.getLast?.map (· + 1)).getD 0) src pos 0
  let written ← withTransparency .all <| reduce Q
  let nat := mkConst ``Ty.nat
  let tm := mkApp2 (mkConst ``Tm) (← mkListLit (mkConst ``Ty) (List.replicate pubs.length nat)) nat
  let c (n : Name) : Expr := mkConst (q ++ n)
  addGenDef cmd (q ++ `pubs) (mkConst ``Graph.NumSel) (← pubsExpr pubs)
  addGenDef cmd (q ++ `sel) (mkConst ``Sel) (mkApp (mkConst ``Graph.NumSel.sel) (c `pubs))
  addGenDef cmd (q ++ `written) tm written
  addGenThm cmd (q ++ `opened) (← mkAppM ``OpenAt #[c `sel, src, c `written]) opened
  let (count, legend) ← way.legend q (c `written)
  let split := count ≤ M178Find.maxWays
  let body ← if split then withTransparency .all <| reduce (← mkAppM way.draw #[c `written]) else pure written
  addGenDef cmd (q ++ `body) tm body
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  if split then
    addGenClaim cmd (q ++ `cases) (← `($(id `body) = $(mkCIdent way.draw) $(id `written))) (← `(rfl))
  let (stated, proof) ← way.source q (← Term.exprToSyntax src) split
  addGenClaim cmd (q ++ `source) stated proof
  addGenDef cmd (q ++ `graph) (← mkAppM ``KicsLean.Graph.Query #[mkApp (mkConst ``Val) nat]) (mkApp2 (mkConst ``Graph.queryN) (c `pubs) (c `body))
  addGenClaim cmd (q ++ `pubsTyped) (← `(∀ p ∈ Cleap.Bridge.Graph.NumSel.roots $(id `pubs), $(id `ctx) p = some (KicsLean.Site.data KicsLean.TypeCode.nat))) (← `(by decide))
  addGenClaim cmd (q ++ `pubsNodup) (← `((Cleap.Bridge.Graph.NumSel.roots $(id `pubs)).Nodup)) (← `(by decide))
  writeRecord q (selectionRecord q)
  Cleap.Bridge.GraphGenPair.recordRoute q .numbers
  return if split then m!"{q}: a graph with a case for each value\n{legend}"
    else m!"{q}: a graph of the query as it was written, since it has {count} alternatives and the search reads {M178Find.maxWays}"

/-- **`#m225_graph q public x y …`.** -/
def bools : Way TermElabM where
  cmd := cmd
  draw := ``draw
  legend q written := do
    let some origins ← NegFind.read? (List (Nat × List (Option Bool))) (← mkAppM ``M219Reply.origins #[written]) | refuseG cmd m!"the alternatives of `{q}` couldn't be read"
    let unknowns := ((Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q))).map M219Reply.unknowns).getD []
    return (origins.length, legend unknowns origins)
  source q src split := do
    let id (n : Name) : Ident := mkCIdent (q ++ n)
    let stated ← `(∀ u v, Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) u v ↔ Cleap.Source.Total v ∧ Cleap.Bridge.Graph.Fixed $(id `sel) u .nil $src v)
    return (stated, ← if split then `(fun u v => $(id `cases) ▸ Cleap.Bridge.M225Graph.graph_source $(id `opened) u v) else `(Cleap.Bridge.Graph.selGraph_iff_fixed $(id `opened)))

syntax (name := m225Graph) "#m225_graph " ident " public " ident+ : command

@[command_elab m225Graph] def elabGraph : Command.CommandElab := fun stx => Cleap.Meta.Atomic.atomically do
  logInfo (← Command.liftTermElabM do write bools (← Cleap.Meta.PairGen.queryOf stx[1]) (stx[3].getArgs.map (·.getId)))

end Cleap.Bridge.M225Graph
