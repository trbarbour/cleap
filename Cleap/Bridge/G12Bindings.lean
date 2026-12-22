import Cleap.Bridge.G12Agree
import Cleap.Bridge.GraphGenPair
library_module bridge

/-!
# Cleap.Bridge.G12Bindings: the description of a query's private bindings, by request (step G12.3)

Metaprogram module. doc/TASK-G12.md Y5. `#logic_graph_bindings q`, after `#logic_graph q …`, emits

* `q.bindings : List Binding`: for each private leading binding, in order, its name in the source, its
  class, and for a choice its tree with the root of each decision. It is read off the lifted program
  `q.L` (`leadingClasses`), before the source term is reduced;
* `q.bindingsRead`: the open term `q.body` begins with those bindings, on those roots, typed so by
  `q.ctx` (`Realises`), and the roots are pairwise distinct.

The two routes prove it from what each of them reads: the joint route from the telescope of its readers
(`Tele.realises`), the number route from its source term, binding by binding. So a description that
differs from what a route reads is refused, on either route.
-/

namespace Cleap.Bridge.GraphBindings

open Lean Meta Elab
open Cleap.Bridge.GraphGen Cleap.Bridge.GraphGenPair
open Cleap.Bridge.Bindings (Shape BindKind Binding)
open Cleap.Meta.Messages (Report)

/-- The command's name in messages. -/
def bindingsCmd : Name := .mkSimple "#logic_graph_bindings"

/-- A root as a term. -/
def rootT (p : List Nat) : TermElabM Term := do
  let ks : Array Term := (p.map fun k => (⟨(Syntax.mkNumLit (toString k)).raw⟩ : Term)).toArray
  `(([$ks,*] : List Nat))

/-- A tree as a term. -/
def shapeT : Shape → TermElabM Term
  | .det => `(Shape.det)
  | .failed => `(Shape.failed)
  | .other => `(Shape.other)
  | .node p l r => do `(Shape.node $(← rootT p) $(← shapeT l) $(← shapeT r))

/-- A class as a term. -/
def kindT : BindKind → TermElabM Term
  | .free p => do `(BindKind.free $(← rootT p))
  | .det => `(BindKind.det)
  | .undef s => do `(BindKind.undef $(← shapeT s))
  | .choice s => do `(BindKind.choice $(← shapeT s))
  | .other => `(BindKind.other)

/-- The proof that the source term `e` is deterministic (`DetT`): a variable, a number, a successor, a
pair or `failed`; `none` for any other term. -/
def detProofF : Nat → Expr → TermElabM (Option Term)
  | 0, _ => return none
  | n + 1, e => do
    match ← viewTm? e with
    | some (``Cleap.Source.Tm.nzero, _) => return some (← `(Cleap.Bridge.DetBind.DetT.nzero))
    | some (``Cleap.Source.Tm.failed, _) => return some (← `(Cleap.Bridge.DetBind.DetT.failed))
    | some (``Cleap.Source.Tm.var, _) => return some (← `(Cleap.Bridge.DetBind.DetT.var _))
    | some (``Cleap.Source.Tm.succ, #[_, a]) =>
      let some h := ← detProofF n a | return none
      return some (← `(Cleap.Bridge.DetBind.DetT.succ $h))
    | some (``Cleap.Source.Tm.pair, #[_, _, _, a, b]) =>
      let some h := ← detProofF n a | return none
      let some h' := ← detProofF n b | return none
      return some (← `(Cleap.Bridge.DetBind.DetT.pair $h $h'))
    | _ => return none

/-- The number route's proof that a tree reads a source term (`Shape.Reads`). -/
def shapeProof (z : Name) : Shape → Expr → TermElabM Term
  | .other, _ => `(trivial)
  | .failed, _ => `(fun _ => Cleap.Bridge.GraphRead.undef_failed)
  | .det, e => do
    let some h := ← detProofF 100000 e
      | refuseG bindingsCmd m!"an alternative of `{z}` allocates nothing, but it is not a variable, a \
          number, a successor or a pair of these: no determinism proof is generated for it"
    `(⟨_, $h⟩)
  | .node _ l r, e => do
    let some (``Cleap.Source.Tm.choice, #[_, _, a, b]) ← viewTm? e
      | refuseG bindingsCmd m!"the lifted program decides `{z}` where the source term has no choice"
    `(⟨_, _, rfl, by decide, $(← shapeProof z l a), $(← shapeProof z r b)⟩)

/-- The number route's proof of `Realises` for the source term `e`, binding by binding. -/
def realisesProof : List LeadBinding → Expr → TermElabM Term
  | [], _ => `(trivial)
  | b :: bs, e => do
    let z := b.name.eraseMacroScopes
    let some (``Cleap.Source.Tm.let_, #[_, a, _, bnd, rest]) ← viewTm? e
      | refuseG bindingsCmd m!"the source term has no binding for `{z}`"
    let k ← match b.kind with
      | .free _ => do
        let c ← if ← isPairNatTy (← whnf a) then
            `(KicsLean.TypeCode.prod KicsLean.TypeCode.nat KicsLean.TypeCode.nat)
          else `(KicsLean.TypeCode.nat)
        `(⟨rfl, $c, by decide⟩)
      | .det => shapeProof z .det bnd
      | .undef s | .choice s => do `(⟨rfl, $(← shapeProof z s bnd)⟩)
      | .other => `(trivial)
    `(⟨_, _, _, rfl, $k, $(← realisesProof bs rest)⟩)

/-- A class, in a report. -/
def kindText : BindKind → String
  | .free p => s!"free, held at the root {p}"
  | .det => "deterministic"
  | .undef s => "always fails, read as the undefined value" ++
      if s.roots.isEmpty then "" else s!" (its decisions keep their roots {s.roots})"
  | .choice s => s!"a shared choice, decided at {s.roots}"
  | .other => "not described (it allocates in another way)"

/-- **`#logic_graph_bindings q`.** -/
def runBindings (q : Name) : TermElabM Report := do
  let bN := q ++ `bindings
  let rN := q ++ `bindingsRead
  for n in [bN, rN] do
    if (← getEnv).contains n then
      refuseG bindingsCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let some route ← routeOf? q
    | refuseG bindingsCmd m!"`{q}` has no graph: run `#logic_graph {q}` first"
  let pubPos : List Nat ← match route with
    | .numbers => do pure ((← readPubs q).map (·.pos))
    | .pair => pure [0]
    | .joint m _ => pure (List.range m)
  let bs := ((← leadingClasses q).toList.zipIdx.filter fun (_, j) => j ∉ pubPos).map (·.1)
  let items ← bs.mapM fun b => do
    `(Binding.mk $(Syntax.mkStrLit b.name.eraseMacroScopes.toString) $(← kindT b.kind))
  addGenDefT bindingsCmd bN (← `(List Binding)) (← `([$(items.toArray),*]))
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let (pf, how) ← match route with
    | .joint m _ => do
      let (_, _, privs, _) ← jointPieces bindingsCmd q m
      pure (← `(Cleap.Bridge.Graph.Tele.realises $(← teleTerm privs) (by decide) (ks := []) trivial),
        "from the telescope of its joint readers")
    | _ => do
      let some body := (← getConstInfo (q ++ `body)).value? | refuseG bindingsCmd m!"internal: no body"
      pure (← realisesProof bs body, "from its source term")
  let stmt ← `(Cleap.Bridge.Bindings.Realises $(id `ctx) (Cleap.Bridge.Bindings.kinds $(id `bindings))
      $(id `body) ∧
    (Cleap.Bridge.Bindings.roots (Cleap.Bridge.Bindings.kinds $(id `bindings))).Nodup)
  try addGenClaim bindingsCmd rN stmt (← `(⟨$pf, by decide⟩))
  catch e => refuseG bindingsCmd m!"the description of `{q}`'s bindings, read off the lifted program, is \
    not what its graph's route reads:{indentD e.toMessageData}"
  let lines := bs.map fun b => m!"\n  {b.name.eraseMacroScopes}: {kindText b.kind}"
  let body := m!"{bindingsCmd} {q}: {← declText bN}, {bs.length} private binding(s)\
    {MessageData.joinSep lines ""}\n{← declText rN}: the graph's route reads them so, proved {how}"
  return { short := body, long := m!"{body}\nadded: {[bN, rN]}" }

/-- `#logic_graph_bindings q`: the private bindings of `q`, described once, and the proof that the
graph's route reads them so. -/
syntax (name := logicGraphBindings) "#logic_graph_bindings " ident : command

@[command_elab logicGraphBindings]
def elabLogicGraphBindings : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (Cleap.Meta.PairGen.queryOf stx[1])
  atomically (runBindings q)

end Cleap.Bridge.GraphBindings
