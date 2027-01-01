import Cleap.Bridge.M219Split
import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M219Reply: questions about a query with a `match` on a `Bool` unknown (step M219, an experiment)

doc/TASK-LEAN-AFTER-1635.md M219; doc/reports/REPORT-M219.md. `#logic_neg_find` needs a query with a graph, and `#logic_graph` refuses one that has a `match` on a `Bool`. So nothing can be asked there. `#m219_find` is private. It reads the query's own source
term (`source%`), with the query's parameters as its inputs:

```
#m219_find shift 2            -- any result, where the first parameter is 2
#m219_find (changing := hours) shift 2 for 6
```

* **The query is read as it was written, then as step M211 does, and then with its cases** (`M219Split.split`). A later reading is taken only if it reads one more alternative and loses none. So an answer that an earlier one gives stays as it is.
* The search and the kernel's check are the command's. What the kernel checks speaks of the query as it was written (`M219Split.same_split`, `M219Split.Means`).
* There is no table behind it: what the search can't answer is "not read" or "undecided".
-/

namespace Cleap.Bridge.M219Reply

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M144Stops (First within)
open Cleap.Bridge.M194Stops (look)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.M180Nearest (Refusal openAll)
open Cleap.Bridge.M198Gaps (Parts parts? parts_reading)
open Cleap.Bridge.M178Find (Way maxWays)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M219Split (coins known cases split)
open Cleap.Bridge.NegFind hiding front problem more answer respond
open Cleap.Bridge.M198Seek hiding request? claim change replyText Request

/-! ## Which case an alternative is -/

/-- The `Bool` unknowns in front of a case, in their order: the value, or nothing for one that the query doesn't match on. -/
def bits : {Γ : Ctx} → {a : Ty} → Tm Γ a → List (Option Bool)
  | _, _, .let_ (a := .bit) .free body => none :: bits body
  | _, _, .let_ (a := .bit) .zero body => some false :: bits body
  | _, _, .let_ (a := .bit) .one body => some true :: bits body
  | _, _, .let_ e body => bits e ++ bits body
  | _, _, .guard _ e => bits e
  | _, _, _ => []

/-- **For each alternative of the split query** the one of the query that it is a case of, from 0, and its values. -/
def origins {Γ : Ctx} {a : Ty} (e : Tm Γ a) : List (Nat × List (Option Bool)) :=
  (M178Ways.ways e).zipIdx.flatMap fun (b, w) => (M178Ways.ways (coins b)).flatMap fun c => (M178Ways.ways (known c)).map fun _ => (w, bits c)

theorem origins_length {Γ : Ctx} {a : Ty} (e : Tm Γ a) : (origins e).length = ((M178Ways.ways e).flatMap cases).length := by
  unfold origins cases
  generalize M178Ways.ways e = bs
  generalize 0 = k
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih (k + 1)]
    congr 1
    dsimp only
    clear ih
    induction M178Ways.ways (coins b) with
    | nil => rfl
    | cons c cs ih => rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih, List.length_map]

/-! ## The request -/

/-- The three readings. -/
inductive How where
  | written
  | each
  | split
  deriving DecidableEq, Repr

def How.move (how : How) (body : Expr) : MetaM Expr := match how with
  | .written => pure body
  | .each => mkAppM ``M211Each.each #[body]
  | .split => mkAppM ``M219Split.split #[body]

def How.target (how : How) (t : Target) : MetaM Target := do
  let env ← mkAppM ``NegTable.Inp.env #[t.input]
  match how with
  | .written => return t
  | .each => return { t with body := ← how.move t.body, same := some (← mkAppM ``M211Each.same_each #[env, t.body]) }
  | .split => return { t with body := ← how.move t.body, same := some (← mkAppM ``M219Split.same_split #[env, t.body]) }

/-- The unknowns of an alternative in their order, with whether each is a `Bool`. -/
structure Unknowns where
  /-- Those of names too. -/
  all : List (Name × Bool)
  /-- Without those of names that the alternative doesn't mention. -/
  used : List (Name × Bool)
  /-- The outer variables that it mentions, as positions. -/
  outer : List Nat
  /-- Whether no unknown stands in another place, such as in a branch. -/
  whole : Bool

/-- **The unknowns of each alternative**, as `M178Find.usedUnknowns`. -/
def unknowns : Expr → List Unknowns
  | .mdata _ e => unknowns e
  | .lam _ _ e _ => unknowns e
  | .letE x ty val body _ =>
    let after := unknowns body
    if val.getAppFn.isConstOf ``Logic.free then
      let x := (x.eraseMacroScopes, ty.isConstOf ``Bool)
      after.map fun u => { u with all := x :: u.all, used := x :: u.used, outer := outer u.outer }
    else (unknowns val).flatMap fun v => after.map fun u =>
      if 0 ∈ u.outer then ⟨v.all ++ u.all, v.used ++ u.used, v.outer ++ outer u.outer, v.whole && u.whole⟩ else { u with all := v.all ++ u.all, outer := outer u.outer }
  | e@(.app (.app f l) (.lam _ _ r _)) =>
    if f.getAppFn.isConstOf ``Logic.choice then unknowns l ++ (unknowns r).map (fun u => { u with outer := outer u.outer }) else plain e
  | e@(.app f b) => if f.getAppFn.isConstOf ``Logic.ensure then (unknowns b).map (fun u => { u with outer := loose f ++ u.outer }) else plain e
  | e => plain e
where
  loose (e : Expr) : List Nat := (List.range e.looseBVarRange).filter e.hasLooseBVar
  outer (us : List Nat) : List Nat := (us.filter (0 < ·)).map (· - 1)
  plain (e : Expr) : List Unknowns := [⟨[], [], loose e, (e.find? (·.isConstOf ``Logic.free)).isNone⟩]

/-- What is asked. The names are those of the definition. -/
structure Query where
  target : Target
  known : Known
  value : Option Nat
  inputs : List (Name × Nat)
  /-- Of each alternative. -/
  names : List Unknowns
  origins : List (Nat × List (Option Bool))

/-- **The request**: the query's source, its parameters' numbers, and the requested value. -/
def Query.of (q : Name) (body : Expr) (ns : List Nat) (value : Option Nat) : MetaM Query := do
  let params ← forallTelescope (← getConstInfo (`LogicSkel ++ q)).type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
  unless params.size = ns.length do throwError "`{q}` has {params.size} parameters, and {ns.length} numbers are given"
  let some ctx := (← whnf (← inferType body)).getAppArgs[0]? | throwError "`{q}` isn't read"
  let nums := ns.toArray.map fun n => mkApp (mkConst ``Source.Val.ofNat) (mkRawNatLit n)
  -- The innermost variable is the last parameter.
  let input ← match nums with
    | #[v] => pure v
    | _ => nums.foldlM (fun ρ v => mkAppM ``Source.Env.cons #[v, ρ]) (mkConst ``Source.Env.nil)
  let input ← mkExpectedTypeHint input (← mkAppM ``NegTable.Inp #[ctx])
  let nat := mkConst ``Ty.nat
  let ask ← match value with
    | some m => mkAppOptM ``M33First.Ask.value #[nat, ← mkAppM ``Source.Val.ofNat #[mkRawNatLit m], ← mkAppM ``Source.Total.ofNat #[mkRawNatLit m]]
    | none => mkAppOptM ``M33First.Ask.any #[nat]
  let target : Target := { body, input, ask, supplied := mkConst ``false, listing := mkConst ``false }
  let some origins ← read? (List (Nat × List (Option Bool))) (← mkAppM ``M219Reply.origins #[body]) | throwError "the cases of `{q}` couldn't be read"
  let named := ((Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q))).map unknowns).getD []
  return { target, known := ← target.known, value, inputs := (params.toList.zip ns).reverse, names := named, origins }

/-- No answer and no type of one is needed, since there is no table. -/
def Query.asked (q : Query) : Asked := { answer := q.target.body, isValue := q.value.isSome, type := mkConst ``True, query := q.target.body, table := q.target.body, request := q.target.body }

/-- The name of each private number, innermost first, where the alternative has as many as the definition says. -/
def own (size : Nat) (names : List (Name × Bool)) (otherwise : List String) : List String :=
  let mine := (NegFind.apart (names.map (·.1))).zip (names.map (·.2)) |>.filterMap fun (x, bool) => if bool then none else some x
  if mine.length = size then mine.reverse else otherwise

/-- The definition's names for alternative `i` of a reading. -/
def Query.namesOf (q : Query) (how : How) (i : Nat) : List (Name × Bool) :=
  let w := if how = .split then (q.origins[i]?.map (·.1)).getD i else i
  ((q.names[w]?.filter (·.whole)).map (·.used)).getD []

/-! ## The readings -/

/-- A later reading is better if it reads one more alternative and loses none. `of i` is the place of its alternative `i` in the earlier reading. -/
def better (before after : List Bool) (of : Nat → Nat) : Bool :=
  (after.zipIdx.all fun (now, i) => now || !before.getD (of i) false) && after.zipIdx.any fun (now, i) => now && !before.getD (of i) false

/-- **How the query is read**, by what each reading reads of each alternative. -/
def choose (q : Query) (body : Expr) (reads : Expr → MetaM (List Bool)) : MetaM How := do
  let go (how : How) : MetaM (List Bool) := do reads (← how.move body)
  let written ← go .written
  if written.all id then return .written
  let each ← go .each
  let (how, best) := if better written each id then (How.each, each) else (.written, written)
  if best.all id || q.origins.length > maxWays then return how
  let split ← go .split
  return if better best split (fun i => (q.origins[i]?.map (·.1)).getD i) then .split else how

/-! ## The reply -/

/-- **The answer of the search**, checked by the kernel, or why there is none. -/
def answer (q : Query) : ExceptT First MetaM (Reply × How) := do
  let stage {α : Type} (s : M144Stops.Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) x
  let ended {α : Type} (s : M144Stops.Stage) (w : Why) : ExceptT First MetaM α := throwThe First ⟨w, s, []⟩
  let how ← stage .request <| choose q q.target.body fun body => do
    let rows ← if q.value.isSome then mkAppM ``M179Find.rows #[q.known.nums, body, q.known.value] else mkAppM ``M178Find.rows #[q.known.nums, body]
    let some rs ← read? (List (Option (Nat × List Con))) rows | throwError "the guards couldn't be read"
    return rs.map Option.isSome
  let t ← stage .request (how.target q.target)
  match ← stage .request (coefficients q.asked t q.known) with
  | .error w => ended .request w
  | .ok (.choice t k m ws) =>
    let ws := ws.zipIdx.map fun (w, i) => w.map fun w => { w with names := own w.names.length (q.namesOf how i) w.names }
    let question := m.elim (M178Find.anyResult t k) (M179Find.oneValue t k)
    return (.choice (← M178Find.search (fun _ => pure ()) question commandLimits ws (pure none)), how)
  | .ok (.plain p claim) =>
    let names := own p.names.length (q.namesOf how 0) p.names
    let found ← match look names.length p.rows commandLimits () with
      | .error s => ended .search (.searches s)
      | .ok (.no D) => pure (Direct.no names p.rows q.value D)
      | .ok (.yes y) =>
        let us := y.reverse
        let some (some r) ← stage .check do read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
        pure (Direct.yes names us r)
    match ← stage .check do confirms? (← claim found) with
    | none => return (.direct found, how)
    | some w => ended .check w

/-- What is asked about a changed input, as `M198Seek.Request`. -/
structure Request where
  body : Expr
  how : How
  input : Nat
  today : Nat
  questions : Side → List (Option Question)

def request? (q : Query) (i : Nat) : MetaM (Option Request) := do
  let body ← match q.value with
    | some m => mkAppM ``M188Fixed.pin #[mkRawNatLit m, q.target.body]
    | none => pure q.target.body
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[body]) | throwError "the query couldn't be read"
  if n > maxWays then return none
  let some (some today) ← read? (Option Nat) (← mkAppM ``M171Change.today? #[q.known.nums, mkRawNatLit i]) | return none
  let how ← choose q body fun body => return (← readOpen q.known body i).map Option.isSome
  let rows ← readOpen q.known (← how.move body) i
  if rows.all Option.isNone then return none
  return some ⟨body, how, i, today, fun side => rows.map (·.map fun (n, gs) => ⟨n, gs, today, side⟩)⟩

/-- **The statement for the kernel**, about the query as it was written. -/
def claim (q : Query) (r : Request) (side : Side) (s : Sought) (ps : Parts) : MetaM Claim := do
  let got ← mkAppM ``parts? #[q.known.nums, ← r.how.move r.body, mkRawNatLit r.input, toExpr side, toExpr (s.parts.map (·.out)), toExpr s.plan]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Refusal, none, toExpr ps]
  let (meaning, reading) := match r.how with
    | .written => (``Parts.Means, ``parts_reading)
    | .each => (``Parts.Means, ``M211Each.each_reading)
    | .split => (``M219Split.Means, ``M219Split.split_reading)
  let args := #[← mkAppM ``NegTable.Inp.env #[q.target.input], r.body, mkRawNatLit r.input, toExpr side]
  return { statement := ← mkAppM meaning (args.push (toExpr ps))
           proof := ← mkAppM reading #[q.known.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- `M198Seek.change`. -/
def change (q : Query) (i : Nat) : MetaM (Option (Changed × How)) := do
  let some r ← request? q i | return none
  let go (side : Side) : MetaM (Direction × List (List Asking)) := do
    let run : MetaM (Direction × List (List Asking)) := do
      let s ← seek (r.questions side) commandLimits
      let asked := s.parts.map (·.asked)
      let ps := s.proposal
      if let some w ← confirms? (← claim q r side s ps) then return (.lost w, asked)
      return (.known ⟨ps, openOf side r.today ps (s.parts.map (·.why))⟩, asked)
    match ← (within (fun r => return Why.spent r) run).run with
    | .ok r => return r
    | .error w => return (.lost w, [])
  let (more, up) ← go .atLeast
  let (less, down) ← go .atMost
  return some (⟨r.today, (r.questions .atLeast).length, q.value, more, less, up, down⟩, r.how)

/-- **Which alternative is which case**, where the query was split: `here alternative 1 of 2 is the query with long = false`. -/
def Query.legend (q : Query) : String :=
  let many := q.origins.any (·.1 != 0)
  "\n".intercalate <| q.origins.zipIdx.map fun ((w, bs), i) =>
    let all := (q.names[w]?.map (·.all)).getD []
    let bools := ((NegFind.apart (all.map (·.1))).zip (all.map (·.2))).filter (·.2) |>.map (·.1)
    -- Without a name for each value none is given.
    let named := if bools.length = bs.length then bools.zip bs else []
    let values := " and ".intercalate (named.filterMap fun (x, b) => b.map fun b => s!"{x} = {b}")
    s!"here {alternativeText i q.origins.length} is {if many then s!"alternative {w + 1} of the query" else "the query"}{if values.isEmpty then "" else s!" with {values}"}"

/-- **The whole reply.** -/
def say (q : Query) (changing : Option (String × Nat)) : MetaM String := do
  let (text, how, no) ← match ← (answer q).run with
    | .ok (r, how) => pure (r.text, some how, match r with | .direct (.yes ..) | .choice (.yes ..) => false | _ => true)
    | .error f => pure (s!"{f.why.before}undecided: {f.text}", none, true)
  let some (name, i) := changing | return if how = some .split then s!"{text}\n{q.legend}" else text
  unless no do return NegFind.Change.withLine text s!"{name}: no change is needed" ++ (if how = some .split then s!"\n{q.legend}" else "")
  let changed ← change q i
  let line := (changed.map (·.1.text name how.isSome)).getD s!"{name}: how it has to change isn't read for this query"
  let split := how = some .split || (changed.map (·.2)) = some .split
  return NegFind.Change.withLine text line ++ (if split then s!"\n{q.legend}" else "")

/-- `#m219_find (changing := x) q n … for m`: the query `q` with the numbers of its parameters, and the requested value if there is one. -/
syntax (name := m219Find) "#m219_find " (atomic("(" &"changing" " := ") ident ") ")? ident (ppSpace num)* (" for " num)? : command

/-- The request of the command. -/
def elabQuery (q : Ident) (ns : Array (TSyntax `num)) (value : Option (TSyntax `num)) : TermElabM Query := do
  let name := (← realizeGlobalConstNoOverload (mkIdentFrom q (q.getId ++ `L))).getPrefix
  let body ← Term.elabTerm (← `(source% $q)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  Query.of name (← instantiateMVars body) (ns.map (·.getNat)).toList (value.map (·.getNat))

@[command_elab m219Find] def elabFind : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let query ← elabQuery ⟨stx[2]⟩ (stx[3].getArgs.map (⟨·⟩)) (stx[4].getArgs[1]?.map (⟨·⟩))
      let changing ← match stx[1].getArgs with
        | #[_, _, _, x, _] =>
          let some i := query.inputs.findIdx? (·.1 == x.getId.eraseMacroScopes) | throwErrorAt x "the query has no parameter `{x.getId}`"
          pure (some (x.getId.toString, i))
        | _ => pure none
      logInfo (← say query changing)

end Cleap.Bridge.M219Reply
