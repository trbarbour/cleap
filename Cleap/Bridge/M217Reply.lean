import Cleap.Bridge.M217Quick
import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M217Reply: the replies of `#logic_neg_find` with another second reading (step M217, an experiment)

doc/TASK-LEAN-AFTER-1635.md M217; doc/reports/REPORT-M217.md. `How` says how the second reading is made: as in the command, with `M217Quick.each`, only where `M217Quick.could` says that it can help, or not at all. `problem`, `more`, `answer`, `request?`, `claim`, `change` and `replyText` are those of `NegFind` and `M198Seek`, word for word but for that.

`#m217_find` is private. It is the command with `M217Quick.each`, and no public command uses this.
-/

namespace Cleap.Bridge.M217Reply

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M144Stops (Watch First Stage within over after)
open Cleap.Bridge.M194Stops (look)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegTableGen (operandNames)
open Cleap.Bridge.M180Nearest (Refusal openAll)
open Cleap.Bridge.M198Gaps (Parts parts? parts_reading)
open Cleap.Bridge.NegFind hiding front problem more answer respond
open Cleap.Bridge.M198Seek hiding request? claim change replyText

/-- **How the second reading is made.** -/
inductive How where
  /-- As the command does. -/
  | slow
  /-- With `M217Quick.each`. -/
  | quick
  /-- The same, and only if an alternative that isn't read could be read then. -/
  | tested
  /-- No second reading. Only for measuring. -/
  | never
  deriving DecidableEq, Repr

def How.each : How → Name
  | .slow => ``M211Each.each
  | _ => ``M217Quick.each

def How.same : How → Name
  | .slow => ``M211Each.same_each
  | _ => ``M217Quick.same_each

def How.reading : How → Name
  | .slow => ``M211Each.each_reading
  | _ => ``M217Quick.each_reading

def How.move (how : How) (t : Target) : MetaM Target :=
  return { t with body := ← mkAppM how.each #[t.body], same := some (← mkAppM how.same #[← mkAppM ``NegTable.Inp.env #[t.input], t.body]) }

/-- What `M217Quick.could` says of each alternative. -/
def hopes {Γ : Source.Ctx} {a : Source.Ty} (e : Source.Tm Γ a) : List Bool := (M178Ways.ways e).map (M217Quick.could (Γ.map fun _ => some ()))

/-! ### The same, by compiled code

`M217Quick.could` is proved, and its evaluation by Lean's `whnf` costs more than it saves. So the command goes through the expression of the query itself. This program isn't proved. `hopes` says what it should say (`M217Tests`), and it decides only whether a second reading is tried. It says no only of the forms that it knows. -/

/-- A variable as its position. -/
def place? : Expr → Option Nat
  | .app f x => if f.getAppFn.isConstOf ``Source.Var.there then (· + 1) <$> place? x else if (Expr.app f x).getAppFn.isConstOf ``Source.Var.here then some 0 else none
  | _ => none

/-- Whether the name at the variable can be read. Yes where that isn't known. -/
def canRead (σ : List Bool) (x : Expr) : Bool := ((place? x).bind (σ[·]?)).getD true

/-- The names of an atom. -/
def operandsRead (σ : List Bool) : Expr → Bool
  | .app (.app f (.app _ x)) ts => if f.getAppFn.isConstOf ``List.cons then canRead σ x && operandsRead σ ts else true
  | _ => true

/-- `M163Plan.sum`. -/
def sumRead (σ : List Bool) : Expr → Bool
  | .app (.app (.app f e) z) s => match f.getAppFn.constName? with
    | some ``Source.Tm.recNat => (s.getAppFn.isConstOf ``Source.Tm.succ && s.appArg!.getAppFn.isConstOf ``Source.Tm.var && place? s.appArg!.appArg! == some 0) && sumRead σ e && sumRead σ z
    | some ``Source.Tm.caseNat | some ``Source.Tm.caseBit => false
    | some ``Source.Tm.let_ => sumRead (sumRead σ z :: σ) s
    | some ``Source.Tm.succ => sumRead σ s
    | some ``Source.Tm.var => canRead σ s
    | some ``Source.Tm.choice | some ``Source.Tm.guard | some ``Source.Tm.eq | some ``Source.Tm.pair => false
    | _ => true
  | .app f x => match f.getAppFn.constName? with
    | some ``Source.Tm.succ => sumRead σ x
    | some ``Source.Tm.var => canRead σ x
    | some ``Source.Tm.free | some ``Source.Tm.failed | some ``Source.Tm.fst | some ``Source.Tm.snd => false
    | _ => true
  | _ => true

/-- `M178Ways.ways` and `M217Quick.could` in one: what can be read of each alternative, in their order. -/
def waysRead (σ : List Bool) : Expr → List Bool
  | e@(.app (.app f x) y) => match f.getAppFn.constName? with
    | some ``Source.Tm.choice => waysRead σ x ++ waysRead σ y
    | some ``Source.Tm.let_ => (waysRead σ x).flatMap fun b => waysRead (b :: σ) y
    | some ``Source.Tm.guard =>
      let ok := if x.getAppFn.isConstOf ``Source.Tm.atom then operandsRead σ (x.getAppArgs.getD 2 x) else false
      (waysRead σ y).map (ok && ·)
    | some ``Source.Tm.free => [true]
    | _ => [sumRead σ e]
  | e => [if e.getAppFn.isConstOf ``Source.Tm.free then true else sumRead σ e]

/-- That of the query `body`, which is `q.negQuery.body`. Nothing where it has another form. -/
def written? (body : Expr) : MetaM (Option (List Bool)) := do
  let .app _ q := body | return none
  let some (.str q "negQuery") := q.getAppFn.constName? | return none
  let some c := (← getEnv).find? (q ++ `body) | return none
  return (Cleap.Meta.valueOrProof? c).map (waysRead [])

/-- Whether the second reading is made, where the first one leaves the `open_` alternatives. -/
def How.tries (how : How) (body : Expr) (open_ : Array Bool) : MetaM Bool := do
  match how with
  | .slow | .quick => return true
  | .never => return false
  | .tested =>
    let some hs ← written? body | return true
    if hs.length > open_.size then return true
    return (hs.toArray.zip open_).any fun (h, o) => h && o

/-- `NegFind.problem`. -/
def problem (how : How) (a : Asked) : MetaM (Except Why (NegFind.Task Meaning)) := do
  let t ← Target.of a
  let k ← t.known
  let some w ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  if let some w := w then if w matches .supplied | .listing | .input then return .error (.outside w)
  if a.isValue || w.isSome then
    match ← coefficients a t k with
    | .error (.outside .form) =>
      unless ← how.tries t.body (Array.replicate (M178Find.maxWays + 1) true) do return .error (.outside .form)
      return (← coefficients a (← how.move t) k).orElseLazy fun _ => .error (.outside .form)
    | p => return p
  let some (n, gs) ← read? (Nat × List Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
  return .ok (.plain ⟨k, t.body, ``numberOf, privateNames n (← operandNames a.type.getAppArgs), gs⟩ fun d => d.claim t k)

/-- `NegFind.more`. -/
def more (how : How) (a : Asked) (t : Target) (k : Known) (ws : List (Option M178Find.Way)) : MetaM (Option (M178Find.Question MetaM × List (Option M178Find.Way))) := do
  if t.same.isSome then return none
  unless ← how.tries t.body (ws.map Option.isNone).toArray do return none
  let t ← how.move t
  let .ok (m, ws') ← alternatives a t k | return none
  unless ws.length = ws'.length && (ws.zip ws').all (fun (w, w') => w.isNone || w'.isSome) && ws'.countP Option.isNone < ws.countP Option.isNone do return none
  return some (question t k m, ws')

/-- `NegFind.answer`. -/
def answer (how : How) (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM Reply := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) : ExceptT First MetaM α := throwThe First ⟨w, s, []⟩
  let (p, claim) ← match ← stage .request (problem how a) with
    | .ok (.plain p claim) => pure (p, claim)
    | .ok (.choice t k m ws) => return .choice (← M178Find.search watch (question t k m) lim ws (more how a t k ws))
    | .error w => ended .request w
  let (found, spent) ← stage .search do
    let r := look p.names.length p.rows lim ()
    return (r, ← over)
  -- What the search used up is noticed only here.
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .error s => ended .search (.searches s)
    | .ok (.no D) =>
      check (watch .check)
      let some m ← check (read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (Direct.no p.names p.rows m D)
    | .ok (.yes y) =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (Direct.yes p.names us r)
  match ← check do confirms? (← claim found) with
  | none => return .direct found
  | some w => ended .check w

/-- `M198Seek.request?`. -/
def request? (how : How) (a : Asked) (i : Nat) : MetaM (Option Request) := do
  let t ← Target.of a
  let k ← t.known
  let some value ← read? (Option Nat) k.value | throwError "{findCmd}: the requested value couldn't be read"
  let body ← match value with
    | some m => mkAppM ``M188Fixed.pin #[mkRawNatLit m, t.body]
    | none => pure t.body
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[body]) | throwError "{findCmd}: the query couldn't be read"
  if n > M178Find.maxWays then return none
  let some today ← read? (Option Nat) (← mkAppM ``M171Change.today? #[k.nums, mkRawNatLit i]) | throwError "{findCmd}: the inputs couldn't be read"
  let some today := today | return none
  let first ← readOpen k body i
  let second ← if first.all Option.isSome then pure first else if ← how.tries body (first.map Option.isNone).toArray then readOpen k (← mkAppM how.each #[body]) i else pure first
  let moved := second.countP Option.isNone < first.countP Option.isNone && (first.zip second).all fun (x, y) => x.isNone || y.isSome
  let rows := if moved then second else first
  if rows.all Option.isNone then return none
  return some ⟨t, k, value, body, moved, i, today, fun side => rows.map (·.map fun (n, gs) => ⟨n, gs, today, side⟩)⟩

/-- `M198Seek.claim`. -/
def claim (how : How) (r : Request) (side : Side) (s : Sought) (ps : Parts) : MetaM Claim := do
  let body ← if r.moved then mkAppM how.each #[r.body] else pure r.body
  let got ← mkAppM ``parts? #[r.known.nums, body, mkRawNatLit r.input, toExpr side, toExpr (s.parts.map (·.out)), toExpr s.plan]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Refusal, none, toExpr ps]
  return { statement := ← mkAppM ``Parts.Means #[← mkAppM ``NegTable.Inp.env #[r.target.input], r.body, mkRawNatLit r.input, toExpr side, toExpr ps]
           proof := ← mkAppM (if r.moved then how.reading else ``parts_reading) #[r.known.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- `M198Seek.change`. -/
def change (how : How) (a : Asked) (i : Nat) (lim : Limits) : MetaM (Option Changed) := do
  let some r ← request? how a i | return none
  let go (side : Side) : MetaM (Direction × List (List Asking)) := do
    let run : MetaM (Direction × List (List Asking)) := do
      let s ← seek (r.questions side) lim
      let asked := s.parts.map (·.asked)
      let ps := s.proposal
      if let some w ← confirms? (← claim how r side s ps) then return (.lost w, asked)
      return (.known ⟨ps, openOf side r.today ps (s.parts.map (·.why))⟩, asked)
    match ← (M144Stops.within (fun r => return Why.spent r) run).run with
    | .ok r => return r
    | .error w => return (.lost w, [])
  let (more, up) ← go .atLeast
  let (less, down) ← go .atMost
  return some ⟨r.today, (r.questions .atLeast).length, r.value, more, less, up, down⟩

/-- `M198Seek.replyText`. -/
def replyText (how : How) (a : Asked) (name : String) (i : Nat) (r : Reply) (lim : Limits) : MetaM String := do
  let line (shown : Bool) : MetaM String := return ((← change how a i lim).map (·.text name shown)).getD s!"{name}: how it has to change isn't read for this query"
  let said : MetaM String := match r with
    | .direct (.no ..) | .choice (.no _) | .choice (.excluded ..) => line true
    | .direct (.yes ..) | .choice (.yes ..) => return s!"{name}: no change is needed"
    | .table (.outside .supplied) .. | .table (.outside .listing) .. | .table (.outside .input) .. => return s!"{name}: how it has to change is only said where the fast search answers"
    | .table _ _ record => match excluded record with
      | some false => return s!"{name}: no change is needed"
      | x => line x.isSome
  return NegFind.Change.withLine r.text (← said)

/-- The reply, as `NegFind.respond` makes it. -/
def respond (how : How) (a : Asked) : MetaM M144Stops.Reply := do
  after (fun _ => pure ()) a (← withShare 4 (answer how (fun _ => pure ()) a commandLimits).run)

/-- **The whole reply**, with the line about an input if one is named. -/
def say (how : How) (a : Asked) (input : Option (String × Nat)) : MetaM String := do
  match ← respond how a, input with
  | .done r, some (name, i) => replyText how a name i r commandLimits
  | .done r, none => return r.text
  | .both f s, _ => return M144Stops.bothText f s

/-- `#m217_find` has the form of `#logic_neg_find`. -/
syntax (name := m217Find) "#m217_find " (atomic("(" &"changing" " := ") ident ") ")? term : command

@[command_elab m217Find] def elabFind : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask ⟨stx[2]⟩ findCmd
      let input ← match stx[1].getArgs with
        | #[_, _, _, x, _] => some <$> withRef x (return (x.getId.eraseMacroScopes.toString, ← Change.named a x.getId))
        | _ => pure none
      match ← respond .quick a, input with
      | .done r, some (name, i) => logInfo (← replyText .quick a name i r commandLimits)
      | r, _ => r.say findCmd

end Cleap.Bridge.M217Reply
