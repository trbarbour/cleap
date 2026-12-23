import Cleap.Bridge.G13Fixed
library_module bridge

/-!
# Cleap.Bridge.G13Solve: a point of a readable graph, decided by its fields (step G13.2)

Metaprogram module. doc/TASK-G13.md Y4 to Y7, H2, T4. The right side of a readable graph at a given input
and result is a proposition built from `∃ y : Nat`, `∧`, `∨` and atoms. `solve` reads it as its **lines**:
one line for each way to take one side of every disjunction (a shared choice's alternatives, the body's
branches), with the atoms of that side. In a line an unknown is fixed by an equation, looked for first
among the result's fields, then in the shared choices, then in the conditions; it is `field - k` where the
field reads `y + k`. Then **every** atom of the line is checked at the numbers found, the guards and the
other fields included.

* A line whose atoms all hold is a member, with its unknowns.
* When in every line an atom fails, the point is excluded; each line names the atom that failed.
* An unknown that a line reads and no equation of the line fixes is a refusal, by name (Y7). So is one that
  no line reads at all. An unknown that this line doesn't read, and another does, can be any number here.

The answer carries its proof, which the kernel checks: `prove` for a member, `refute` for an excluded point.
-/

namespace Cleap.Bridge.Solve

open Lean Meta
open Cleap.Source (Val)
open Cleap.Bridge.Fixed

/-- What an atom of the graph says. -/
inductive Role where
  /-- The result's equation. -/
  | result
  /-- An alternative of the shared choice held by this unknown. -/
  | choice (z : Name)
  /-- A guard, or the condition of a branch. -/
  | cond
  deriving BEq, Inhabited

/-- A side of a disjunction. -/
inductive Side where
  | left
  | right
  deriving BEq, Inhabited

/-- An atom of a line, over the line's unknowns (free variables). -/
structure Atom where
  prop : Expr
  role : Role
  deriving Inhabited

/-- **A line**: the unknowns it is under, in binding order, the sides it takes, in the order of the walk,
and its atoms. -/
structure Line where
  ys : Array Expr := #[]
  sides : List Side := []
  atoms : Array Atom := #[]
  deriving Inhabited

/-- Test-only: the mutant of doc/TASK-G13.md T4, which takes the unknowns from the fields and doesn't check
the conditions. -/
register_option logic.graph.mutantUncheckedGuard : Bool := {
  defValue := false
  descr := "test-only (doc/TASK-G13.md T4): `#logic_graph_decide` takes an unknown from a field and \
    does not check the guards there" }

/-- Where a number comes from: an equation of the line. Texts are printed where the unknowns are in scope. -/
inductive Origin where
  /-- A field of the result, by its place (`1`, `2`, `1.2`, …; empty for a number result). -/
  | field (path : List Nat)
  /-- The shared choice held by this unknown. -/
  | choice (z : String)
  /-- An equation among the guards. -/
  | cond (p : String)
  deriving Inhabited, Repr

def Origin.text : Origin → String
  | .field [] => "the result"
  | .field [1] => "the first field"
  | .field [2] => "the second field"
  | .field p => s!"the field {".".intercalate (p.map toString)}"
  | .choice z => s!"the shared choice `{z}`"
  | .cond p => s!"the condition `{p}`"

/-- An unknown with its number, where a failure reads it. -/
structure At where
  y : String
  u : Nat
  source : Origin
  deriving Inhabited, Repr

def atText (used : List At) : String :=
  if used.isEmpty then "" else
    " at " ++ ", ".intercalate (used.map fun f => s!"{f.y} = {f.u} (from {f.source.text})")

/-- **Why a line has no member**, by type: a new reason is a new constructor. -/
inductive Reason where
  /-- The equation gives `n`, and the source's term there is at least a number above it. -/
  | tooSmall (what : Origin) (n : Nat) (y term : String)
  | notNumber (path : List Nat)
  | condition (p : String) (used : List At)
  | alternative (p : String) (z : Name) (used : List At)
  | otherField (path : List Nat) (known query : Nat) (used : List At)
  | otherResult (used : List At)
  deriving Inhabited, Repr

def Reason.text : Reason → String
  | .tooSmall w n y t => s!"{w.text} is {n}, and no number `{y}` gives it as `{t}`"
  | .notNumber p => s!"{(Origin.field p).text} is not a number"
  | .condition p us => s!"the condition `{p}` fails{atText us}"
  | .alternative p z us => s!"the alternative `{p}` of the shared choice `{z}` fails{atText us}"
  | .otherField p n m us => s!"{(Origin.field p).text} is {n}, and the query gives {m} there{atText us}"
  | .otherResult us => s!"the result is another{atText us}"

/-- The fuel of the walks over a proposition: far above the depth of any readable graph. A walk that runs
out of it throws, so that none passes by exhaustion (step E10's rule). -/
def depth : Nat := 100000

def tooDeep {α : Type} : MetaM α := throwError "internal: a readable graph too deep to decide"

/-- Whether a proposition bounds the unknown `z` by a choice: `z = A`, or a disjunction of these. -/
def isBound (z : Expr) : Expr → Bool
  | .app (.app (.const ``Or _) a) b => isBound z a && isBound z b
  | e => e.isAppOfArity ``Eq 3 && e.appFn!.appArg! == z

/-- The lines of `e`, with the unknowns opened as free variables; `k` receives both. `role` is what the
leaves of `e` are, and `last` whether `e` ends the conjunction (its last atom is the result's equation). -/
def withLinesF {α : Type} : Nat → (e : Expr) → (role : Role) → (last : Bool) →
    (k : List Line → MetaM α) → MetaM α
  | 0, _, _, _, _ => tooDeep
  | n + 1, e, role, last, k => do
    if e.isAppOfArity ``Exists 2 then
      let f := e.appArg!
      let .lam z ty body _ := f | k [{ atoms := #[⟨e, role⟩] }]
      withLocalDeclD z ty fun y => do
        let b := body.instantiate1 y
        let k (ls : List Line) := k (ls.map fun l => { l with ys := #[y] ++ l.ys })
        if b.isAppOfArity ``And 2 && isBound y b.appFn!.appArg! then
          withLinesF n b.appFn!.appArg! (.choice z.eraseMacroScopes) false fun ls =>
            withLinesF n b.appArg! role last fun rs => k (both ls rs)
        else withLinesF n b role last k
    else if e.isAppOfArity ``And 2 then
      withLinesF n e.appFn!.appArg! role false fun ls =>
        withLinesF n e.appArg! role last fun rs => k (both ls rs)
    else if e.isAppOfArity ``Or 2 then
      withLinesF n e.appFn!.appArg! role last fun ls =>
        withLinesF n e.appArg! role last fun rs =>
          k (ls.map (fun l => { l with sides := .left :: l.sides }) ++
            rs.map (fun l => { l with sides := .right :: l.sides }))
    else k [{ atoms := #[⟨e, if last then .result else role⟩] }]
where
  both (ls rs : List Line) : List Line :=
    ls.flatMap fun l => rs.map fun r => { ys := l.ys ++ r.ys, sides := l.sides ++ r.sides, atoms := l.atoms ++ r.atoms }

/-- `withLinesF` with fuel for any readable graph. -/
def withLines {α : Type} (e : Expr) (k : List Line → MetaM α) : MetaM α := withLinesF depth e .cond true k

/-- A field of the result: where it is (`1`, `2`, `1.2`, …; empty for a number result), the given value's
field, the source's number there, and the proof of their equation (`h : given = Val.ofNat t`, or
`given = t` on numbers). -/
structure Field where
  path : List Nat
  known : Expr
  term : Expr
  /-- Whether the equation is on numbers. -/
  onNat : Bool
  pf : Expr

/-- The fields of the equation `h : V = R` of a result, or of two numbers. -/
def fieldsOfF : Nat → (path : List Nat) → (ty V R h : Expr) → MetaM (List Field)
  | 0, _, _, _, _, _ => tooDeep
  | n + 1, path, ty, V, R, h => do
    if (← whnfR ty).isConstOf ``Nat then
      return [{ path, known := V, term := R, onNat := true, pf := h }]
    let R ← whnfR R
    match R.getAppFnArgs with
    | (``Val.ofNat, #[t]) => return [{ path, known := V, term := t, onNat := false, pf := h }]
    | (``Val.pair, #[a, b, x, y]) =>
      let l ← mkAppOptM ``fstV #[some a, some b]
      let r ← mkAppOptM ``sndV #[some a, some b]
      let hl ← mkAppM ``congrArg #[l, h]
      let hr ← mkAppM ``congrArg #[r, h]
      let left ← fieldsOfF n (path ++ [1]) (mkApp (mkConst ``Val) a) (mkApp l V) x hl
      return left ++ (← fieldsOfF n (path ++ [2]) (mkApp (mkConst ``Val) b) (mkApp r V) y hr)
    | _ => return []

/-- A closed number, evaluated. -/
def evalNat? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  let v ← withTransparency .all <| whnf e
  match v.nat? <|> v.rawNatLit? with
  | some n => return some n
  | none => evalNat (← instantiateMVars e)

/-- The number of a given field: `some none` for an undefined one. -/
def Field.num? (f : Field) : MetaM (Option (Option Nat)) := do
  if f.onNat then return (← evalNat? f.known).map some
  let v ← withTransparency .all <| whnf (← mkAppM ``numV? #[f.known])
  match v.getAppFnArgs with
  | (``Option.none, _) => return some none
  | (``Option.some, #[_, n]) => return (← evalNat? n).map some
  | _ => return none

/-- The numbers found for the unknowns of a line, each with the proof `y = u` from the line's
hypotheses, and where it comes from. -/
structure Found where
  y : Expr
  u : Nat
  pf : Expr
  source : Origin

/-- `e` with the numbers found put for their unknowns. -/
def substF (fs : Array Found) (e : Expr) : Expr :=
  e.replaceFVars (fs.map (·.y)) (fs.map fun f => mkNatLit f.u)

/-- `h : p` at the numbers found: the proof of `substF fs p`. -/
def transport (fs : Array Found) (p h : Expr) : MetaM Expr := do
  let mut p := p
  let mut h := h
  for f in fs do
    unless p.containsFVar f.y.fvarId! do continue
    let motive ← mkLambdaFVars #[f.y] p
    h ← mkAppM ``Eq.mp #[← mkAppM ``congrArg #[motive, f.pf], h]
    p := p.replaceFVar f.y (mkNatLit f.u)
  mkExpectedTypeHint h p

/-- What is wrong with a line, with the proof of `False` from its hypotheses. `about`: the term of an
equation that no number of its unknown satisfies (a field below its `k`, or an undefined one), so that the
unknown is settled: there is none. -/
structure Failure where
  why : Reason
  pf : Expr
  about : Option Expr := none

/-- A term on one line. -/
def oneLine (e : Expr) : MetaM String :=
  return (← ppExpr e).pretty (width := 10000)

/-- `False` from `h : p`, where the closed `p` is decided false. -/
def refuted (p h : Expr) : MetaM Expr := do
  return mkApp4 (mkConst ``absurd [.zero]) p (mkConst ``False) h (← mkDecideProof (mkNot p))

/-- One reading of the equation `n = t` (`n` the number given, `h` its proof) at the numbers found:
it fixes an unknown, it can't hold, or it says nothing yet. -/
inductive Reading where
  | fixes (f : Found)
  | fails (f : Failure)
  | nothing

/-- The equation `h : n = t`, where `t` is over the unknowns; `what` names it. -/
def readEq (fs : Array Found) (n : Nat) (t h : Expr) (what : Origin) : MetaM Reading := do
  let t' := substF fs t
  let nE := mkNatLit n
  -- `y`, `y + k` and `k + y` with one unknown left, whose coefficient is one.
  let form? : MetaM (Option (Expr × Nat × Bool)) := do
    if t'.isFVar then return some (t', 0, false)
    let (``HAdd.hAdd, #[_, _, _, _, a, b]) := t'.getAppFnArgs | return none
    if a.isFVar then return (← evalNat? b).map (a, ·, false)
    if b.isFVar then return (← evalNat? a).map (b, ·, true)
    return none
  let some (y, k, flip) ← form? | return .nothing
  unless ← isDefEq (← inferType y) (mkConst ``Nat) do return .nothing
  let h ← transport fs (← mkEq nE t) h
  -- `h : n = y + k`.
  let h ← if flip then mkAppM ``Eq.trans #[h, ← mkAppM ``Nat.add_comm #[mkNatLit k, y]] else pure h
  let h ← mkExpectedTypeHint h (← mkEq nE (← mkAppM ``HAdd.hAdd #[y, mkNatLit k]))
  if n < k then
    let pf ← refuted (← mkAppM ``LE.le #[mkNatLit k, nE]) (← mkAppM ``le_of_add #[h])
    return .fails { why := .tooSmall what n (← oneLine y) (← oneLine t'), pf, about := some t }
  let pf ← mkExpectedTypeHint (← mkAppM ``fix_add #[h]) (← mkEq y (mkNatLit (n - k)))
  return .fixes { y, u := n - k, pf, source := what }

/-- An atom with its hypothesis, and its fields when it is the result's equation. -/
structure Hyp where
  atom : Atom
  pf : Expr
  fields : List Field := []

/-- The first unknown that an equation of the line fixes beside those found, in the order of Y6; when there is
none, the equations that no number satisfies. -/
def fixOne (hs : Array Hyp) (fs : Array Found) : MetaM (Found ⊕ List Failure) := do
  let mut fails : List Failure := []
  let fresh (f : Found) : Bool := !fs.any (·.y == f.y)
  -- The fields of the result.
  for h in hs do
    for f in h.fields do
      match ← f.num? with
      | none => pure ()
      | some none =>
        fails := fails ++ [{
          why := .notNumber f.path
          pf := ← mkAppM ``no_num #[f.pf, ← mkEqRefl (← mkAppM ``numV? #[f.known])]
          about := some f.term }]
      | some (some n) =>
        let hn ← if f.onNat then pure f.pf
          else mkAppM ``num_of_eq #[f.pf, ← mkExpectedTypeHint
            (← mkEqRefl (← mkAppM ``numV? #[f.known]))
            (← mkEq (← mkAppM ``numV? #[f.known]) (← mkAppM ``Option.some #[mkNatLit n]))]
        match ← readEq fs n f.term hn (.field f.path) with
        | .fixes g => if fresh g then return .inl g
        | .fails e => fails := fails ++ [e]
        | .nothing => pure ()
  -- The shared choices, then the other equations.
  for role in [true, false] do
    for h in hs do
      if h.atom.role == .result || (h.atom.role matches .choice _) != role then continue
      let some (ty, a, b) := h.atom.prop.eq? | continue
      unless (← whnfR ty).isConstOf ``Nat do continue
      let what : Origin ← if role then pure (.choice (← oneLine a)) else pure (.cond (← oneLine h.atom.prop))
      for (n, t, sym) in [(a, b, false), (b, a, true)] do
        let some m ← evalNat? (substF fs n) | continue
        let hp ← if sym then mkAppM ``Eq.symm #[h.pf] else pure h.pf
        -- `n = t` at the numbers found on its closed side.
        let hp ← transport fs (← mkEq n t) hp
        let hp ← mkExpectedTypeHint hp (← mkEq (mkNatLit m) (substF fs t))
        match ← readEq fs m (substF fs t) hp what with
        | .fixes g => if fresh g then return .inl g
        | .fails e => fails := fails ++ [e]
        | .nothing => pure ()
  return .inr fails

/-- The unknowns of a line fixed by its equations, to a fixed point, with the equations that no number
satisfies. `n` is above the number of unknowns: each round fixes a new one. -/
def fixAll (hs : Array Hyp) : (n : Nat) → Array Found → MetaM (Array Found × List Failure)
  | 0, _ => throwError "internal: more numbers than unknowns"
  | n + 1, fs => do
    match ← fixOne hs fs with
    | .inl f => fixAll hs n (fs.push f)
    | .inr fails => return (fs, fails)

/-- Whether a closed proposition holds, by evaluating its decision; `none` when it has none, or it does
not evaluate. -/
def holds? (p : Expr) : MetaM (Option Bool) := do
  let inst? ← try some <$> mkAppOptM ``Decidable.decide #[some p, none] catch _ => pure none
  let some d := inst? | return none
  let d ← withTransparency .all <| whnf (← instantiateMVars d)
  if d.isConstOf ``Bool.true then return some true
  if d.isConstOf ``Bool.false then return some false
  return none

/-- What a line comes to. -/
inductive LineResult where
  /-- Every atom holds at these numbers. -/
  | member (fs : Array Found)
  /-- An atom fails. -/
  | excluded (e : Failure)
  /-- Not decided: unknowns that the line reads and nothing fixes, or an atom without a decision. -/
  | open_ (free : List Name) (undecided : Option Expr)
  deriving Inhabited

/-- The hypotheses of a line, given proofs of its atoms. -/
def hypsOf (atoms : Array Atom) (pfs : Array Expr) : MetaM (Array Hyp) :=
  (atoms.zip pfs).mapM fun (a, pf) => do
    let fields ← match a.role, a.prop.eq? with
      | .result, some (ty, V, R) => fieldsOfF depth [] ty V R pf
      | _, _ => pure []
    return { atom := a, pf, fields }

/-- The reason of a failed atom, at the numbers found. -/
def failureReason (h : Hyp) (fs : Array Found) : MetaM Reason := do
  let used ← (fs.toList.filter fun f => h.atom.prop.containsFVar f.y.fvarId!).mapM fun f =>
    return { y := ← oneLine f.y, u := f.u, source := f.source : At }
  match h.atom.role with
  | .cond => return .condition (← oneLine h.atom.prop) used
  | .choice z => return .alternative (← oneLine h.atom.prop) z used
  | .result =>
    for f in h.fields do
      let some (some n) ← f.num? | continue
      let some m ← evalNat? (substF fs f.term) | continue
      if n != m then return .otherField f.path n m used
    return .otherResult used

/-- **One line decided** (Y4 to Y7), from proofs of its atoms: fix the unknowns, then check every atom. -/
def solveLine (atoms : Array Atom) (pfs : Array Expr) (ys : Array Expr) : MetaM LineResult := do
  let hs ← hypsOf atoms pfs
  let (fs, fails) ← fixAll hs (ys.size + 1) #[]
  let settled (y : Expr) : Bool :=
    fs.any (·.y == y) || fails.any (·.about.any (·.containsFVar y.fvarId!))
  let left := ys.toList.filter fun y =>
    !settled y && atoms.any (·.prop.containsFVar y.fvarId!)
  -- Y7: an unknown that the line reads and nothing fixes is not decided, whatever else fails.
  unless left.isEmpty do
    return .open_ (← left.mapM fun y => return (← y.fvarId!.getUserName).eraseMacroScopes) none
  if let e :: _ := fails then return .excluded e
  for h in hs do
    if h.atom.role == .cond && logic.graph.mutantUncheckedGuard.get (← getOptions) then continue
    let p := substF fs h.atom.prop
    match ← holds? p with
    | none => return .open_ [] (some p)
    | some true => pure ()
    | some false =>
      let hp ← transport fs h.atom.prop h.pf
      return .excluded { why := ← failureReason h fs, pf := ← refuted p hp }
  return .member fs

/-- The proof of `e` at the numbers `val` of its unknowns, along the sides taken. -/
def proveF : Nat → (e : Expr) → (val : List Nat) → (sides : List Side) →
    MetaM (Expr × List Nat × List Side)
  | 0, _, _, _ => tooDeep
  | n + 1, e, val, sides => do
    if e.isAppOfArity ``Exists 2 then
      let u := mkNatLit (val.headD 0)
      let (pf, val, sides) ← proveF n (e.appArg!.beta #[u]) (val.drop 1) sides
      return (mkApp4 (mkConst ``Exists.intro e.getAppFn.constLevels!) e.appFn!.appArg! e.appArg! u pf, val, sides)
    if e.isAppOfArity ``And 2 then
      let (l, val, sides) ← proveF n e.appFn!.appArg! val sides
      let (r, val, sides) ← proveF n e.appArg! val sides
      return (← mkAppM ``And.intro #[l, r], val, sides)
    if e.isAppOfArity ``Or 2 then
      let a := e.appFn!.appArg!
      let b := e.appArg!
      match sides with
      | .left :: sides =>
        let (l, val, sides) ← proveF n a val sides
        return (mkApp3 (mkConst ``Or.inl) a b l, val, sides)
      | .right :: sides =>
        let (r, val, sides) ← proveF n b val sides
        return (mkApp3 (mkConst ``Or.inr) a b r, val, sides)
      | [] => throwError "internal: a disjunction without a side"
    return (← mkDecideProof e, val, sides)

/-- `False` from `h : e`, when each line's hypotheses give it (`k`, which receives the unknowns and the
atoms' proofs in the order of `withLines`). -/
def refuteF : Nat → (h e : Expr) → (ys pfs : Array Expr) → (k : Array Expr → Array Expr → MetaM Expr) →
    MetaM Expr
  | 0, _, _, _, _, _ => tooDeep
  | n + 1, h, e, ys, pfs, k => do
    if e.isAppOfArity ``Exists 2 then
      let .lam z ty body _ := e.appArg! | return ← k ys (pfs.push h)
      let step ← withLocalDeclD z ty fun y => do
        let b := body.instantiate1 y
        withLocalDeclD `h b fun hb => do
          mkLambdaFVars #[y, hb] (← refuteF n hb b (ys.push y) pfs k)
      return ← mkAppM ``Exists.elim #[h, step]
    if e.isAppOfArity ``And 2 then
      let a := e.appFn!.appArg!
      let b := e.appArg!
      return ← refuteF n (mkApp3 (mkConst ``And.left) a b h) a ys pfs fun ys pfs =>
        refuteF n (mkApp3 (mkConst ``And.right) a b h) b ys pfs k
    if e.isAppOfArity ``Or 2 then
      let side (p : Expr) : MetaM Expr := withLocalDeclD `h p fun hp => do
        mkLambdaFVars #[hp] (← refuteF n hp p ys pfs k)
      return ← mkAppM ``Or.elim #[h, ← side e.appFn!.appArg!, ← side e.appArg!]
    k ys (pfs.push h)

/-- **The decision of a point.** -/
inductive Answer where
  /-- The proof of the right side, and the unknowns with their numbers and where each comes from. -/
  | member (pf : Expr) (unknowns : List (Name × Nat × Option Origin))
  /-- The proof of its negation, and what fails in each line. -/
  | excluded (pf : Expr) (why : List Reason)
  /-- An unknown that nothing fixes. -/
  | unfixed (z : Name)
  /-- An atom that is not decided. -/
  | undecided (e : Expr)
  deriving Inhabited

/-- **The right side `rhs` of a readable graph, decided** (Y4 to Y7). -/
def solve (rhs : Expr) : MetaM Answer := do
  -- The lines, each decided once from hypothetical proofs of its atoms.
  have : Inhabited (Answer ⊕ (Option (List (Name × Nat × Option Origin) × List Side) × List Reason)) :=
    ⟨.inl default⟩
  let found : Answer ⊕ (Option (List (Name × Nat × Option Origin) × List Side) × List Reason) ←
      withLines rhs fun lines => do
    let mut res : Array (Line × LineResult) := #[]
    for l in lines do
      let decls : Array (Name × (Array Expr → MetaM Expr)) := l.atoms.map fun a => (`h, fun _ => pure a.prop)
      let r ← withLocalDeclsD decls fun hs => solveLine l.atoms hs l.ys
      res := res.push (l, r)
    -- An unknown that no line reads (Y7).
    let readIn (y : Expr) : Bool := lines.any (·.atoms.any (·.prop.containsFVar y.fvarId!))
    let name (y : Expr) : MetaM Name := return (← y.fvarId!.getUserName).eraseMacroScopes
    for y in lines.toArray.flatMap (·.ys) do
      unless readIn y do return .inl (Answer.unfixed (← name y))
    for (l, r) in res do
      if let .member fs := r then
        let known ← l.ys.toList.mapM fun y => do
          match fs.find? (·.y == y) with
          | some f => return (← name y, f.u, some f.source)
          | none => return (← name y, 0, none)
        return .inr (some (known, l.sides), [])
    let mut why : List Reason := []
    for (_, r) in res do
      match r with
      | .open_ (z :: _) _ => return .inl (Answer.unfixed z)
      | .open_ [] (some e) => return .inl (Answer.undecided e)
      | .open_ [] none | .member _ => pure ()
      | .excluded e => why := why ++ [e.why]
    return .inr (none, why)
  match found with
  | .inl a => return a
  | .inr (some (known, sides), _) =>
    let (pf, _, _) ← proveF depth rhs (known.map (·.2.1)) sides
    return .member pf known
  | .inr (none, why) =>
    let pf ← withLocalDeclD `h rhs fun h => do
      -- The atoms and their roles come again from the walk, in the same order.
      let n ← IO.mkRef 0
      let body ← refuteF depth h rhs #[] #[] fun ys pfs => do
        let i ← n.get
        n.set (i + 1)
        let atoms ← withLines rhs fun ls => do
          let some l := ls[i]? | throwError "internal: a line without its atoms"
          return l.atoms.map fun a => { a with prop := a.prop.replaceFVars l.ys ys }
        match ← solveLine atoms pfs ys with
        | .excluded e => return e.pf
        | _ => throwError "internal: a line that was excluded is not"
      mkLambdaFVars #[h] body
    return .excluded pf why

end Cleap.Bridge.Solve
