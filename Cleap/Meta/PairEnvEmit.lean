import Cleap.Meta.PairGen
import Cleap.Bridge.PairEnvKit
import Cleap.Bridge.ChoiceBind
import Cleap.Bridge.PairEnvAtom
import Cleap.Bridge.PairEnvAtomMixed
import Cleap.Bridge.G14Numeral
import Cleap.Bridge.G15Atom
import Cleap.Bridge.G15Open
import Cleap.Bridge.G16Guards
import Cleap.Bridge.G17Unknown
import Cleap.Bridge.Printer
import Cleap.Meta.Messages
library_module bridge

/-!
# Cleap.Meta.PairEnvEmit: the generated source theorem of a pair query (steps V9.3–V9.5)

Metaprogram module (exempt from the text check by name). doc/TASK-V9.md W4, W6–W9; Fable's ruling
during step V9 (`doc/reports/REPORT-V9.md`, F2).

`#logic_pair_source q` emits `q.source`, the fixed statement of the capability `source` of a pair
query `q` (`SourceLevel q.ctx (source% q) Faithful.enc q.L`), as **one application** of
`SourceLevel.env_rule` (no guard) or `SourceLevel.env_guard_rule` (a guard `x =:= c` in front of
the pair), and registers it through the registration check (`registerCapability`, W9).

**The first shape (W6).** The reader's term is `let x₁ := b₁; …; let xₖ := bₖ; body`, each `bᵢ`
`free` or `failed`, and `body` is `(e₁, e₂)` or `(xᵢ =:= c) &> (e₁, e₂)`. The lifted program at the
root is `mk A B` (or `guard g (bind [(p, ctor j 0)]) (mk A B)`) at **every** fuel, by a proved
equation (`cases n <;> rfl`); anything else is refused, naming the shape: a choice above the pair,
a pair cut at fuel 0, a pair that changes with fuel.

**The closed rule set** (`Cleap.Bridge.PairEnvKit`): a field is a shared variable (rule `var`,
against a hole), a pair of fields (`pair`, against `mk`), a nullary constant of the table (`const`),
or, at the top of a field only, a private `let z := free; body` (`priv`, against a hole on a root of
its own). Any other construct, in the source or the target, is refused by name.

**What the emitter supplies (W7)**, each a separate argument of the rule:
* the realisation `Real` (each `free` binding by the hole the fields use for it, each `failed` one
  by `⊥`), `hbs` (`hbs_of`) and `hbc` (`hbc_of`, root typing and distinctness by `decide`);
* per field, soundness (`sA_of` of an `FS` proof) and completeness (`cSame_of` of `FC`, or
  `cAgree_of` of `FCA`);
* for a guard, `gS_of` and `gAgree_of`;
* read sets by `decide` on literal root lists (`reads_hole`, `reads_mk`, `Const.reads`,
  `readsG_bind`), `Mono.const`/`MonoG.const` (every field is constant in fuel), and the merge.

**Which extension (W4).** `extSame` when no field has a private root and there is no guard
(merge `merge_same`); otherwise `extAgree X`, `X` the shared roots, merged by `MergeOn.of_reads`
or, with a guard, `MergeExt3.of_reads` (the guard's own ID is its private root). Never `extAny`.
The report says which, per field (M2).

The emitter distributes no choice (W8).
-/

namespace Cleap.Meta.PairEnvEmit

open Lean Meta Elab Term
open Cleap.Meta.PairGen (refuse queryOf histogram addGenTheorem)

/-- The command's name, recorded as the origin of what it generates and registers. -/
def cmdName : Name := .mkSimple "#logic_pair_source"

/-- A refusal of this emitter, naming what it does not cover. -/
def refuseP {α : Type} (msg : MessageData) : MetaM α :=
  throwError m!"#logic_pair_source: {msg}"

/-! ## Reading terms -/

/-- The head constant and arguments of `e` after `whnf`. -/
def view (e : Expr) : MetaM (Name × Array Expr) := do
  let e ← whnf e
  match e.getAppFn.constName? with
  | some c => return (c, e.getAppArgs)
  | none => return (.anonymous, #[])

/-- A literal natural number. -/
def natLit (e : Expr) : MetaM Nat := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return n
  if let some n := e.nat? then return n
  match ← evalNat e with
  | some n => return n
  | none => refuseP m!"internal: not a literal number{indentExpr e}"

/-- A literal list of natural numbers. -/
partial def natList (e : Expr) : MetaM (List Nat) := do
  let (c, args) ← view e
  if c == ``List.nil then return []
  if c == ``List.cons then return (← natLit args[1]!) :: (← natList args[2]!)
  refuseP m!"internal: not a literal root path{indentExpr e}"

/-- The root path of `ID.prog p`. -/
def progRoot (e : Expr) : MetaM (Option (List Nat)) := do
  let (c, args) ← view e
  if c == ``KicsLean.ID.prog then return some (← natList args[0]!)
  return none

/-- A de Bruijn index of a source variable. -/
partial def varIdx (e : Expr) : MetaM Nat := do
  let (c, args) ← view e
  if c == ``Cleap.Source.Var.here then return 0
  if c == ``Cleap.Source.Var.there then return (← varIdx args.back!) + 1
  refuseP m!"internal: not a variable{indentExpr e}"

/-! ## The tables -/

/-- **Scalar lifted types** with a `HoleScalar` instance: the hole constructor and the type. -/
def holeTable : List (Name × Name) :=
  [(``Cleap.Bridge.Bit.L.hole, ``Cleap.Bridge.Bit.L), (``Cleap.Std.N.L.hole, ``Cleap.Std.N.L)]

/-- **Nullary constants** (rule `const`): source constructor, target constructor, the `Const`
lemma, the decision index, and the lifted type. -/
def constTable : List (Name × Name × Name × Nat × Name) :=
  [(``Cleap.Source.Tm.zero, ``Cleap.Bridge.Bit.L.zero, ``Cleap.Bridge.PairEnvKit.const_bit_zero, 0,
      ``Cleap.Bridge.Bit.L),
   (``Cleap.Source.Tm.one, ``Cleap.Bridge.Bit.L.one, ``Cleap.Bridge.PairEnvKit.const_bit_one, 1,
      ``Cleap.Bridge.Bit.L),
   (``Cleap.Source.Tm.nzero, ``Cleap.Std.N.L.zero, ``Cleap.Bridge.PairEnvKit.const_n_zero, 0,
      ``Cleap.Std.N.L)]

/-- The source constructor's name, for refusals. -/
def tmName (c : Name) : String :=
  match c with
  | .str _ s => s
  | _ => toString c

/-! ## Matching a field -/

/-- How a variable of a field's context is realised: a shared binding (by its index among the
bindings, outermost first) or the field's private unknown. -/
inductive Slot where
  | shared (i : Nat)
  | priv

/-- **A field, matched against its target** (the closed rule set). -/
inductive FMatch where
  /-- `var`: a variable realised by the hole on `root`. -/
  | var (root : List Nat)
  /-- `pair`. -/
  | pair (l r : FMatch)
  /-- `const`: the `Const` lemma. -/
  | const (lemma : Name)
  /-- `priv`: a private unknown of lifted type `α` on `root`, then the body. -/
  | priv (α : Name) (root : List Nat) (body : FMatch)
  deriving Inhabited

/-- What the walk has learned of the shared bindings: each one's root and lifted type, once a field
uses it. -/
structure Shared where
  roots : Array (Option (List Nat × Name))
  failed : Array Bool

/-- The rule names a match applies, for the report. -/
def FMatch.rules : FMatch → Array Name
  | .var _ => #[`var]
  | .pair l r => #[`pair] ++ l.rules ++ r.rules
  | .const _ => #[`const]
  | .priv _ _ b => #[`priv] ++ b.rules

/-- The roots a field's target reads. -/
def FMatch.reads : FMatch → List (List Nat)
  | .var p => [p]
  | .pair l r => l.reads ++ r.reads
  | .const _ => []
  | .priv _ _ b => b.reads

/-- The private root of a field, if any. -/
def FMatch.privRoot : FMatch → Option (List Nat)
  | .priv _ p _ => some p
  | _ => none

/-- **The refusal of a read of a failing binding** (step G14.3, Y5), the same on both routes. -/
def refuseFailing {α : Type} (k : Nat) : MetaM α :=
  refuseP m!"demand on something that fails: a field reads the shared binding {k + 1}, which is \
    `failed`, so no pair is a result (a `failed` binding is read only when nothing demands it)"

/-- Matches a source field against its target, under a context of slots (innermost first).
`top` allows a private unknown. -/
partial def matchField (sh : IO.Ref Shared) (ctx : List Slot) (top : Bool) (src tgt : Expr) :
    MetaM FMatch := do
  let (c, args) ← view src
  if c == ``Cleap.Source.Tm.var then
    let i ← varIdx args.back!
    let some slot := ctx[i]? | refuseP m!"internal: an unbound variable"
    if let .shared k := slot then
      if (← sh.get).failed[k]! then refuseFailing k
    let (h, hargs) ← view tgt
    let some (_, α) := holeTable.find? (·.1 == h)
      | refuseP m!"a variable whose target is not the hole of a scalar of the table \
          ({holeTable.map (·.2)}):{indentExpr tgt}"
    let some p ← progRoot hargs.back! | refuseP m!"a hole that is not on a root:{indentExpr tgt}"
    match slot with
    | .priv => return .var p
    | .shared k =>
      let s ← sh.get
      match s.roots[k]! with
      | none => sh.set { s with roots := s.roots.set! k (some (p, α)) }
      | some (p', α') =>
        unless p == p' && α == α' do
          refuseP m!"the shared binding {k + 1} is realised by two holes ({p'} and {p})"
      return .var p
  if c == ``Cleap.Source.Tm.pair then
    let (h, targs) ← view tgt
    unless h == ``Prod.L.mk do
      refuseP m!"a source pair whose target is not `mk`:{indentExpr tgt}"
    let l ← matchField sh ctx false args[args.size - 2]! targs[targs.size - 2]!
    let r ← matchField sh ctx false args.back! targs.back!
    return .pair l r
  if let some (_, tc, lem, _, _) := constTable.find? (·.1 == c) then
    let (h, _) ← view tgt
    unless h == tc do
      refuseP m!"the constant `{tmName c}` against the target{indentExpr tgt}"
    return .const lem
  if c == ``Cleap.Source.Tm.let_ then
    let (b, _) ← view args[args.size - 2]!
    unless b == ``Cleap.Source.Tm.free do
      refuseP m!"a `let` inside a field whose bound term is not `free` (rule set: var, pair, \
        const, priv, guard)"
    unless top do
      refuseP m!"a private unknown below a pair (rule `priv` is for a whole field)"
    -- The private unknown's hole: the body's target is the target, the variable's root is read off.
    let body := args.back!
    let m ← matchField sh (.priv :: ctx) false body tgt
    let some (p, α) ← findPriv body tgt
      | refuseP m!"a private unknown the field does not use"
    let s ← sh.get
    if s.roots.any (fun r => r.map (·.1) == some p) then
      refuseP m!"the private unknown's root {p} is a shared root"
    return .priv α p m
  if c == ``Cleap.Source.Tm.recNat || c == ``Cleap.Source.Tm.caseNat then
    refuseP m!"a recursive field (`{tmName c}`), outside the first shape"
  refuseP m!"the construct `{tmName c}` in a field, outside the closed rule set (var, pair, \
    const, priv, guard)"
where
  /-- The root and type of the hole that realises the innermost variable in `body`. -/
  findPriv (body tgt : Expr) : MetaM (Option (List Nat × Name)) := do
    let (c, args) ← view body
    if c == ``Cleap.Source.Tm.var then
      if (← varIdx args.back!) == 0 then
        let (h, hargs) ← view tgt
        let some (_, α) := holeTable.find? (·.1 == h) | return none
        let some p ← progRoot hargs.back! | return none
        return some (p, α)
      return none
    if c == ``Cleap.Source.Tm.pair then
      let (_, targs) ← view tgt
      if let some r ← findPriv args[args.size - 2]! targs[targs.size - 2]! then return some r
      return ← findPriv args.back! targs.back!
    return none

/-! ## Building the proof -/

/-- A literal root list as syntax. -/
def rootsStx (rs : List (List Nat)) : MetaM Term := do
  let elems ← rs.mapM fun p => do
    let ns : Array Term := (p.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
    `([$ns,*])
  let arr := elems.toArray
  `(([$arr,*] : Cleap.Bridge.PairFrame.Roots))

/-- A decided list inclusion fact `∀ p, p ∈ L → p ∉ M` for `fun _ p h => …`. -/
def disjStx (L M : List (List Nat)) : MetaM Term := do
  let l ← rootsStx L
  let m ← rootsStx M
  `(fun _ p h => (by decide : ∀ p, p ∈ $l → p ∉ $m) p h)

/-- Soundness `FS` of a match. -/
partial def fsStx : FMatch → MetaM Term
  | .var _ => `(Cleap.Bridge.PairEnvKit.FS.var fun _ => rfl)
  | .pair l r => do `(Cleap.Bridge.PairEnvKit.FS.pair $(← fsStx l) $(← fsStx r))
  | .const lem => `(Cleap.Bridge.PairEnvKit.FS.const $(mkCIdent lem))
  | .priv α p b => do
    let pl := (p.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
    `(Cleap.Bridge.PairEnvKit.FS.priv (α' := $(mkCIdent α)) [$pl,*] $(← fsStx b))

/-- Completeness `FC` of a match without a private unknown. -/
partial def fcStx : FMatch → MetaM Term
  | .var _ => `(Cleap.Bridge.PairEnvKit.FC.var fun _ => rfl)
  | .pair l r => do `(Cleap.Bridge.PairEnvKit.FC.pair $(← fcStx l) $(← fcStx r))
  | .const lem => `(Cleap.Bridge.PairEnvKit.FC.const $(mkCIdent lem))
  | .priv .. => refuseP m!"internal: `FC` of a private unknown"

/-- Completeness `FCA X` of a match. -/
def fcaStx (R : Term) (X : List (List Nat)) : FMatch → MetaM Term
  | .priv α p b => do
    let pl := (p.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
    let xs ← rootsStx X
    `(Cleap.Bridge.PairEnvKit.FCA.priv (X := $xs) (α' := $(mkCIdent α)) [$pl,*]
        (Cleap.Bridge.PairEnvKit.env_reads $R (by decide)) (by decide) (by decide) $(← fcStx b))
  | m => do `(Cleap.Bridge.PairEnvKit.FC.agree $(← fcStx m))

/-- A read set proof `Reads S K t` of a match's target, `K` given. -/
partial def readsStx (K : Term) : FMatch → MetaM Term
  | .var _ => `(Cleap.Bridge.PairEnvKit.reads_hole (K := $K) (by decide))
  | .pair l r => do `(Cleap.Bridge.PairFrame.reads_mk $(← readsStx K l) $(← readsStx K r))
  | .const lem => `(Cleap.Bridge.PairEnvKit.Const.reads $(mkCIdent lem) $K)
  | .priv _ _ b => readsStx K b

/-- The extension report of a field (M2). -/
def extText (m : FMatch) (agree : Bool) : String :=
  match m.privRoot with
  | some p => s!"private root {p}: extends the realisation outside the shared roots (extAgree)"
  | none => if agree then "no private root: keeps the realisation (extSame), stated as extAgree for the merge"
    else "no private root: keeps the realisation (extSame)"

/-! ## The command -/

/-- **A layer of the program at the root** (step G16, E1): the opening of a pair on a root, or a guard, its
identity and its constraint, an atom. An opening is `forced` where every alternative of the choice is the one
program below it, as a number built on a field makes it; a `match` has a failure on the others. An `unknown` (step
G17.2) is a place where the source binds one, on its root: the program runs nothing there, so `layersOf` doesn't see
it, and `jointParts` puts it in from the source. -/
inductive SLayer where
  | opening (q : List Nat) (forced : Bool)
  | guard (g C : Expr)
  | unknown (q : List Nat)

/-- The root of an opening. -/
def SLayer.opening? : SLayer → Option (List Nat)
  | .opening q _ => some q
  | .guard .. | .unknown _ => none

/-- The identity and the constraint of a guard. -/
def SLayer.guard? : SLayer → Option (Expr × Expr)
  | .opening .. | .unknown _ => none
  | .guard g C => some (g, C)

/-- **What the shape check found** at the root of a program. -/
structure Shape where
  /-- The first guard's ID and constraint, if any. -/
  guard? : Option (Expr × Expr)
  /-- The result term, below every guard. -/
  result : Expr
  /-- Step G16 (E1): the layers around the result, outermost first; empty for a guard that is not an atom. -/
  layers : Array SLayer := #[]
  /-- Step G16 (E7): the layers at fuel 0, down to the first opening, where a `match` cuts the program there;
  `none` for a program that is the same at every fuel. -/
  cut? : Option (Array SLayer) := none
  /-- Step G15.1: the roots of the choices with one alternative above the rest, outermost first, from fuel 1
  on. That each opens an unknown pair is **not** decided here: it needs the source (`jointParts`). -/
  opened : List (List Nat) := []
  /-- The same at fuel 0, where the program is cut below them. -/
  openedCut : List (List Nat) := []
  /-- The program below the choices: the guard, or the result term. -/
  body : Expr

/-- Whether the program is more than one guard below openings: its key equation then names the layers one by one
(step G16, E3, E4). -/
def Shape.isLayered (sp : Shape) : Bool :=
  let behind := sp.layers.toList.dropWhile (·.opening?.isSome)
  behind.length > 1 || (sp.cut?.isNone && sp.layers.any (·.opening?.isSome))

/-- **The opening a term starts with** (step G15.1): a choice with one alternative, its root and the term below it.
A choice among two or more alternatives is a real one (Y4): `none`. -/
def soleChoice? (t : Expr) : MetaM (Option (List Nat × Bool × Expr)) := do
  let (h, args) ← view t
  unless h == ``Prod.L.choice || h == ``Cleap.Std.N.L.choice do return none
  let #[i, ars, alts] := args.extract (args.size - 3) args.size | return none
  let (lc, largs) ← view ars
  unless lc == ``List.cons do return none
  let #[_, ar, rest] := largs | return none
  unless (← whnf rest).isAppOf ``List.nil do return none
  let some q ← progRoot i
    | refuseP m!"a choice with one alternative whose identity is not a root:{indentExpr i}"
  unless (← natLit ar) == 2 do
    refuseP m!"a choice with one alternative on {q} that does not have a pair's two fields: it is not the \
      opening of an unknown pair (step G15.1)"
  let other ← whnf (mkApp alts (mkNatLit 1))
  let failing := other.isAppOf ``Prod.L.fail || other.isAppOf ``Cleap.Std.N.L.fail
  return some (q, !failing, ← whnf (mkApp alts (mkNatLit 0)))

/-- Whether a constructor is a guard of a pair or of a number. -/
def isGuardC (h : Name) : Bool := h == ``Prod.L.guard || h == ``Cleap.Std.N.L.guard

/-- **The layers around a program's result** (steps G15.1, G16), outermost first, and the term below them: the
choices with one alternative and the guards that post an atom, in the order in which the program meets them.
Anything else stops the search. That each opening is of an unknown pair is not decided here (`Shape.opened`). -/
partial def layersOf (t : Expr) (acc : Array SLayer := #[]) : MetaM (Array SLayer × Expr) := do
  if let some (q, forced, u) ← soleChoice? t then return ← layersOf u (acc.push (.opening q forced))
  let (h, args) ← view t
  unless isGuardC h do return (acc, t)
  let #[g, C, b] := args.extract (args.size - 3) args.size | return (acc, t)
  let C ← whnf C
  unless C.isAppOf ``KicsLean.Constraint.atom do return (acc, t)
  layersOf b (acc.push (.guard g C))

/-- The refusal of a `=:=` beside another guard, or below a `match` (step G16, E8). -/
def refuseUnify {α : Type} (g : Expr) (place : MessageData) : MetaM α := do
  let some r ← progRoot g | refuseP m!"a `=:=` {place}: the joint route reads atoms there (step G16)"
  refuseP m!"a `=:=` {place}, the guard on {r}: the joint route reads atoms there, and a `=:=` gives an unknown a \
    value instead of posting one (step G16)"

/-- The fields of a result that differ between fuel 0 and fuel 1, by their number. -/
def changedFields (r₀ r₁ : Expr) : MetaM (Array Nat) := do
  let (_, f0) ← view r₀
  let (_, f1) ← view r₁
  let mut which : Array Nat := #[]
  if f0.size ≥ 2 && f1.size ≥ 2 then
    for k in [0, 1] do
      unless ← isDefEq f0[f0.size - 2 + k]! f1[f1.size - 2 + k]! do which := which.push (k + 1)
  return which

/-- The refusal of a program whose result changes with fuel. In a generated lift fuel is spent only by a recursive
call, so a field that changes with fuel is a recursive field (a hand-written program can also cut a field by fuel;
the message says which field, and both readings). -/
def refuseFuel {α : Type} (which : Array Nat) : MetaM α := do
  if which.isEmpty then
    refuseP m!"a pair that changes with fuel (fuel 0 and fuel 1 differ)"
  else
    refuseP m!"a pair with a recursive field: field {which.toList} changes with fuel (fuel 0 and \
      fuel 1 differ)"

/-- Whether a term is the projection of an unknown pair (`Prod.L.fstO`, `Prod.L.sndO` of its hole). -/
def isFieldRead (t : Expr) : MetaM Bool := do
  let some (q, true, u) ← (try soleChoice? t catch _ => pure none) | return false
  let (h, args) ← view u
  unless h == ``Cleap.Std.N.L.hole do return false
  let (ac, aargs) ← view args.back!
  unless ac == ``KicsLean.ID.arg do return false
  return (← progRoot aargs.back!) == some q

/-- **The shape check (W6)** on the program at the root, at fuel 0 and 1: a pair, or a binding
guard in front of a pair, the same at both; or (steps G15.1, G16) a result below atom guards and openings of pairs,
the same at both or cut at fuel 0 below its first opening; else a refusal naming the shape. -/
def checkShape (P : Expr) : MetaM Shape := do
  -- The program at the root, at fuel 0 and 1 (W6).
  let root := Lean.mkConst ``KicsLean.Supply.root
  let t0 ← whnf (mkApp2 P (mkNatLit 0) root)
  let t1 ← whnf (mkApp2 P (mkNatLit 1) root)
  -- Step G17 (T5): a result that is a field of an unknown pair, by a projection, is the result's own reader's, and not
  -- an opening: the choice stands at every fuel, and its one alternative is the field on the pair's own root.
  if ← isFieldRead t0 then
    unless ← isDefEq t0 t1 do refuseFuel #[]
    return { guard? := none, result := t0, body := t0 }
  let (ls, u) ← layersOf t1
  let openings := ls.filterMap (·.opening?)
  let guards := ls.filterMap (·.guard?)
  -- Step G16 (E1): two layers or more, or an opening. One guard alone is read below, as before.
  if !openings.isEmpty || guards.size > 1 then
    let place : MessageData := match openings.back? with
      | some q => m!"the opening of the pair on {q}"
      | none => m!"its guards"
    let (h, a) ← view u
    match h with
    | ``Prod.L.choice | ``Cleap.Std.N.L.choice => refuseP m!"a pair below a choice (the choice \
        comes before the pair)"
    | ``Prod.L.fail | ``Cleap.Std.N.L.fail =>
      refuseP m!"no result is left: the program fails below {place}"
    | ``Prod.L.cut | ``Cleap.Std.N.L.cut => refuseP m!"a program cut by fuel below {place}"
    | ``Prod.L.guard | ``Cleap.Std.N.L.guard =>
      let some g := a[a.size - 3]? | refuseP m!"internal: a guard of another form"
      refuseUnify g (if guards.isEmpty then m!"below {place}" else m!"behind a guard")
    | _ => pure ()
    let (ls₀, u₀) ← layersOf t0
    let (h₀, _) ← view u₀
    -- Below its first opening the program is cut at fuel 0 (a `match` spends fuel), and from fuel 1 on it is the
    -- layers around the result; or it is that at every fuel. The proof checks either for every fuel.
    let cut? ←
      if h₀ == ``Prod.L.cut || h₀ == ``Cleap.Std.N.L.cut then
        unless ls₀.any (·.opening?.isSome) do
          refuseP m!"a pair cut by fuel: the program is `cut` at fuel 0 below its guards"
        pure (some ls₀)
      else
        unless ← isDefEq t0 t1 do refuseFuel (← changedFields u₀ u)
        if guards.isEmpty then
          refuseP m!"a program below a choice with one alternative that is not cut there at fuel 0 (`{h₀}`): it \
            is not a `match` on an unknown pair (step G15.1)"
        pure none
    -- Step G16 (E3): each guard has its own identity.
    for i in [0:guards.size] do
      for j in [0:i] do
        if let (some (g₁, _), some (g₂, _)) := (guards[j]?, guards[i]?) then
          if ← isDefEq g₁ g₂ then
            refuseP m!"the guards {j + 1} and {i + 1} of the program have one identity{indentExpr g₁}\neach guard \
              needs its own (step G16)"
    let leading := ls.toList.takeWhile (·.opening?.isSome)
    let mut body := t1
    for _ in leading do
      let some (_, _, b) ← soleChoice? body | refuseP m!"internal: an opening that is lost"
      body := b
    return { guard? := guards[0]?, result := u, layers := ls, cut?, opened := leading.filterMap (·.opening?),
             openedCut := ls₀.toList.filterMap (·.opening?), body }
  let (h0, a0) ← view t0
  let (h1, _) ← view t1
  if h0 == ``Prod.L.choice then refuseP m!"a pair below a choice (the choice \
    comes before the pair)"
  -- Step G14.3 (Y5): a program whose guard or body fails before a pair is built.
  if h0 == ``Prod.L.fail then
    refuseP m!"no pair is left: the program fails before it builds a pair (`{h0}` at the root)"
  if h0 == ``Prod.L.cut then
    refuseP m!"a pair cut by fuel: the program is `cut` at fuel 0{if h1 == ``Prod.L.mk then " and a pair from fuel 1" else ""}"
  let (gC?, mkT) ← match h0 with
    | ``Prod.L.mk => pure (none, t0)
    | ``Prod.L.guard => pure (some (a0[a0.size - 3]!, a0[a0.size - 2]!), a0.back!)
    -- Step G7 (Fable's ruling B): a number guard of an atom, read by the joint route only.
    | ``Cleap.Std.N.L.guard =>
      if (← whnf a0[a0.size - 2]!).isAppOf ``KicsLean.Constraint.atom then
        pure (some (a0[a0.size - 3]!, a0[a0.size - 2]!), a0.back!)
      else refuseP m!"the program at the root is `{h0}`, not a pair or a guarded pair"
    | c => refuseP m!"the program at the root is `{c}`, not a pair or a guarded pair"
  -- Step G16 (E8): a `=:=` with another guard next to it, either way round.
  if let some (g, _) := gC? then
    let (hb, ab) ← view mkT
    if isGuardC hb then
      let some gb := ab[ab.size - 3]? | refuseP m!"internal: a guard of another form"
      refuseUnify (if guards.isEmpty then g else gb) m!"beside another guard"
  unless ← isDefEq t0 t1 do
    let (h1', a1) ← view t1
    refuseFuel (← changedFields mkT (← if h1' == ``Prod.L.guard then pure a1.back! else pure t1))
  return { guard? := gC?, result := mkT, layers := ls, body := t0 }

/-! ## The joint route (step V11.4): an atom guard on a projection of a free pair

doc/TASK-V11.md K4; Fable's ruling 1 on V11 (item 5). The reader's term is `let x₁ := free; …;
(let y₁ := xᵢ.k₁; …; let yₘ := xᵢ.kₘ; atom r ops d) &> e`, the program `guard g (.atom a) T` at
every fuel, `a` the posted atom on the fields `.arg k (.prog p)`. Emitted: `q.guard_shape` (the key
equation, J3) and `q.sourceA`, the fixed joint statement, as one application of
`SourceLevelA.env_rule2` with the guard reader (since step G8.2 one reader for every operand list,
`GSAm`/`GCAm` of step G7, by induction on the operand list; V14's `GSAs`/`GCAs` and the one-term
`GSA`/`GCA` are its corollaries) and the result reader built
from `var` (a scalar hole or a pair hole on one root, J1), `pair`, and `proj` (a projection of a pair
variable). Checked before the proof (step V14): the posted terms are the source operands in order,
none merged or dropped (`postedTermsM`, R3), and each field read has the owner's law for the atom's
reading (`AtomField`, R4). Refused by name: an atom on a variable that is not a projection, an atom
on fields of two pairs, a field without `AtomField`, a `failed` binding, a private unknown, a second
guard, a pair of pairs on one root. -/

/-- A shared binding's realisation on the joint route: its root, the lifted type (syntax), and
whether it is a pair of numbers. -/
structure JRoot where
  root : List Nat
  ty : Term
  isPair : Bool
  /-- Step G9.2: a deterministic binding (`Real.det`): no root of its own. -/
  det : Bool := false
  /-- Step G9.2: a deterministic binding's source term and its `DetT` proof (syntax). -/
  detTm : Option (Term × Term) := none
  /-- Steps G10.1, G11.4: a shared choice's source term and its tree of alternatives (`ChoicePick.Alts`,
  syntax); `root` is its first decision root. -/
  choiceTm : Option (Term × Term) := none
  /-- Step G11.4 (Y6): the roots reserved for a shared choice, one per binary decision, `root` first. -/
  reserved : List (List Nat) := []

/-- **A recognised deterministic binding** (step G9.2, D3): its bound term is `succ^k (var y)` for
an earlier `free` number binding `y` (binding number `src`), or, with `src = none`, the numeral
`succ^k 0` (step G14.1, Y1). The class of deterministic terms is a
law (`Cleap.Bridge.DetBind.DetT`); this recogniser picks the instances the joint route reads. -/
structure JDet where
  src : Option Nat
  succs : Nat
  /-- Step G9 (T2): the binding is `failed` (`DetT.failed`, the value `⊥`); `src` is unused. -/
  failed : Bool := false
  /-- Step G16 (E6): the binding is `succ^k` of this field (0 or 1) of the pair `src`; the field's origin is kept. -/
  field : Option Nat := none
  /-- Step G15.1 (Y2): the binding is another name of the pair `src` (a `match` on a pair variable binds
  the pair once more in the source, and opens it in the program); it has the pair's root. -/
  pair : Bool := false

/-- **The unknown pair a binding names** (step G15.1): the binding itself, or the one its chain of names
leads to. `fuel` bounds the chain (each source is an earlier binding). -/
def pairOwner (dets : Array (Option JDet)) (fuel k : Nat) : Nat :=
  match fuel, dets[k]?.join with
  | fuel + 1, some d =>
    match d.pair, d.src with
    | true, some src => pairOwner dets fuel src
    | _, _ => k
  | _, _ => k

/-- The projection a field's number names, as syntax. -/
def projStx (f : Nat) : MetaM Term :=
  if f == 0 then `(Cleap.Bridge.PairEnvAtom.Proj.fst) else `(Cleap.Bridge.PairEnvAtom.Proj.snd)

/-- **An alternative of a recognised shared choice** (steps G10.1, G11.4): `succ^k 0` (`src = none`), or
`succ^k y` for an earlier number binding `y` (binding number `src`); a failure; or a choice between
two alternatives (Y6: the source's binary tree is kept). The first two are deterministic (`DetT`). -/
inductive JAlt where
  | det (src : Option Nat) (succs : Nat)
  | failed
  | choice (left right : JAlt)

/-- **A recognised shared choice** (step G10.1): `ea ? eb`, both alternatives recognised. -/
structure JChoice where
  left : JAlt
  right : JAlt

/-- The number of binary decisions of an alternative. -/
def JAlt.decisions : JAlt → Nat
  | .choice l r => l.decisions + r.decisions + 1
  | _ => 0

/-- The lifted type of a pair of numbers. -/
def pairNTy : MetaM Term := `(Prod.L Cleap.Std.N.L Cleap.Std.N.L)

/-- The lifted type of a hole of the table, by its name there; a pair hole is one of a pair of numbers. -/
def holeTyStx (α : Name) : MetaM Term :=
  if α == ``Prod.L.hole then pairNTy else return mkCIdent α

/-- Records binding `k`'s realisation, refusing two different ones. -/
def jset (sh : IO.Ref (Array (Option JRoot))) (k : Nat) (r : JRoot) : MetaM Unit := do
  let s ← sh.get
  match s[k]! with
  | none => sh.set (s.set! k (some r))
  | some r' =>
    unless r'.root == r.root && r'.isPair == r.isPair do
      refuseP m!"the shared binding {k + 1} is realised on two roots ({r'.root} and {r.root})"
    unless r'.reserved == r.reserved do
      refuseP m!"the shared choice {k + 1} is realised on two sets of roots ({r'.reserved} and {r.reserved})"

/-- **Step G10.4 (Y7), a reader of a field ID**: `ID.arg k i` gives `some i`, the ID of the pair whose
field it is; anything else `none`. The component is returned as data, so no extraction runs before
the shape is known. -/
def fieldPairOf? (e : Expr) : MetaM (Option Expr) := do
  let (c, args) ← view e
  unless c == ``KicsLean.ID.arg do return none
  let #[_, i] := args | return none
  return some i

/-- **Step G10.4 (Y7), a reader of a constructor decision**: `Decision.ctor k a` gives
`some (k, a)` when both are literals; anything else `none`. -/
def ctorDecisionOf? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  let (c, args) ← view e
  unless c == ``KicsLean.Decision.ctor do return none
  let #[k, a] := args | return none
  try return some (← natLit k, ← natLit a) catch _ => return none

/-- **Test mutant (step G10, Y5, T4)**: the reader of a shared choice gives the second read of the
choice a root of its own (as a generator that duplicates the root would). Off by default; the tests
set it to show that the joint readers then refuse the query (one binding, two roots). -/
register_option logic.pairSource.mutantSplitChoiceRoot : Bool := {
  defValue := false
  descr := "(test mutant) #logic_pair_source gives a second read of a shared choice its own root"
}

/-- **Test mutant (step G15.1, T2)**: a second name of an unknown pair is given a root of its own, as a
generator that opens the pair twice would. Off by default; the tests set it to show that the query is then
refused (one pair, two roots). -/
register_option logic.pairSource.mutantOpenTwice : Bool := {
  defValue := false
  descr := "(test mutant) #logic_pair_source gives a matched pair a second root"
}

/-- Records the root of the pair that binding `k` names (step G15.1): it is the pair's, whichever name the
program reads it by, so one pair has one root. -/
def jsetPair (sh : IO.Ref (Array (Option JRoot))) (dets : Array (Option JDet)) (k : Nat) (r : JRoot) :
    MetaM Unit := do
  let o := pairOwner dets dets.size k
  jset sh o r
  if o != k && logic.pairSource.mutantOpenTwice.get (← getOptions) then
    jset sh o { r with root := r.root ++ [99] }

/-- **The reader of a named field** (step G16, E6): the field's hole on the pair's root, or the same through the pair's
sole constructor. Records the root as the pair's. -/
def jfieldRead (sh : IO.Ref (Array (Option JRoot))) (dets : Array (Option JDet)) (src f : Nat) (t : Expr) :
    TermElabM (Term × Term) := do
  let what := m!"a name of field {f} of the pair {pairOwner dets dets.size src + 1}"
  let (t', opened?) ← match ← soleChoice? t with
    | some (q, _, u) => pure (u, some q)
    | none => pure (t, none)
  let (hc, hargs) ← view t'
  let some i := hargs.back? | refuseP m!"{what} whose target is not the field's hole:{indentExpr t}"
  unless hc == ``Cleap.Std.N.L.hole do refuseP m!"{what} whose target is not the field's hole:{indentExpr t}"
  let (ac, aargs) ← view i
  let #[idx, r] := aargs | refuseP m!"{what} whose target is not the field's hole:{indentExpr t}"
  unless ac == ``KicsLean.ID.arg && (← natLit idx) == f do
    refuseP m!"{what} whose target is not the field's hole:{indentExpr t}"
  let some p ← progRoot r | refuseP m!"a field of a pair that is not on a root"
  if let some q := opened? then
    unless q == p do refuseP m!"{what} whose choice is not on the field's pair:{indentExpr t}"
  jsetPair sh dets src { root := p, ty := ← pairNTy, isPair := true }
  let k ← projStx f
  if opened?.isSome then
    return (← `(Cleap.Bridge.G16Guards.Reads.fieldO (by decide) $k), ← `(Cleap.Bridge.PairEnvAtom.noAtom_sole_choice _ _))
  return (← `(Cleap.Bridge.G16Guards.Reads.field (by decide) $k), ← `(KicsLean.BranchTerm.noAtom_hole _))

mutual

/-- **The reader of a number binding's runtime term** (steps G10.1, G11.4): its `Reads` proof and its
no-atom proof, for the binding `k`: a `free` one is a hole on its root (recorded), a deterministic one
the successors of its source, a shared choice the one runtime choice (`jchoiceRead`). -/
partial def jbindingRead (sh : IO.Ref (Array (Option JRoot))) (dets : Array (Option JDet))
    (chs : Array (Option JChoice)) (owner k : Nat) (t₀ : Expr) : TermElabM (Term × Term) := do
  if let some ch := chs[k]?.join then return ← jchoiceRead sh dets chs k ch t₀
  if let some d := dets[k]?.join then
    if d.failed then
      refuseP m!"an alternative of the shared choice {owner + 1} reads the `failed` binding {k + 1}"
    -- Step G14.1 (Y1): a deterministic binding that is a numeral reads the numeral.
    let some src := d.src
      | let (r, na, _) ← jaltRead sh dets chs owner (.det none d.succs) t₀
        return (r, na)
    if let some f := d.field then
      return ← jaddSuccs d.succs (← jfieldRead sh dets src f (← jdropSuccs owner d.succs t₀))
    return ← jsuccRead sh dets chs owner src d.succs t₀
  let (hc, hcargs) ← view t₀
  unless hc == ``Cleap.Std.N.L.hole do
    refuseP m!"an alternative of the shared choice {owner + 1} whose shared term does not read a \
      number hole:{indentExpr t₀}"
  let some i := hcargs.back? | refuseP m!"internal: a hole without an ID"
  let some p ← progRoot i | refuseP m!"a hole that is not on a root:{indentExpr t₀}"
  jset sh k { root := p, ty := mkCIdent ``Cleap.Std.N.L, isPair := false }
  return (← `(Cleap.Bridge.ChoiceBind.Reads.self _), ← `(KicsLean.BranchTerm.noAtom_hole _))

/-- `n` successors of the runtime term of binding `k`. -/
partial def jsuccRead (sh : IO.Ref (Array (Option JRoot))) (dets : Array (Option JDet))
    (chs : Array (Option JChoice)) (owner k n : Nat) (t₀ : Expr) : TermElabM (Term × Term) := do
  jaddSuccs n (← jbindingRead sh dets chs owner k (← jdropSuccs owner n t₀))

/-- `t₀` without its `n` successors. -/
partial def jdropSuccs (owner n : Nat) (t₀ : Expr) : MetaM Expr := do
  let mut t := t₀
  for _ in [0:n] do
    let (sc, sargs) ← view t
    unless sc == ``Cleap.Std.N.L.succ do
      refuseP m!"an alternative of the shared choice {owner + 1} whose shared term is not the successor \
        it reads:{indentExpr t₀}"
    let some t' := sargs.back? | refuseP m!"internal: a successor without an argument"
    t := t'
  return t

/-- The proofs for `n` successors of a term read by `r`. -/
partial def jaddSuccs (n : Nat) (r : Term × Term) : MetaM (Term × Term) := do
  let mut (r, na) := r
  for _ in [0:n] do
    r ← `(Cleap.Bridge.ChoiceBind.Reads.succ $r (fun _ => rfl))
    na ← `($(mkCIdent `Cleap.Bridge.DetTrack.noAtom_succ) $na)
  return (r, na)

/-- Step G10.1: the runtime term of one alternative of a shared choice, read as data (Y7): its
`Reads` proof, its no-atom proof and the roots of the decisions inside it (step G11.4), recording the
roots of the bindings it reads. -/
partial def jaltRead (sh : IO.Ref (Array (Option JRoot))) (dets : Array (Option JDet))
    (chs : Array (Option JChoice)) (k : Nat) (a : JAlt) (t₀ : Expr) :
    TermElabM (Term × Term × List (List Nat)) := do
  match a with
  | .det (some src) n =>
    let (r, na) ← jsuccRead sh dets chs k src n t₀
    return (r, na, [])
  | .det none n =>
    let (hc, _) ← view (← jdropSuccs k n t₀)
    unless hc == ``Cleap.Std.N.L.zero do
      refuseP m!"an alternative of the shared choice {k + 1} whose shared term is not the numeral \
        it reads:{indentExpr t₀}"
    let (r, na) ← jaddSuccs n (← `(Cleap.Bridge.ChoiceBind.Reads.zero), ← `(KicsLean.N.L.NoAtom.zero))
    return (r, na, [])
  | .failed =>
    let (hc, _) ← view t₀
    unless hc == ``Cleap.Std.N.L.fail || hc == ``KicsLean.NonDet.fail do
      refuseP m!"a failing alternative of the shared choice {k + 1} whose shared term is not a \
        failure:{indentExpr t₀}"
    return (← `(Cleap.Bridge.ChoiceBind.Reads.failed), ← `(KicsLean.N.L.NoAtom.fail), [])
  | .choice l r =>
    let (_, rs, pf, na) ← jnodeRead sh dets chs k ⟨l, r⟩ t₀
    return (pf, na, rs)

/-- One binary choice of a tree: its root, the roots of the tree from it, and the proofs. -/
partial def jnodeRead (sh : IO.Ref (Array (Option JRoot))) (dets : Array (Option JDet))
    (chs : Array (Option JChoice)) (k : Nat) (ch : JChoice) (tgt : Expr) :
    TermElabM (List Nat × List (List Nat) × Term × Term) := do
  unless tgt.isAppOfArity ``Cleap.choice2 5 do
    refuseP m!"a read of the shared choice {k + 1} whose shared term is not a binary choice:{indentExpr tgt}"
  let #[_, _, i, a, b] := tgt.getAppArgs
    | refuseP m!"internal: a binary choice without five arguments:{indentExpr tgt}"
  let some p ← progRoot i
    | refuseP m!"a read of the shared choice {k + 1} whose choice is not on a root:{indentExpr tgt}"
  let altOf (e : Expr) : TermElabM Expr := do
    let .lam _ _ body _ := e
      | refuseP m!"a read of the shared choice {k + 1} whose alternative is not suspended:{indentExpr tgt}"
    if body.hasLooseBVars then
      refuseP m!"a read of the shared choice {k + 1} whose alternative reads its suspension:{indentExpr tgt}"
    return body
  let (rA, nA, rsA) ← jaltRead sh dets chs k ch.left (← altOf a)
  let (rB, nB, rsB) ← jaltRead sh dets chs k ch.right (← altOf b)
  return (p, p :: (rsA ++ rsB), ← `(Cleap.Bridge.ChoiceBind.Reads.choice2 $rA $rB (fun _ => rfl)),
    ← `(Cleap.Bridge.ChoiceBind.noAtom_choice2 $nA $nB))

/-- **Step G10.1, the reader of a shared choice** (Y1, Y2, Y7): the target of a read of the choice
binding `k` must be the runtime choice `choice2 (.prog p) (fun _ => tA) (fun _ => tB)` on one root
`p` (kept unreduced by `reduceKeepChoice`), an alternative being a choice again where the source's is
(step G11.4); the shape is read as data (each component by a reader that returns it or refuses with a
reason). Records the tree's roots as the binding's (`jset`: a second read on other roots is refused),
and returns the `Reads` and no-atom proofs. -/
partial def jchoiceRead (sh : IO.Ref (Array (Option JRoot))) (dets : Array (Option JDet))
    (chs : Array (Option JChoice)) (k : Nat) (ch : JChoice) (tgt : Expr) :
    TermElabM (Term × Term) := do
  let (p, rs, pf, na) ← jnodeRead sh dets chs k ch tgt
  -- T4's mutant: a second read on a root of its own (caught by `jset`).
  let p := if logic.pairSource.mutantSplitChoiceRoot.get (← getOptions) && ((← sh.get)[k]?.join).isSome
    then p ++ [0] else p
  jset sh k { root := p, ty := mkCIdent ``Cleap.Std.N.L, isPair := false, reserved := rs }
  return (pf, na)

end

/-- Step G10.1: `Meta.reduce`, keeping each binary choice `Cleap.choice2 i a b` as a choice of its
reduced ID and alternatives, so that the reader of a shared choice sees it (`jchoiceRead`) and the
proof's term is the choice itself. The alternatives are reduced in the same way (step G11.4: a choice
inside an alternative is kept too). -/
partial def reduceKeepChoice (T : Expr) : MetaM Expr := do
  -- The outermost choices: a choice inside an alternative is met in the recursive call.
  let found ← IO.mkRef (#[] : Array Expr)
  let isChoice (e : Expr) : Bool := e.isAppOfArity ``Cleap.choice2 5 && !e.hasLooseBVars
  Meta.forEachExpr' T fun e => do
    if isChoice e then
      unless (← found.get).contains e do found.modify (·.push e)
      return false
    return true
  let apps ← found.get
  if apps.isEmpty then return ← Meta.reduce T
  let tys ← apps.mapM inferType
  withLocalDeclsDND (tys.mapIdx fun i ty => (Name.mkSimple s!"choice{i}", ty)) fun xs => do
    let T' := T.replace fun e => (apps.findIdx? (· == e)).bind (xs[·]?)
    let R ← Meta.reduce T'
    let red ← apps.mapM fun e => do
      let args := e.getAppArgs
      let alt (a : Expr) : MetaM Expr := lambdaTelescope a fun ys b => do
        mkLambdaFVars ys (← reduceKeepChoice b)
      return mkAppN e.getAppFn #[args[0]!, args[1]!, ← Meta.reduce args[2]!,
        ← alt args[3]!, ← alt args[4]!]
    return R.replaceFVars xs red

/-- **The reader of a number built in a field** (step G14.1, Y1): `0`, and successors of a number or of a
number variable. Its `DetT` proof, its `Reads` proof and its no-atom proof. A constant introduces no unknown;
a variable is read as its binding is (`jbindingRead`). -/
partial def jnumRead (sh : IO.Ref (Array (Option JRoot))) (nb : Nat) (dets : Array (Option JDet))
    (chs : Array (Option JChoice)) (src tgt : Expr) : TermElabM (Term × Term × Term) := do
  let (c, args) ← view src
  let (h, hargs) ← view tgt
  if c == ``Cleap.Source.Tm.nzero then
    unless h == ``Cleap.Std.N.L.zero do
      refuseP m!"the constant `0` against the target{indentExpr tgt}"
    return (← `(Cleap.Bridge.DetBind.DetT.nzero), ← `(Cleap.Bridge.ChoiceBind.Reads.zero),
      ← `(KicsLean.N.L.NoAtom.zero))
  if c == ``Cleap.Source.Tm.succ then
    unless h == ``Cleap.Std.N.L.succ do
      refuseP m!"a successor against the target{indentExpr tgt}"
    let (some e, some t) := (args.back?, hargs.back?)
      | refuseP m!"internal: a successor without an argument"
    let (d, r, na) ← jnumRead sh nb dets chs e t
    return (← `(Cleap.Bridge.DetBind.DetT.succ $d),
      ← `(Cleap.Bridge.ChoiceBind.Reads.succ $r (fun _ => rfl)), ← `(Cleap.Bridge.DetTrack.noAtom_succ $na))
  if c == ``Cleap.Source.Tm.var then
    let k := nb - 1 - (← varIdx args.back!)
    if ((dets[k]?.join).map (·.failed)).getD false then refuseFailing k
    let (r, na) ← jbindingRead sh dets chs k k tgt
    return (← `(Cleap.Bridge.DetBind.DetT.var _), r, na)
  -- Step G17 (T5): a projection of an unknown pair.
  if c == ``Cleap.Source.Tm.fst || c == ``Cleap.Source.Tm.snd then
    let some x := args.back? | refuseP m!"internal: a projection without an argument"
    let (vc, vargs) ← view x
    let some v := vargs.back? | refuseP m!"internal: a source term without an argument"
    unless vc == ``Cleap.Source.Tm.var do refuseP m!"a projection of `{tmName vc}`, not of a pair variable"
    let f := if c == ``Cleap.Source.Tm.fst then 0 else 1
    let (r, na) ← jfieldRead sh dets (nb - 1 - (← varIdx v)) f tgt
    return (← `(Cleap.Bridge.G16Guards.DetT.proj $(← projStx f) _), r, na)
  refuseP m!"the construct `{tmName c}` under a successor in a field: the joint route reads the successor \
    of a numeral or of a number variable (step G14.1)"

/-- **Test mutant (step G14.3, T6)**: a field that reads a `failed` binding is claimed to be an arbitrary
number, on a root of its own. Off by default; the tests set it to show that the proof is then refused. -/
register_option logic.pairSource.mutantFailedAsUnknown : Bool := {
  defValue := false
  descr := "(test mutant) #logic_pair_source reads a field that fails as an arbitrary number"
}

/-- **Test mutant (step G15.1, T2)**: the fields of a pair are exchanged in the result and not in the guard.
Off by default; the tests set it to show that the proof is then refused. -/
register_option logic.pairSource.mutantSwapResultFields : Bool := {
  defValue := false
  descr := "(test mutant) #logic_pair_source exchanges the fields of a pair in the result only"
}

/-- The result reader: soundness, completeness and no-atom syntax for a source result against its
target. -/
partial def jmatch (sh : IO.Ref (Array (Option JRoot))) (nb : Nat) (hq : List Nat → MetaM Term)
    (src tgt : Expr) (dets : Array (Option JDet) := #[])
    (hq' : List Nat → MetaM Term := fun _ => refuseP m!"internal: no typing of a number root")
    (chs : Array (Option JChoice) := #[]) : TermElabM (Term × Term × Term) := do
  let (c, args) ← view src
  let (h, hargs) ← view tgt
  if c == ``Cleap.Source.Tm.var then
    let k := nb - 1 - (← varIdx args.back!)
    -- Step G10.1 (Y1, Y2): a variable bound to a shared choice reads the one runtime choice the
    -- lifted program shares for it, on one decision root (`Reads.choice2`).
    if let some (some ch) := chs[k]? then
      let (r, na) ← jchoiceRead sh dets chs k ch tgt
      return (← `(Cleap.Bridge.ChoiceBind.FS.reads $r), ← `(Cleap.Bridge.ChoiceBind.FC.reads $r), na)
    -- Step G9.2 (D3, D4): a variable bound to a deterministic term reads the one runtime term the
    -- lifted program shares for it: `succ^k` of the hole of the earlier binding.
    -- Step G15.1: a second name of a pair is read as the pair, below.
    if let some d := (dets[k]?.join).filter (!·.pair) then
      if d.failed then
        if logic.pairSource.mutantFailedAsUnknown.get (← getOptions) then
          let t ← `((Cleap.Std.N.L.hole (.prog [99]) : Cleap.Std.N.L))
          return (← `(Cleap.Bridge.PairEnvKit.FS.var (t := $t) fun _ => rfl),
            ← `(Cleap.Bridge.PairEnvKit.FC.var (t := $t) fun _ => rfl), ← `(KicsLean.N.L.NoAtom.fail))
        refuseFailing k
      -- Step G14.1 (Y1): a numeral, or successors of one: the same number in each field that reads it.
      let some src := d.src
        | let (r, na) ← jbindingRead sh dets chs k k tgt
          return (← `(Cleap.Bridge.ChoiceBind.FS.reads $r), ← `(Cleap.Bridge.ChoiceBind.FC.reads $r), na)
      if d.field.isSome || (dets[src]?.join).isSome then
        let (r, na) ← jbindingRead sh dets chs k k tgt
        return (← `(Cleap.Bridge.ChoiceBind.FS.reads $r), ← `(Cleap.Bridge.ChoiceBind.FC.reads $r), na)
      let mut t := tgt
      for _ in [0:d.succs] do
        let (sc, sargs) ← view t
        unless sc == ``Cleap.Std.N.L.succ do
          refuseP m!"a deterministic binding whose shared term is not the successor it reads:{indentExpr tgt}"
        t := sargs.back!
      -- Step G10 (T3): a deterministic binding over a shared choice reads the choice's one value.
      if let some (some ch) := chs[src]? then
        let (r₀, na₀) ← jchoiceRead sh dets chs src ch t
        let mut r := r₀
        let mut na := na₀
        for _ in [0:d.succs] do
          r ← `(Cleap.Bridge.ChoiceBind.Reads.succ $r (fun _ => rfl))
          na ← `($(mkCIdent `Cleap.Bridge.DetTrack.noAtom_succ) $na)
        return (← `(Cleap.Bridge.ChoiceBind.FS.reads $r), ← `(Cleap.Bridge.ChoiceBind.FC.reads $r), na)
      let (hc, hcargs) ← view t
      unless hc == ``Cleap.Std.N.L.hole do
        refuseP m!"a deterministic binding whose shared term does not read a number hole:{indentExpr tgt}"
      let some p ← progRoot hcargs.back! | refuseP m!"a hole that is not on a root:{indentExpr tgt}"
      jset sh src { root := p, ty := mkCIdent ``Cleap.Std.N.L, isPair := false }
      let mut yv : Term ← `(Cleap.Source.Var.here)
      for _ in [0:nb - 1 - src] do yv ← `(Cleap.Source.Var.there $yv)
      let hS ← hq' p
      let mut tr ← `($(mkCIdent `Cleap.Bridge.DetTrack.Tracks.hole) (x := $yv) $hS (fun _ => rfl))
      let mut na ← `(KicsLean.BranchTerm.noAtom_hole _)
      for _ in [0:d.succs] do
        tr ← `($(mkCIdent `Cleap.Bridge.DetTrack.Tracks.succ) $tr)
        na ← `($(mkCIdent `Cleap.Bridge.DetTrack.noAtom_succ) $na)
      return (← `($(mkCIdent `Cleap.Bridge.DetTrack.FS.trackSelf) $tr (fun _ => rfl)),
        ← `($(mkCIdent `Cleap.Bridge.DetTrack.FC.trackSelf) $tr (fun _ => rfl)), na)
    if h == ``Prod.L.hole then
      let some p ← progRoot hargs.back! | refuseP m!"a pair hole that is not on a root:{indentExpr tgt}"
      unless ← isDefEq (← inferType src) (← mkAppM ``Cleap.Source.Tm #[args[0]!,
          ← mkAppM ``Cleap.Source.Ty.pair #[mkConst ``Cleap.Source.Ty.nat, mkConst ``Cleap.Source.Ty.nat]]) do
        refuseP m!"a pair variable that is not a pair of numbers (the joint route reads `nat × nat`)"
      jsetPair sh dets k { root := p, ty := ← pairNTy, isPair := true }
    else if h == ``Prod.L.mk then
      -- Step G15.1: the pair itself below its `match`, the pair of the two field holes.
      let field (i : Nat) (t : Expr) : MetaM (Option (List Nat)) := do
        let (hc, hcargs) ← view t
        unless hc == ``Cleap.Std.N.L.hole do return none
        let (ac, aargs) ← view hcargs.back!
        unless ac == ``KicsLean.ID.arg do return none
        unless (← natLit aargs[0]!) == i do return none
        progRoot aargs[1]!
      let p₁ ← field 0 hargs[hargs.size - 2]!
      let p₂ ← field 1 hargs.back!
      let some p := p₁ | refuseP m!"a pair variable whose target is not the pair of its two fields:{indentExpr tgt}"
      unless p₂ == some p do
        refuseP m!"a pair variable whose target is not the pair of its two fields:{indentExpr tgt}"
      jsetPair sh dets k { root := p, ty := ← pairNTy, isPair := true }
      let hqS ← hq p
      return (← `(Cleap.Bridge.G15Open.FS.rebuilt $hqS (fun _ => rfl)),
        ← `(Cleap.Bridge.G15Open.FC.rebuilt $hqS (fun _ => rfl)),
        ← `(Cleap.Std.ProdBranch.NoAtom.mk (KicsLean.BranchTerm.noAtom_hole _) (KicsLean.BranchTerm.noAtom_hole _)))
    else
      let some (_, α) := holeTable.find? (·.1 == h)
        | refuseP m!"a variable whose target is not a hole of the table or a pair hole:{indentExpr tgt}"
      let some p ← progRoot hargs.back! | refuseP m!"a hole that is not on a root:{indentExpr tgt}"
      jset sh k { root := p, ty := mkCIdent α, isPair := false }
    return (← `(Cleap.Bridge.PairEnvKit.FS.var fun _ => rfl),
      ← `(Cleap.Bridge.PairEnvKit.FC.var fun _ => rfl), ← `(KicsLean.BranchTerm.noAtom_hole _))
  if c == ``Cleap.Source.Tm.pair then
    unless h == ``Prod.L.mk do refuseP m!"a source pair whose target is not `mk`:{indentExpr tgt}"
    let (s₁, c₁, n₁) ← jmatch sh nb hq args[args.size - 2]! hargs[hargs.size - 2]! dets hq' chs
    let (s₂, c₂, n₂) ← jmatch sh nb hq args.back! hargs.back! dets hq' chs
    return (← `(Cleap.Bridge.PairEnvKit.FS.pair $s₁ $s₂), ← `(Cleap.Bridge.PairEnvKit.FC.pair $c₁ $c₂),
      ← `(Cleap.Std.ProdBranch.NoAtom.mk $n₁ $n₂))
  if c == ``Cleap.Source.Tm.fst || c == ``Cleap.Source.Tm.snd then
    let (vc, vargs) ← view args.back!
    unless vc == ``Cleap.Source.Tm.var do
      refuseP m!"a projection of `{tmName vc}`, not of a pair variable"
    let k := nb - 1 - (← varIdx vargs.back!)
    -- Step G8.1: the open projection of a pair hole (`Prod.L.fstO`, outside an atom operand) is
    -- the sole constructor's choice at the root around the field hole.
    let (h, hargs, opened) ← if h == ``Cleap.Std.N.L.choice then do
        let alts := hargs.back!
        unless alts.isLambda && !alts.bindingBody!.hasLooseBVars do
          refuseP m!"a projection whose target is a choice of more than the field hole:{indentExpr tgt}"
        let (h', hargs') ← view alts.bindingBody!
        unless ← isDefEq hargs[hargs.size - 2]! (← mkListLit (mkConst ``Nat) [mkNatLit 2]) do
          refuseP m!"a projection whose choice is not the pair's sole constructor:{indentExpr tgt}"
        -- Step G10.4 (Y7): the field's pair read as data, then compared.
        let some fieldPair ← fieldPairOf? hargs'.back!
          | refuseP m!"a projection whose choice is not on the field's pair:{indentExpr tgt}"
        unless ← isDefEq fieldPair hargs[hargs.size - 3]! do
          refuseP m!"a projection whose choice is not on the field's pair:{indentExpr tgt}"
        pure (h', hargs', true)
      else pure (h, hargs, false)
    unless h == ``Cleap.Std.N.L.hole do
      refuseP m!"a projection whose target is not a number hole:{indentExpr tgt}"
    let (ac, aargs) ← view hargs.back!
    unless ac == ``KicsLean.ID.arg do refuseP m!"a projection whose target is not a field ID"
    let idx ← natLit aargs[0]!
    let swap := logic.pairSource.mutantSwapResultFields.get (← getOptions)
    let want := if c == ``Cleap.Source.Tm.fst then 0 else 1
    unless swap || idx == want do refuseP m!"a projection against the other field's ID"
    let some p ← progRoot aargs[1]! | refuseP m!"a field of a pair that is not on a root"
    jsetPair sh dets k { root := p, ty := ← pairNTy, isPair := true }
    let pj ← if (c == ``Cleap.Source.Tm.fst) != swap then `(Cleap.Bridge.PairEnvAtom.Proj.fst)
      else `(Cleap.Bridge.PairEnvAtom.Proj.snd)
    let hqS ← hq p
    if opened then
      return (← `(Cleap.Bridge.PairEnvAtom.FS.projO $hqS (fun _ => rfl) $pj),
        ← `(Cleap.Bridge.PairEnvAtom.FC.projO $hqS (fun _ => rfl) $pj),
        ← `(Cleap.Bridge.PairEnvAtom.noAtom_sole_choice _ _))
    return (← `(Cleap.Bridge.PairEnvAtom.FS.proj $hqS (fun _ => rfl) $pj),
      ← `(Cleap.Bridge.PairEnvAtom.FC.proj $hqS (fun _ => rfl) $pj), ← `(KicsLean.BranchTerm.noAtom_hole _))
  -- Step G14.1 (Y1): a numeral, or a successor, built in the field.
  if c == ``Cleap.Source.Tm.nzero || c == ``Cleap.Source.Tm.succ then
    let (d, r, na) ← jnumRead sh nb dets chs src tgt
    return (← `(Cleap.Bridge.G14Numeral.FS.det $d $r), ← `(Cleap.Bridge.G14Numeral.FC.det $d $r), na)
  -- Step G11.1 (T4): a `failed` number in the result: a partial result, with no answers.
  if c == ``Cleap.Source.Tm.failed then
    unless h == ``Cleap.Std.N.L.fail || h == ``KicsLean.NonDet.fail do
      refuseP m!"a `failed` whose target is not a failure of numbers:{indentExpr tgt}"
    return (← `(Cleap.Bridge.PairEnvKit.FS.failed), ← `(Cleap.Bridge.PairEnvKit.FC.failed),
      ← `(KicsLean.N.L.NoAtom.fail))
  if c == ``Cleap.Source.Tm.let_ then
    -- Step G15.1: a `match` on a pair variable is a second name of the pair, not an unknown.
    let #[_, _, _, bound, _] := args | refuseP m!"internal: a source `let` of another form"
    let (boundC, _) ← view bound
    if boundC == ``Cleap.Source.Tm.var then
      refuseP m!"a `match` or a second name inside a field of the result (steps G15.1, G16: the joint route \
        reads one before the result)"
    refuseP m!"a private unknown in the result beside an atom guard (the joint route covers \
      shared roots only)"
  if c == ``Cleap.Source.Tm.guard then refuseP m!"a guard inside a field of the \
    result (the joint route reads the guards before the result)"
  refuseP m!"the construct `{tmName c}` in the result, outside the joint route (var, pair, proj, succ, \
    nzero, failed)"

/-- **A mutant of the emitter** (step V14, T3): drop the operands of the posted atom whose
coefficients cancel or are zero, as a simplifying emitter would. Off by default; the tests set it to
show that the generated route then fails (R3). -/
register_option logic.pairSource.mutantDropCancelled : Bool := {
  defValue := false
  descr := "(test mutant) #logic_pair_source drops cancelled atom operands"
}

/-- The elements of a literal list. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let (c, args) ← view e
  if c == ``List.nil then return #[]
  if c == ``List.cons then return #[args[1]!] ++ (← listElems args[2]!)
  refuseP m!"internal: not a literal list{indentExpr e}"

/-- **R4**: an atom reads a field only where the field's type has the owner's law for the atom's
reading (`AtomField`); a type whose holes realise every value is not assumed to have it. -/
def requireAtomField (α : Name) (k : Nat) (p : List Nat) : TermElabM Unit := do
  let ok ← try
      withoutErrToSorry do
        let ty ← elabType (← `(Cleap.Bridge.PairEnvAtom.AtomField $(mkCIdent α) _))
        synthesizeSyntheticMVarsNoPostponing
        pure (← synthInstance? ty).isSome
    catch _ => pure false
  unless ok do
    refuseP m!"an atom on field {k} of the pair on {p}, whose type `{α}` has holes that realise \
      every value but no law for the atom's reading (no `Cleap.Bridge.PairEnvAtom.AtomField` instance)"

/-- The mutant's simplification: the posted terms without those whose ID's coefficients sum to
zero. -/
def dropCancelled (posted : Array Expr) : MetaM Expr := do
  let mut parsed : Array (Expr × Int) := #[]
  for t in posted do
    let (_, a) ← view t
    let (ic, ia) ← view a.back!
    let c : Int ← if ic == ``Int.ofNat then pure (Int.ofNat (← natLit ia[0]!))
      else if ic == ``Int.negSucc then pure (Int.negSucc (← natLit ia[0]!))
      else refuseP m!"internal: not a literal integer{indentExpr a.back!}"
    parsed := parsed.push (a[a.size - 2]!, c)
  let mut keep : Array Expr := #[]
  for i in [0:posted.size] do
    let mut sum : Int := 0
    for j in [0:posted.size] do
      if ← isDefEq parsed[i]!.1 parsed[j]!.1 then sum := sum + parsed[j]!.2
    if sum != 0 then keep := keep.push posted[i]!
  let ty ← mkAppM ``Prod #[mkConst ``KicsLean.ID, mkConst ``Int]
  return keep.foldr (fun t acc => mkApp3 (mkConst ``List.cons [0]) ty t acc) (mkApp (mkConst ``List.nil [0]) ty)

/-- What the guard's reader gives `env_rule2` (step G11.1: apart from the other parts, since a query
may have no guard). -/
structure JGuard where
  ec : Term
  guardR : Term
  sG : Term
  cG : Term
  /-- The guard's identity in the program. -/
  gS : Term
  /-- The pair's root. -/
  root : List Nat
  text : String
  /-- The atom that the guard posts (step G17.2): `guardR` says that it is true. -/
  atom : Term

/-- **What a query with an unknown behind a guard needs besides** (step G17.2): the roots in scope in front of the first
guard. `JointParts.cR` is then an `RCX` over them, and doesn't keep the valuation. -/
structure JScope where
  roots : Term
  /-- `RCX S roots E e R` for what follows the first guard. -/
  reader : Term

/-- **The joint route's parts** (step G4; Fable's ruling 1f: share the builder, not declarations):
everything `env_rule2` takes, as syntax, with the fixed `source` statement and the lines of the
report. `#logic_pair_source` assembles them into `q.sourceA`; the graph requests of a public pair
(`Cleap.Bridge.GraphGen`) instantiate the reader theorems of `Cleap.Bridge.GraphPair` with the same
parts. With `shape := true` the key equation `q.guard_shape` is emitted; otherwise it must exist. -/
structure JointParts where
  stmt : Expr
  bs : Term
  /-- The guard's readers; `none` for a query without a guard (step G11.1). -/
  guard? : Option JGuard
  res : Term
  /-- The result term of the program, at every fuel, and that no atom is in it. -/
  target : Term
  noAtom : Term
  real : Term
  env : Term
  resultR : Term
  hP : Term
  hbs : Term
  hbc : Term
  sR : Term
  cR : Term
  nb : Nat
  /-- Each shared binding's realisation, outermost first (step G7: the graph's binders). -/
  binds : Array JRoot := #[]
  /-- The realisation of the first `i + 1` bindings, at `i` (step G7: the public prefix). -/
  realPrefix : Array Term := #[]
  /-- Whether the program at the root is a number guard (step G7). -/
  numResult : Bool := false
  /-- Step G15.1: the roots of the pairs the program opens before its guard, outermost first, from fuel 1 on
  and at fuel 0. Where there are any, `hP`'s right side says `n ≠ 0` first: the program is cut at fuel 0. -/
  opened : List (List Nat) := []
  openedCut : List (List Nat) := []
  /-- Step G17.2: for a query that binds an unknown behind a guard. -/
  scope? : Option JScope := none
  /-- The first fuel at which the program has its values: 1 where a `match` cuts it at fuel 0. -/
  start : Nat := 0
  report : MessageData

/-- Step G10.1 (Y7): the recogniser of a shared choice's alternatives and (steps G9.2, G14.1) of
deterministic bindings, as data: `succ^k nzero`
(`(none, k)`) or `succ^k (var v)` (`(some v, k)`, `v` the de Bruijn index). -/
partial def jaltOf? (e : Expr) : MetaM (Option (Option Nat × Nat)) := do
  let (c, args) ← view e
  if c == ``Cleap.Source.Tm.nzero then return some (none, 0)
  if c == ``Cleap.Source.Tm.var then
    let some v := args.back? | return none
    return some (some (← varIdx v), 0)
  if c == ``Cleap.Source.Tm.succ then
    let some a := args.back? | return none
    return (← jaltOf? a).map fun (v, k) => (v, k + 1)
  return none

/-- **The recogniser of a shared choice's alternatives** (steps G10.1, G11.4) for the binding `i`: the
tree of its binary choices, each alternative `succ^k 0`, `succ^k y` for an earlier number binding `y`,
or `failed`. -/
partial def jaltTree (i : Nat) (binds : Array Expr) (dets : Array (Option JDet)) (e : Expr) :
    MetaM JAlt := do
  let (ec, eargs) ← view e
  if ec == ``Cleap.Source.Tm.failed then return .failed
  if ec == ``Cleap.Source.Tm.choice then
    let #[_, _, ea, eb] := eargs | refuseP m!"internal: a choice without two alternatives"
    return .choice (← jaltTree i binds dets ea) (← jaltTree i binds dets eb)
  match ← jaltOf? e with
  | some (none, k) => return .det none k
  | some (some v, k) =>
    unless v < i do refuseP m!"internal: an alternative of the shared choice {i + 1} out of scope"
    if ((dets[i - 1 - v]?).join.map (·.failed)).getD false then
      refuseP m!"an alternative of the shared choice {i + 1} reads the `failed` binding {i - v}: \
        write `failed` as the alternative"
    return .det (some (i - 1 - v)) k
  | none =>
    refuseP m!"an alternative of the shared choice {i + 1}, `{tmName ec}`, is not recognised: \
      the joint route reads alternatives `succ^k 0` and `succ^k y`, `y` an earlier number binding, \
      `failed`, and choices among them (steps G10.1, G11.4)"

/-- Steps G10.1, G11.4: the tree of a recognised alternative as syntax (`ChoicePick.Alts`), the roots of
its decisions taken from `rs` in order; the roots left over are returned. -/
def jaltStx : JAlt → List (List Nat) → MetaM (Term × List (List Nat))
  | .det src n, rs => do
    let mut t : Term ← `(Cleap.Bridge.DetBind.DetT.nzero)
    if src.isSome then t ← `(Cleap.Bridge.DetBind.DetT.var _)
    for _ in [0:n] do t ← `(Cleap.Bridge.DetBind.DetT.succ $t)
    return (← `(Cleap.Bridge.ChoicePick.Alts.leaf $t), rs)
  | .failed, rs =>
    return (← `(Cleap.Bridge.ChoicePick.Alts.leaf Cleap.Bridge.DetBind.DetT.failed), rs)
  | .choice l r, p :: rs => do
    let (tl, rs) ← jaltStx l rs
    let (tr, rs) ← jaltStx r rs
    let ps : Array Term := (p.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
    return (← `(Cleap.Bridge.ChoicePick.Alts.node [$ps,*] $tl $tr), rs)
  | .choice .., [] => refuseP m!"internal: a choice with fewer roots than decisions"

/-- Step G9.2: the `DetT` proof of a recognised deterministic term `succ^k (var _)` or (step G14.1)
`succ^k 0`. -/
def jdetProof (d : JDet) : MetaM Term := do
  if d.failed then return ← `(Cleap.Bridge.DetBind.DetT.failed)
  let mut t : Term ← `(Cleap.Bridge.DetBind.DetT.nzero)
  if d.src.isSome then t ← `(Cleap.Bridge.DetBind.DetT.var _)
  if let some f := d.field then t ← `(Cleap.Bridge.G16Guards.DetT.proj $(← projStx f) _)
  for _ in [0:d.succs] do t ← `(Cleap.Bridge.DetBind.DetT.succ $t)
  return t

/-- **The numeral a binding is** (step G14.1): `k` for `succ^k 0`, and for successors of such a binding;
`none` for any other binding. `fuel` bounds the chain (each source is an earlier binding). -/
def numeralOf? (dets : Array (Option JDet)) (fuel k : Nat) : Option Nat :=
  match fuel, dets[k]?.join with
  | fuel + 1, some d =>
    if d.failed then none else
    match d.src with
    | none => some d.succs
    | some src => (numeralOf? dets fuel src).map (· + d.succs)
  | _, _ => none

/-- A literal integer. -/
def intLit (e : Expr) : MetaM Int := do
  let (c, args) ← view e
  let some a := args.back? | refuseP m!"internal: not a literal integer{indentExpr e}"
  if c == ``Int.ofNat then return .ofNat (← natLit a)
  if c == ``Int.negSucc then return .negSucc (← natLit a)
  refuseP m!"internal: not a literal integer{indentExpr e}"

/-- **The unknown a number binding stands for** (step G16, E6): a `free` number binding, or a field of the pair of
a `free` pair binding, by the binding that owns the pair. -/
structure Origin where
  bind : Nat
  field : Option Nat
  deriving BEq

/-- The recogniser of a named field (step G16, E6): `succ^k` of a projection of a variable, the variable (its de
Bruijn index), the field and `k`. -/
partial def jfieldOf? (e : Expr) : MetaM (Option (Nat × Nat × Nat)) := do
  let (c, args) ← view e
  let some a := args.back? | return none
  if c == ``Cleap.Source.Tm.succ then
    return (← jfieldOf? a).map fun (v, f, k) => (v, f, k + 1)
  unless c == ``Cleap.Source.Tm.fst || c == ``Cleap.Source.Tm.snd do return none
  let (vc, vargs) ← view a
  let some v := vargs.back? | return none
  unless vc == ``Cleap.Source.Tm.var do return none
  return some (← varIdx v, if c == ``Cleap.Source.Tm.fst then 0 else 1, 0)

/-- **What the program knows of a number binding** (steps G15.2, Y5; G16, E6): a numeral (`(none, n)`), or an
unknown with `n` successors on it; refused by name when it is neither. `fuel` bounds the chain. -/
def operandOf (dets : Array (Option JDet)) (chs : Array (Option JChoice)) (k₀ : Nat) :
    (fuel k : Nat) → MetaM (Option Origin × Nat)
  | 0, _ => refuseP m!"internal: a chain of bindings with no end"
  | fuel + 1, k => do
    if (chs[k]?.join).isSome then
      refuseP m!"an atom operand bound by the shared choice {k + 1} is not recognised (step G10.1: \
        the joint route reads a shared choice in the result only)"
    match dets[k]?.join with
    | none => return (some ⟨k, none⟩, 0)
    | some d =>
      if d.failed then
        refuseP m!"no result is left: an atom reads the `failed` binding {k₀ + 1}"
      match d.src with
      | none => return (none, d.succs)
      | some src =>
        if let some f := d.field then return (some ⟨pairOwner dets dets.size src, some f⟩, d.succs)
        let (o, n) ← operandOf dets chs k₀ fuel src
        return (o, n + d.succs)

/-- **An atom over numbers** (steps G15.2, Y5, Y6; G16.1, G16.3). Each operand is a number
binding: a numeral, an unknown (public or private, or a field of a pair, by any name), or successors of one
(`operandOf`). The atom's own projections are bindings in front of it. The program posts the
unknown ones, in order, and folds the known ones into the constant: both are checked here and again by the
proof (`G15Atom.atom_reader_nums`). An atom with no unknown is evaluated by that proof, whichever way it
comes out. A pair beside the guard changes nothing: the reader mentions only the fields that are operands. -/
def jguardNums (sh : IO.Ref (Array (Option JRoot))) (binds : Array Expr) (dets : Array (Option JDet))
    (chs : Array (Option JChoice)) (ec g gE CE : Expr) : TermElabM JGuard := do
  -- Step G16 (E6): the projections the atom reads are bindings of its own, each a named field.
  let mut g := g
  let mut binds := binds
  let mut dets := dets
  let mut fieldsS : Array Term := #[]
  repeat
    let (lc, largs) ← view g
    unless lc == ``Cleap.Source.Tm.let_ do break
    let #[_, _, _, b, t] := largs | refuseP m!"internal: a source `let` of another form"
    let some (v, f, k) ← jfieldOf? b | refuseP m!"internal: an atom's binding that is not a field"
    dets := dets.push (some { src := some (binds.size - 1 - v), succs := k, field := some f })
    binds := binds.push b
    fieldsS := fieldsS.push (← projStx f)
    g := t
  let nb := binds.size
  let (ac, aargs) ← view g
  unless ac == ``Cleap.Source.Tm.atom do
    refuseP m!"an atom guard whose condition is `{tmName ac}`, not an atom on a projection"
  let #[_, relE, opsE, constE] := aargs | refuseP m!"internal: an atom of another form"
  let ops ← listElems opsE
  let (_, ccargs) ← view CE
  let some atomE := ccargs.back? | refuseP m!"internal: a posted atom of another form"
  let (_, laargs) ← view atomE
  let #[tsE, kE, _] := laargs | refuseP m!"internal: a posted atom of another form"
  let posted ← listElems (← whnf tsE)
  let notPosted : MessageData := m!"the posted atom is not the source atom's value over its \
    numbers:{indentExpr atomE}"
  let mut sum : Int := 0
  let mut next := 0
  -- Per operand binding: the unknown's root and field, if any, and the number added to it.
  let mut known : Array (Nat × Option (List Nat × Option Nat) × Nat) := #[]
  let mut pairs : List (List Nat) := []
  for op in ops do
    let (_, oargs) ← view op
    let #[_, _, cE, xE] := oargs | refuseP m!"internal: an operand of another form"
    let k := nb - 1 - (← varIdx xE)
    let (src?, n) ← operandOf dets chs k (nb + 1) k
    sum := sum + (← intLit cE) * n
    match src? with
    | none => known := known.push (k, none, n)
    | some src =>
      let some t := posted[next]? | refuseP notPosted
      next := next + 1
      let (_, targs) ← view t
      let #[_, _, i, _] := targs | refuseP m!"internal: a posted term of another form"
      match src.field with
      | none =>
        let some r ← progRoot i | refuseP m!"the posted atom reads a number on an ID that is not a root"
        jset sh src.bind { root := r, ty := mkCIdent ``Cleap.Std.N.L, isPair := false }
        known := known.push (k, some (r, none), n)
      | some f =>
        let (ic, iargs) ← view i
        let #[idx, ri] := iargs | refuseP notPosted
        unless ic == ``KicsLean.ID.arg && (← natLit idx) == f do refuseP notPosted
        let some r ← progRoot ri | refuseP m!"a posted atom on a field of a pair that is not a root"
        requireAtomField ``Cleap.Std.N.L f r
        jset sh src.bind { root := r, ty := ← pairNTy, isPair := true }
        known := known.push (k, some (r, some f), n)
        unless pairs.contains r do pairs := pairs ++ [r]
  if pairs.length > 1 then
    refuseP m!"an atom on fields of two pairs (the joint route reads one pair per atom)"
  unless next == posted.size && (← intLit kE) == sum + (← intLit constE) do refuseP notPosted
  -- The operand table, by position of the context (innermost first), and the reads: by cases on the
  -- variable, each operand read in the environment by its kind.
  let rootS (r : List Nat) : MetaM Term := do
    let rl := (r.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
    `(KicsLean.ID.prog [$rl,*])
  let numS (n : Nat) : Term := Syntax.mkNumLit (toString n)
  let entries : Array Term ← (List.range nb).toArray.mapM fun o => do
    match known.find? (·.1 == nb - 1 - o) with
    | some (_, none, n) => `(some ⟨none, $(numS n)⟩)
    | some (_, some (r, none), n) => `(some ⟨some $(← rootS r), $(numS n)⟩)
    | some (_, some (r, some f), n) => `(some ⟨some (KicsLean.ID.arg $(numS f) $(← rootS r)), $(numS n)⟩)
    | none => `(none)
  let outerS ← `(Cleap.Bridge.G15Atom.operandL [$entries,*])
  let hσI := mkIdent `hσ
  let uI := mkIdent `u
  let oI := mkIdent `o
  let hI := mkIdent `h
  let mut readsTac ← `(tactic| cases $uI:ident)
  for k in [0:nb] do
    let bty ← whnf (← inferType binds[k]!)
    if (← whnf bty.appArg!).isConstOf ``Cleap.Source.Ty.nat then
      let hereT ← match known.find? (·.1 == k) with
        | none => `(tactic| cases $hI:ident)
        | some (_, none, _) => `(tactic| (cases $hI:ident; rfl))
        | some (_, some (_, f?), n) => do
          let mut pf ← match f? with
            | none => `(Cleap.Bridge.G15Atom.num_hole $hσI (by decide))
            | some f => `(Cleap.Bridge.G16Guards.num_field $hσI (by decide) $(← projStx f))
          for _ in [0:n] do pf ← `(Cleap.Bridge.G15Atom.num_succ $pf)
          `(tactic| (cases $hI:ident; exact $pf))
      readsTac ← `(tactic| cases $uI:ident with
        | here => $hereT:tactic
        | there $uI:ident => $readsTac:tactic)
    else
      readsTac ← `(tactic| cases $uI:ident with
        | there $uI:ident => $readsTac:tactic)
  let relS ← exprToSyntax relE
  let kS ← exprToSyntax kE
  let tsS ← exprToSyntax tsE
  let opsS ← exprToSyntax opsE
  let sumS ← exprToSyntax (toExpr sum)
  let mut pf ← `(Cleap.Bridge.G15Atom.atom_reader_nums (outer := $outerS) (ts := $tsS) (s := $sumS) (k := $kS)
    (by intro $uI:ident $oI:ident $hI:ident; $readsTac) $opsS rfl rfl $relS)
  for f in fieldsS.reverse do
    pf ← `(Cleap.Bridge.G16Guards.name_reader (Cleap.Bridge.G16Guards.DetT.proj $f _) $pf)
  let text := if ops.isEmpty then
      "an atom over constants only, evaluated (atom_reader_nums; keeps the realisation; step G15.2)"
    else
      let parts := known.toList.map fun (_, r?, n) => match r? with
        | none => s!"the numeral {n}"
        | some (r, none) => s!"the number on {r}{if n == 0 then "" else s!" and {n}"}"
        | some (_, some f) => s!"field {f}{if n == 0 then "" else s!" and {n}"}"
      match pairs with
      | [] => s!"an atom over the numbers [{", ".intercalate parts}], no field of a pair (atom_reader_nums; keeps the realisation; step G15.2)"
      | p :: _ => s!"an atom over the numbers [{", ".intercalate parts}], fields of the pair on {p} (atom_reader_nums, num_field; keeps the realisation; step G16)"
  return {
    ec := ← exprToSyntax ec
    guardR := ← `(fun _ σ => KicsLean.LinAtom.truth σ
      ⟨$tsS, $kS, Cleap.Bridge.PairEnvAtom.relOf $relS⟩ = true)
    sG := ← `(fun _ σ $hσI:ident ht => ($pf).mp ht)
    cG := ← `(fun _ σ $hσI:ident d => ($pf).mpr d)
    gS := ← exprToSyntax gE
    root := pairs.headD []
    text
    atom := ← `((⟨$tsS, $kS, Cleap.Bridge.PairEnvAtom.relOf $relS⟩ : KicsLean.LinAtom)) }

/-- Reads a guard of the body under `binds.size` bindings (see `JGuard`); `later` for one behind another. -/
def jguard (sh : IO.Ref (Array (Option JRoot))) (hq : List Nat → MetaM Term)
    (binds : Array Expr) (dets : Array (Option JDet)) (chs : Array (Option JChoice))
    (ec gE CE : Expr) (later : Bool := false) : TermElabM JGuard := do
  let nb := binds.size
  -- The source guard: `let y₁ := x.k₁; …; let yₘ := x.kₘ; atom r ops d` (V14.2: the projections
  -- the atom reads, bound in order; every operand one of them).
  let mut g := ec
  let mut ks : Array Name := #[]
  let mut xE? : Option (Expr × Nat) := none
  -- Step G16.3: whether the atom reads the pair by a second name too.
  let mut named := false
  repeat
    let (lc, largs) ← view g
    if lc != ``Cleap.Source.Tm.let_ then break
    let (pc, pargs) ← view largs[largs.size - 2]!
    unless pc == ``Cleap.Source.Tm.fst || pc == ``Cleap.Source.Tm.snd do
      refuseP m!"an atom on `{tmName pc}`, not on a projection of a pair variable"
    let (xc, xargs) ← view pargs.back!
    unless xc == ``Cleap.Source.Tm.var do
      refuseP m!"an atom on a projection of `{tmName xc}`, not of a pair variable"
    let i ← varIdx xargs.back!
    unless ks.size ≤ i do refuseP m!"an atom on a projection of a bound projection"
    match xE? with
    | none => xE? := some (xargs.back!, i)
    | some (_, i₀) =>
      unless i == i₀ + ks.size do
        if ks.size ≤ i && pairOwner dets nb (nb - 1 - (i - ks.size)) == pairOwner dets nb (nb - 1 - i₀) then
          named := true
        else
          refuseP m!"an atom on fields of two pairs (the joint route reads one pair per atom)"
    ks := ks.push pc
    g := largs.back!
  let some (xE, _) := xE? | return ← jguardNums sh binds dets chs ec g gE CE
  let kx := nb - 1 - (← varIdx xE)
  let (ac, aargs) ← view g
  unless ac == ``Cleap.Source.Tm.atom do
    refuseP m!"an atom guard whose body is `{tmName ac}`"
  let opsE := aargs[aargs.size - 2]!
  let relE := aargs[aargs.size - 3]!
  let constE := aargs.back!
  -- Step G7 (H3): **one operand representation**. Each operand is identified by its binder and
  -- path: a bound projection is the field `ks[i]` of the pair binding `kx`; any other variable is a
  -- number binding of the outer context (a scalar binder, path `[]`). Order and multiplicity are
  -- kept, a zero coefficient included (`opReps` follows `ops`). The proof path is chosen by one
  -- predicate on this representation: some operand is a scalar binder (Fable's ruling A on G7).
  let ops ← listElems opsE
  let mut opReps : Array (Nat × Option Name) := #[]
  for op in ops do
    let (_, oargs) ← view op
    let i ← varIdx oargs.back!
    if i < ks.size then opReps := opReps.push (kx, some ks[ks.size - 1 - i]!)
    else
      let k := nb - 1 - (i - ks.size)
      -- Step G16.1: a constant, or a named number, beside a field: the reader of an atom over numbers.
      if (dets[k]?.join).isSome then named := true
      if (chs[k]?.join).isSome then
        refuseP m!"an atom operand bound by the shared choice {k + 1} is not recognised (step G10.1: \
          the joint route reads a shared choice in the result only)"
      opReps := opReps.push (k, none)
  if named then return ← jguardNums sh binds dets chs ec ec gE CE
  let hasScalar := opReps.any (·.2.isNone)
  let single := !hasScalar && ks.size == 1 && ops.size == 1 &&
    !(logic.pairSource.mutantDropCancelled.get (← getOptions))
  -- The posted atom.
  let (cc, ccargs) ← view CE
  unless cc == ``KicsLean.Constraint.atom do refuseP m!"internal: not an atom guard"
  let (_, laargs) ← view ccargs.back!
  let tsE ← whnf laargs[0]!
  let posted ← listElems tsE
  -- The pair's root is read from the first operand on a field (step G7: the first operand may be a
  -- scalar binder).
  let some jF := opReps.findIdx? (·.2.isSome) | refuseP m!"internal: no operand on a field"
  unless posted.size == ops.size do
    refuseP m!"the posted atom's terms are not the source operands in order (none merged or \
      dropped, R3):{indentExpr tsE}"
  let some first := posted[jF]? | refuseP m!"a posted atom of no terms"
  let (_, prargs) ← view first
  let (ic, iargs) ← view prargs[prargs.size - 2]!
  unless ic == ``KicsLean.ID.arg do refuseP m!"a posted atom on an ID that is not a field of a root"
  let idx ← natLit iargs[0]!
  let some p ← progRoot iargs[1]! | refuseP m!"a posted atom on a field of a pair that is not a root"
  let pc := ks[0]!
  if single then
    unless posted.size == 1 do refuseP m!"a posted atom of two or more terms"
    let want := if pc == ``Cleap.Source.Tm.fst then 0 else 1
    unless idx == want do refuseP m!"the posted atom reads the other field"
  -- R4: each field the atom reads has the owner's law for the atom's reading.
  for k in ks.toList.eraseDups do
    requireAtomField ``Cleap.Std.N.L (if k == ``Cleap.Source.Tm.fst then 0 else 1) p
  let projS : Name → TermElabM Term := fun k => if k == ``Cleap.Source.Tm.fst then
      `(Cleap.Bridge.PairEnvAtom.Proj.fst) else `(Cleap.Bridge.PairEnvAtom.Proj.snd)
  let ksArr : Array Term ← ks.mapM projS
  let ksS ← `([$ksArr,*])
  let qS : Term ← `([$((p.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray),*])
  -- The scalar binders' roots, from the posted terms at their operands' positions (step G7).
  let mut scalarRoots : Array (Nat × List Nat) := #[]
  for j in [0:ops.size] do
    let (k, path?) := opReps[j]!
    if path?.isNone then
      let (_, targs) ← view posted[j]!
      let some r ← progRoot targs[targs.size - 2]!
        | refuseP m!"the posted atom reads a scalar binder on an ID that is not a root"
      match scalarRoots.find? (·.1 == k) with
      | some (_, r') =>
        unless r' == r do refuseP m!"the scalar binding {k + 1} is posted on two roots ({r'} and {r})"
      | none => scalarRoots := scalarRoots.push (k, r)
  -- `outerL`'s table: position `o` of the outer context (innermost first) is binding `nb - 1 - o`.
  let outerEntries : Array Term ← (List.range nb).toArray.mapM fun o => do
    match scalarRoots.find? (·.1 == nb - 1 - o) with
    | some (_, r) =>
      let rl := (r.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
      `(some (KicsLean.ID.prog [$rl,*]))
    | none => `(none)
  let outerS ← `(Cleap.Bridge.PairEnvAtomMixed.outerL [$outerEntries,*])
  -- R3 by a check: the posted terms are the source operands, in order, none merged or dropped.
  let tsUsed ← if logic.pairSource.mutantDropCancelled.get (← getOptions) then dropCancelled posted
    else pure tsE
  -- Step G8.2 (H4): one operand path. R3 always runs the function the proof consumes,
  -- `postedTermsM` (with no scalar binder its table is all `none`, `postedTermsM_none`).
  let opsTy ← inferType opsE
  let pt ← withoutErrToSorry do
    let opsES ← exprToSyntax opsE
    let opsTyS ← exprToSyntax opsTy
    let ptS ← `(Cleap.Bridge.PairEnvAtomMixed.postedTermsM $qS $outerS $ksS ($opsES : $opsTyS))
    let e ← elabTermEnsuringType ptS none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  unless ← withTransparency .all (isDefEq pt (← mkAppM ``Option.some #[tsUsed])) do
    refuseP m!"the posted atom's terms are not the source operands in order (none merged or \
      dropped, R3):{indentExpr tsUsed}"
  jsetPair sh dets kx { root := p, ty := ← pairNTy, isPair := true }
  for (k, r) in scalarRoots do jset sh k { root := r, ty := mkCIdent ``Cleap.Std.N.L, isPair := false }
  let ecS ← exprToSyntax ec
  let xS ← exprToSyntax xE
  let relS ← exprToSyntax relE
  let constS ← exprToSyntax constE
  let gS ← exprToSyntax gE
  let hqS ← hq p
  let tsS ← exprToSyntax tsUsed
  let opsS ← exprToSyntax opsE
  let guardMeaning ←
      `(fun _ σ => KicsLean.LinAtom.truth σ ⟨$tsS, $constS, Cleap.Bridge.PairEnvAtom.relOf $relS⟩ = true)
  -- The outer reads (step G7): per position of the outer context, by cases on the variable, a
  -- scalar binder's root read through the owner's laws (`scalar_read`); generated as a tactic, so
  -- no matcher of this module is emitted (Fable's ruling A).
  let hσI := mkIdent `hσ
  let uI := mkIdent `u
  let iI := mkIdent `i
  let hI := mkIdent `h
  let mut readsTac ← `(tactic| cases $uI:ident)
  for o' in [0:nb] do
    let o := nb - 1 - o'
    let k := nb - 1 - o
    let bty ← whnf (← inferType binds[k]!)
    let isNat := (← whnf bty.appArg!).isConstOf ``Cleap.Source.Ty.nat
    if isNat then
      let hereT ← if (scalarRoots.find? (·.1 == k)).isSome then
          `(tactic| (cases $hI:ident; exact Cleap.Bridge.PairEnvAtomMixed.scalar_read $hσI (by decide)))
        else `(tactic| cases $hI:ident)
      readsTac ← `(tactic| cases $uI:ident with
        | here => $hereT:tactic
        | there $uI:ident => $readsTac:tactic)
    else
      readsTac ← `(tactic| cases $uI:ident with
        | there $uI:ident => $readsTac:tactic)
  let readsS ← `((by intro $uI:ident $iI:ident $hI:ident; $readsTac))
  -- Step G8.2 (H4): one guard reader for every operand list, `GSAm`/`GCAm`; the older all-field
  -- readers (`GSA`, `GSAs`) are its corollaries (`Cleap.Bridge.PairEnvAtomMixed`).
  -- Step G16: behind a binding the environment is not a function applied to the valuation, so a later guard's
  -- reader is the same theorem at one environment (`fieldsS`, `fieldsC`).
  let gsa ← if later then
      `(fun _ σ $hσI:ident ht => Cleap.Bridge.G16Guards.fieldsS (x := $xS) (outer := $outerS) $hσI $hqS rfl
        $readsS $ksS $opsS rfl $relS $constS ht)
    else
      `(fun _ σ $hσI:ident ht => Cleap.Bridge.PairEnvAtomMixed.GSAm (α₁ := Cleap.Std.N.L)
        (α₂ := Cleap.Std.N.L) (x := $xS) (outer := $outerS) $hσI $hqS rfl $readsS $ksS $opsS rfl
        $relS $constS ht)
  let gca ← if later then
      `(fun _ σ $hσI:ident d => Cleap.Bridge.G16Guards.fieldsC (x := $xS) (outer := $outerS) $hσI $hqS rfl
        $readsS $ksS $opsS rfl $relS $constS d)
    else
      `(fun _ σ $hσI:ident d => Cleap.Bridge.PairEnvAtomMixed.GCAm (α₁ := Cleap.Std.N.L)
        (α₂ := Cleap.Std.N.L) (x := $xS) (outer := $outerS) $hσI $hqS rfl $readsS $ksS $opsS rfl
        $relS $constS d)
  let readText := String.intercalate ", " (← posted.toList.mapM fun t => do
    let (_, a) ← view t
    let (ic, ia) ← view a[a.size - 2]!
    if ic == ``KicsLean.ID.arg then
      let k ← natLit ia[0]!
      return if hasScalar then s!"field {k}" else toString k
    let some r ← progRoot a[a.size - 2]! | return "?"
    return s!"the number on {r}")
  let guardText := if single then
      s!"an atom on field {idx} of the pair on {p} (GSAm, GCAm; keeps the realisation)"
    else
      if hasScalar then
        s!"an atom of {ops.size} terms ({readText}; fields of the pair on {p}) (GSAm, GCAm; keeps the realisation)"
      else
      s!"an atom of {ops.size} terms on fields {readText} of the pair on {p} (GSAm, GCAm; keeps the realisation)"
  return { ec := ecS, guardR := guardMeaning, sG := gsa, cG := gca, gS, root := p, text := guardText
           atom := ← `((⟨$tsS, $constS, Cleap.Bridge.PairEnvAtom.relOf $relS⟩ : KicsLean.LinAtom)) }

/-- Step G10 (T2): the value of the `i`-th binding of `q`'s lifted program at fuel `0` and the
root supply, read from its `have` chain (`none` if there is no such binding). -/
def liftedBinding? (q : Name) (i : Nat) : MetaM (Option Expr) := do
  let some ci := (← getEnv).find? (q ++ `L) | return none
  let some v := ci.value? | return none
  let mut e ← instantiateLambda v #[mkNatLit 0, mkConst ``KicsLean.Supply.root]
  let mut vals : Array Expr := #[]
  repeat
    match e with
    | .letE _ _ val b _ => vals := vals.push val; e := b.instantiate1 val
    | .mdata _ b => e := b
    | _ => break
  return vals[i]?

/-- **The hole of an unread unknown behind a guard** (step G17.2): the bindings of the lifted program at fuel `0` and the
root supply, those inside its guards too, in their order; the `i`-th. -/
def innerBinding? (q : Name) (i : Nat) : MetaM (Option Expr) := do
  let some ci := (← getEnv).find? (q ++ `L) | return none
  let some v := ci.value? | return none
  let mut e ← instantiateLambda v #[mkNatLit 0, mkConst ``KicsLean.Supply.root]
  let mut vals : Array Expr := #[]
  repeat
    match e with
    | .letE _ _ val b _ => vals := vals.push val; e := b.instantiate1 val
    | .mdata _ b => e := b
    | .app _ a => e := a
    | .lam _ _ b _ => if b.hasLooseBVars then break else e := b
    | _ => break
  return vals[i]?

/-- **The realisation of an unread `free` binding** (step A8, Z3): the hole the lifted program
allocates for it, on its own root. No reader meets it, so it is read off the program's binding, as the
root of an unread shared choice is (step G10); that its root is typed and distinct from the others is
checked with theirs. An unread binding with no such hole is refused by name (Z1). -/
def unreadHole (q : Name) (i : Nat) : MetaM (List Nat × Name) := do
  let refuse' {α : Type} (why : MessageData) : MetaM α := do
    let n := ((← Cleap.Meta.PairGen.skeletonBinders q)[i]?).map (·.eraseMacroScopes)
    let what := match n with
      | some n => m!"`{n}` is never used"
      | none => m!"the shared binding {i + 1} is never used"
    refuseP m!"{what}, and {why}"
  let some v ← liftedBinding? q i | refuse' m!"the lifted program has no binding for it"
  let (h, args) ← view v
  let some i := args.back? | refuse' m!"its value in the program is not a hole"
  let some p ← progRoot i | refuse' m!"its value in the program is not a hole on a root"
  if h == ``Prod.L.hole then
    if ← isDefEq (← inferType v) (← mkAppM ``Prod.L #[mkConst ``Cleap.Std.N.L, mkConst ``Cleap.Std.N.L]) then
      return (p, h)
  match holeTable.find? (·.1 == h) with
  | some (_, α) => return (p, α)
  | none => refuse' m!"its type is not one of the table's ({holeTable.map (·.2)}, and a pair of numbers)"

/-- **The recogniser of a deterministic binding** (steps G9.2, G14.1, G15.1, G16): `failed`, a numeral, another
name of an unknown pair, successors of an earlier number binding, or successors of a field of an unknown pair.
`none` for a term of another form. It serves the bindings before the guards and those after one. -/
def jdetOf? (binds : Array Expr) (dets : Array (Option JDet)) (b : Expr) : MetaM (Option JDet) := do
  let i := binds.size
  let (bc, _) ← view b
  -- Step G9 (T2): `let z := failed`, a deterministic binding whose value is `⊥`.
  if bc == ``Cleap.Source.Tm.failed then return some { src := none, succs := 0, failed := true }
  -- Whether the binding `v` steps back is an unknown pair, or a name of one.
  let pairAt (v : Nat) : MetaM Unit := do
    let some bs := binds[i - 1 - v]? | refuseP m!"internal: a pair binding out of scope"
    let named := ((dets[i - 1 - v]?.join).map (·.pair)).getD false
    unless v < i && (named || (← view bs).1 == ``Cleap.Source.Tm.free) do
      refuseP m!"the shared binding {i + 1} names the pair {i - v}, which is not an unknown (step \
        G15.1: the joint route reads a second name of a `free` pair only)"
  if let some (v, f, k) ← jfieldOf? b then
    -- Step G16 (E6): a named field, the field's origin kept.
    pairAt v
    return some { src := some (i - 1 - v), succs := k, field := some f }
  match ← jaltOf? b with
  -- Step G14.1 (Y1): a numeral, one constant for every read.
  | some (none, k) => return some { src := none, succs := k }
  | some (some v, k) =>
    let bty ← whnf (← inferType b)
    if (← whnf bty.appArg!).isAppOf ``Cleap.Source.Ty.pair then
      -- Step G15.1 (Y2): another name of an unknown pair, from a `match` on it or a `let`.
      pairAt v
      return some { src := some (i - 1 - v), succs := 0, pair := true }
    let j := i - 1 - v
    let served := (dets[j]?.join).isNone || (numeralOf? dets i j).isSome ||
      ((dets[j]?.join).map (·.field.isSome)).getD false
    unless v < i && served do
      refuseP m!"the shared binding {i + 1} (`{tmName bc}`) is not recognised: the joint route \
        reads a deterministic binding of an earlier `free` binding, numeral or shared choice only \
        (steps G9.2, G10, G14.1)"
    return some { src := some j, succs := k }
  | none => return none

/-- **Test mutant (step G16, T2)**: the emitter reads the second guard of a query wrongly: `drop` leaves it out,
`swap` exchanges the atoms of the first two guards and keeps their identities, `sameId` gives it the first one's
identity. Empty by default; the tests set it to show that the key equation then refuses the query. -/
register_option logic.pairSource.mutantSecondGuard : String := {
  defValue := ""
  descr := "(test mutant) #logic_pair_source misreads the second guard: drop, swap or sameId"
}

/-- The layers as `mutantSecondGuard` reads them. -/
def mutateLayers (ls : Array SLayer) : MetaM (Array SLayer) := do
  let m := logic.pairSource.mutantSecondGuard.get (← getOptions)
  if m.isEmpty then return ls
  let at_ := (List.range ls.size).filter fun i => ((ls[i]?).bind (·.guard?)).isSome
  let (some i, some j) := (at_[0]?, at_[1]?) | return ls
  let (some (g₁, C₁), some (g₂, C₂)) := ((ls[i]?).bind (·.guard?), (ls[j]?).bind (·.guard?)) | return ls
  match m with
  | "drop" => return ls.extract 0 j ++ ls.extract (j + 1) ls.size
  | "swap" => return (ls.setIfInBounds i (.guard g₁ C₂)).setIfInBounds j (.guard g₂ C₁)
  | "sameId" => return ls.setIfInBounds j (.guard g₁ C₂)
  | _ => refuseP m!"the mutant of the second guard is `{m}`, not `drop`, `swap` or `sameId`"

/-- **What stands between the first guard and the result**, in the source's order (step G16): a guard, or a binding
of a deterministic term, with its proof. -/
inductive JItem where
  | guard (g : JGuard)
  | name (bound det : Term)
  /-- Step G17.2: the binding of an unknown, by its number. -/
  | unknown (k : Nat)

/-- The line of the report on the openings: which pairs, and where in the program (step G16, E4). -/
def openedText (ls : Array SLayer) (cut : Bool) : MetaM MessageData := do
  let mut behind := 0
  let mut places : Array String := #[]
  for l in ls do
    match l with
    | .guard .. => behind := behind + 1
    | .unknown _ => pure ()
    | .opening q _ => places := places.push s!"the pair on {q} {if behind == 0 then "before the guards" else s!"behind guard {behind}"}"
  let qs := (ls.filterMap (·.opening?)).toList
  if qs.isEmpty then return m!""
  let what := if ls.toList.dropWhile (·.opening?.isSome) |>.any (·.opening?.isSome) then
      m!"opened: {", ".intercalate places.toList}, by a choice with one alternative, its constructor"
    else m!"opened: the pairs on {qs}, each by a choice with one alternative, its constructor"
  if cut then
    let by_ := if ls.any (·.guard?.isSome) then "layered_value_cut; step G16" else "opened_value; step G15.1"
    return m!"{what}; the program is cut at fuel 0 and the same from fuel 1 on ({by_})\n"
  return m!"{what}; the program is the same at every fuel (step G16)\n"

/-- The lines of the report on the unknowns behind a guard (step G17.2): each root, and the guards that it stands
behind. -/
def unknownText (at_ : Array (Nat × List Nat)) : String :=
  String.join (at_.toList.map fun (n, r) =>
    s!"unknown: on {r}, bound behind guard {n}; fresh there, and read by no guard in front (step G17.2)\n")

/-- The lines of the report on the guards: one, or a list in the program's order with each guard's identity. -/
def guardsText (ls : Array SLayer) (texts : List String) : MetaM MessageData := do
  match texts with
  | [] => return m!"guard: none (nothing is posted or evaluated for it; step G11.1)"
  | [t] => return m!"guard: {t}"
  | _ =>
    let gs := (ls.filterMap (·.guard?)).toList
    let lines ← (texts.zip gs).zipIdx.mapM fun ((t, (g, _)), i) => do
      return s!"\n  {i + 1}. on {(← progRoot g).getD []}: {t}"
    return m!"guards: {texts.length}, each with its own identity, taken one at a time (step G16){String.join lines}"

/-- What the joint meaning says of a choice, for a pair result or a number one (step G15.1). -/
def soleTerm (numResult : Bool) : Term :=
  mkCIdent (if numResult then ``Cleap.Bridge.G15Open.soleN else ``Cleap.Bridge.G15Open.solePair)

def jointParts (q : Name) (P : Expr) (sp : Shape) (shape : Bool) :
    TermElabM JointParts := do
  let gC? := sp.guard?
  let T := sp.result
  let src ← Cleap.Bridge.Extract.ofDecl q
  let (stmt, _) ← Cleap.Meta.statementOf .source q P
  if gC?.isSome then
    unless stmt.isAppOf ``Cleap.Bridge.SourceLevelA do
      refuseP m!"an atom guard, but `{q}`'s fixed `source` statement is not joint"
  else
    -- Step G11.1 (Y1): a program without a guard posts no atom, so its reading is the binding one.
    unless stmt.isAppOf ``Cleap.Bridge.SourceLevel do
      refuseP m!"no guard, but `{q}`'s fixed `source` statement is not the binding one"
  -- "beside an atom guard", in a refusal of a query that has one.
  let beside := if gC?.isSome then " beside an atom guard" else ""
  -- The shared bindings: `free`, or (step G9.2) a recognised deterministic term over an earlier
  -- `free` number binding.
  let mut body := src
  let mut binds : Array Expr := #[]
  let mut dets : Array (Option JDet) := #[]
  let mut chs : Array (Option JChoice) := #[]
  repeat
    let (c, args) ← view body
    if c != ``Cleap.Source.Tm.let_ then break
    let b := args[args.size - 2]!
    let (bc, bargs) ← view b
    if bc == ``Cleap.Source.Tm.choice then
      -- Step G10.1 (Y8): a shared binary choice of two recognised alternatives of number type.
      let i := binds.size
      let bty ← whnf (← inferType b)
      unless (← whnf bty.appArg!).isConstOf ``Cleap.Source.Ty.nat do
        refuseP m!"the shared choice {i + 1} is not of number type: the joint route reads a binary \
          choice of numbers (step G10.1)"
      let #[_, _, ea, eb] := bargs
        | refuseP m!"internal: a choice without two alternatives"
      let l ← jaltTree i binds dets ea
      let r ← jaltTree i binds dets eb
      dets := dets.push none
      chs := chs.push (some ⟨l, r⟩)
    else if bc == ``Cleap.Source.Tm.free then
      dets := dets.push none
      chs := chs.push none
    else
      let some d ← jdetOf? binds dets b
        | refuseP m!"the shared binding {binds.size + 1}, whose term is `{tmName bc}`, is not \
            recognised{beside}: the joint route reads `free` bindings, deterministic \
            ones of the form `succ^k y` (step G9.2) or `succ^k 0` (step G14.1) and binary choices \
            (step G10.1)"
      dets := dets.push (some d)
      chs := chs.push none
    binds := binds.push b
    body := args.back!
  let nb := binds.size
  -- Step G11.1 (Y1): the guard is read when there is one; without one the body is the result.
  let (bc, bargs) ← view body
  unless (bc == ``Cleap.Source.Tm.guard) == gC?.isSome do
    refuseP m!"the source and the program disagree on the guard"
  let res := if gC?.isSome then bargs.back! else body
  -- The realisation.
  let sh ← IO.mkRef (Array.replicate nb (none : Option JRoot))
  let ctxS ← exprToSyntax (mkConst (q ++ `ctx))
  let hq : List Nat → MetaM Term := fun r => do
    let rl := (r.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
    `((by decide : $ctxS [$rl,*] = some (.data (.prod .nat .nat))))
  let TR ← reduceKeepChoice T
  let hqN : List Nat → MetaM Term := fun r => do
    let rl := (r.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
    `((by decide : $ctxS [$rl,*] = some (.data .nat)))
  let guard? ← gC?.mapM fun (gE, CE) => jguard sh hq binds dets chs bargs[bargs.size - 2]! gE CE
  -- Step G16 (E1): the guards behind the first one, taken off one at a time, each with its own identity (E3), and
  -- the bindings between them: another name of a pair (a `match` on it), of a field, or of a number. The bindings
  -- before the guards keep their numbers, so a root found here is the one found there.
  let mut layers ← if gC?.isSome then mutateLayers sp.layers else pure sp.layers
  let mut later := (sp.layers.filterMap (·.guard?)).toList.drop 1
  let mut items : Array JItem := #[]
  let mut inner := res
  let mut binds' := binds
  let mut dets' := dets
  let mut chs' := chs
  if gC?.isSome then
    repeat
      let (c, args) ← view inner
      if c == ``Cleap.Source.Tm.let_ then
        let #[_, _, _, b, t] := args | refuseP m!"internal: a source `let` of another form"
        let (bc, _) ← view b
        if bc == ``Cleap.Source.Tm.choice then
          refuseP m!"a shared choice bound behind a guard: the joint route reads names and unknowns there (steps \
            G16, G17)"
        sh.modify (·.push none)
        if bc == ``Cleap.Source.Tm.free then
          -- Step G17.2 (E6): an unknown bound here, behind the guards read so far.
          items := items.push (.unknown binds'.size)
          binds' := binds'.push b
          dets' := dets'.push none
          chs' := chs'.push none
          inner := t
          continue
        let some d ← jdetOf? binds' dets' b
          | refuseP m!"a binding after a guard whose term is `{tmName bc}`: the joint route reads another name of a \
              pair, of a field or of a number there (step G16)"
        binds' := binds'.push b
        dets' := dets'.push (some d)
        chs' := chs'.push none
        items := items.push (.name (← exprToSyntax b) (← jdetProof d))
        inner := t
      else if c == ``Cleap.Source.Tm.guard then
        let #[_, _, ec, t] := args | refuseP m!"internal: a source guard of another form"
        let (gE, CE) :: gs := later | do
          -- A guard whose operand fails is a failure in the program, and not a guard (step G14.3, Y5).
          let (h, _) ← view T
          if h == ``Prod.L.fail || h == ``Cleap.Std.N.L.fail then
            refuseP m!"no result is left: the program fails where its next guard would post"
          refuseP m!"the source and the program disagree on the guards"
        later := gs
        items := items.push (.guard (← jguard sh hq binds' dets' chs' ec gE CE (later := true)))
        inner := t
      else break
    unless later.isEmpty do refuseP m!"the source and the program disagree on the guards"
  let (fsR, fcR, naR) ← jmatch sh binds'.size hq inner TR dets' hqN chs'
  -- Step G10 (T2): a shared choice the result never reads still consumes its root (Y1): read it
  -- from the binding's value in the lifted program.
  for i in [0:nb] do
    if let some (some ch) := chs[i]? then
      if (← sh.get)[i]!.isNone then
        let some v ← liftedBinding? q i
          | refuseP m!"the shared choice {i + 1} is unread and the lifted program has no binding for it"
        let _ ← jchoiceRead sh dets chs i ch (← reduceKeepChoice v)
  -- Step A8 (Z2, Z3): an unread `free` binding keeps the root the program allocates for it.
  for i in [0:nb] do
    if (← sh.get)[i]!.isNone && (dets[i]?.join).isNone then
      let (p, α) ← unreadHole q i
      jset sh i { root := p, ty := ← holeTyStx α, isPair := α == ``Prod.L.hole }
  -- Step G17.2 (E6): each unknown behind a guard has a root, its own.
  let mut innerJ : Array (Nat × JRoot) := #[]
  for item in items do
    let .unknown k := item | continue
    if ((← sh.get)[k]?.join).isNone then
      let unread : MetaM (List Nat × Name) := do
        let what := m!"the unknown bound behind a guard as binding {k + 1} is never used"
        let some v ← innerBinding? q k | refuseP m!"{what}, and the lifted program has no binding for it"
        let (h, args) ← view v
        let some i := args.back? | refuseP m!"{what}, and its value in the program is not a hole"
        let some p ← progRoot i | refuseP m!"{what}, and its value in the program is not a hole on a root"
        if h == ``Prod.L.hole then return (p, h)
        let some (_, α) := holeTable.find? (·.1 == h) | refuseP m!"{what}, and its type is not one of the table's"
        return (p, α)
      let (p, α) ← unread
      jset sh k { root := p, ty := ← holeTyStx α, isPair := α == ``Prod.L.hole }
    let some jr := (← sh.get)[k]?.join | refuseP m!"internal: an unknown behind a guard without a root"
    innerJ := innerJ.push (k, jr)
  -- Step G9.2: a deterministic binding has no root (a read of it fixed its source's root above).
  for i in [0:nb] do
    if (dets[i]?.join).isSome then
      let s ← sh.get
      if s[i]!.isSome then refuseP m!"internal: the deterministic binding {i + 1} has a root"
      let some (some d) := dets[i]? | refuseP m!"internal: no deterministic binding {i + 1}"
      let detTm := some (← exprToSyntax binds[i]!, ← jdetProof d)
      sh.set (s.set! i (some
        { root := [], ty := ← if d.pair then pairNTy else pure (mkCIdent ``Cleap.Std.N.L), isPair := d.pair,
          det := true, detTm }))
    if let some (some ch) := chs[i]? then
      let s ← sh.get
      let some jr := s[i]! | refuseP m!"internal: the shared choice {i + 1} has no root"
      let (alts, rest) ← jaltStx (.choice ch.left ch.right) jr.reserved
      unless rest.isEmpty do refuseP m!"internal: the shared choice {i + 1} has more roots than decisions"
      sh.set (s.set! i (some { jr with choiceTm := some (← exprToSyntax binds[i]!, alts) }))
  let s ← sh.get
  -- Step G15.1 (Y1), the evidence that a choice with one alternative opens an unknown pair: its identity
  -- is the root of a pair binding of the source, each choice of another binding, in their order.
  let mut names : List (List Nat) := []
  for i in [0:nb] do
    if let some jr := s[pairOwner dets nb i]! then
      if jr.isPair && !jr.det then names := names ++ [jr.root]
  names := names ++ (innerJ.toList.filter (·.2.isPair)).map (·.2.root)
  let openings := (sp.layers.filterMap (·.opening?)).toList
  unless openings.all names.contains do
    refuseP m!"a choice with one alternative on one of {openings} that is not the opening of an unknown \
      pair of the source (whose pairs, by their bindings, are on {names}): nothing says that its \
      alternative is always taken (step G15.1)"
  -- Step G17.2 (E8): the unknowns behind a guard, in the list of layers, after the guard that they stand behind.
  let mut behind := 1
  let mut at_ : Array (Nat × List Nat) := #[]
  for item in items do
    match item with
    | .guard _ => behind := behind + 1
    | .name .. => pure ()
    | .unknown k => if let some (_, jr) := innerJ.find? (·.1 == k) then at_ := at_.push (behind, jr.root)
  if !at_.isEmpty then
    let mut ls : Array SLayer := #[]
    let mut n := 0
    for l in layers do
      ls := ls.push l
      if l.guard?.isSome then
        n := n + 1
        for (m, r) in at_ do if m == n then ls := ls.push (.unknown r)
    layers := ls
  let mut bsE := Lean.mkConst ``Cleap.Bridge.PairEnv.Binds.nil
  let mut R ← `(Cleap.Bridge.PairEnvKit.Real.nil)
  let mut jrs : Array JRoot := #[]
  let mut prefixes : Array Term := #[]
  for i in [0:nb] do
    bsE ← mkAppM ``Cleap.Bridge.PairEnv.Binds.snoc #[bsE, binds[i]!]
    let some jr := s[i]! | refuseP m!"internal: an unrealised binding"
    let pl := (jr.root.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
    if let some (some d) := dets[i]? then
      R ← `(Cleap.Bridge.PairEnvKit.Real.det $R $(← exprToSyntax binds[i]!) _ $(← jdetProof d))
    else if let some (e, alts) := jr.choiceTm then
      R ← `(Cleap.Bridge.PairEnvKit.Real.tree $R (e := $e) $alts)
    else
      R ← `(Cleap.Bridge.PairEnvKit.Real.free (α := $(jr.ty)) $R [$pl,*])
    jrs := jrs.push jr
    prefixes := prefixes.push (← `(($R : Cleap.Bridge.PairEnvKit.Real $(← exprToSyntax bsE))))
  let bsS ← exprToSyntax bsE
  R ← `(($R : Cleap.Bridge.PairEnvKit.Real $bsS))
  let resS ← exprToSyntax res
  let TS ← exprToSyntax TR
  let hbc ← `(Cleap.Bridge.PairEnvKit.hbc_of $R (by decide) (by decide))
  -- The key equation (J3): emitted per query with a guard; without one it is part of the proof.
  let root := Lean.mkConst ``KicsLean.Supply.root
  let t0 ← whnf (mkApp2 P (mkNatLit 0) root)
  -- Step G7 (Fable's ruling B): a number result, the program at the root `N.L.guard g (.atom a) t`.
  let numResult := (← whnf (← inferType t0)).isAppOf ``Cleap.Std.N.L
  let opens := !sp.opened.isEmpty
  let sole := soleTerm numResult
  let qsS ← exprToSyntax (toExpr sp.opened)
  let qs₀S ← exprToSyntax (toExpr sp.openedCut)
  let PS ← exprToSyntax P
  -- Step G15.1: the program at every fuel but 0 is the body below its openings; at fuel 0 it is cut.
  let cutS ← `((rfl : $PS 0 KicsLean.Supply.root = Cleap.Bridge.G15Open.openAt $qs₀S KicsLean.NonDet.cut))
  let rootsS (rs : List (List Nat)) : TermElabM Term := do
    let ts : Array Term ← rs.toArray.mapM fun r => exprToSyntax (toExpr r)
    `([$ts,*])
  let mut frontRoots : List (List Nat) := []
  for i in [0:nb] do
    if let some jr := s[i]! then
      unless jr.det do frontRoots := frontRoots ++ (if jr.choiceTm.isSome then jr.reserved else [jr.root])
  let (resultR, sR, cR, scope?) ← if items.isEmpty then
      pure (← `(fun _ σ w => KicsLean.Instance σ $TS w), ← `(fun _ σ w hσ i => $fsR σ w hσ i),
        ← `(fun _ σ w hσ d => $fcR σ w hσ d), none)
    else do
    -- Step G16 (E1): the readers of what follows the first guard, built from the result outwards.
    let mut Rel ← `(fun σ w => KicsLean.Instance σ $TS w)
    let mut s' := fsR
    let mut c' := fcR
    for item in items.reverse do
      match item with
      | .guard g =>
        Rel ← `(fun σ w => $(g.guardR) 0 σ ∧ $Rel σ w)
        s' ← `(Cleap.Bridge.G16Guards.RS.guard (G := $(g.guardR)) $(g.sG) $s')
        c' ← `(Cleap.Bridge.G16Guards.RC.guard (G := $(g.guardR)) $(g.cG) $c')
      | .name _ d =>
        s' ← `(Cleap.Bridge.G16Guards.RS.name $d $s')
        c' ← `(Cleap.Bridge.G16Guards.RC.name $d $c')
      | .unknown k =>
        let some (_, jr) := innerJ.find? (·.1 == k) | refuseP m!"internal: an unknown behind a guard without a root"
        s' ← `(Cleap.Bridge.G17Unknown.RS.unknown (α' := $(jr.ty)) $(← exprToSyntax (toExpr jr.root)) $s')
    let envR ← `(Cleap.Bridge.PairEnvKit.Real.env $R)
    let sR ← `(fun _ => (show Cleap.Bridge.G16Guards.RS $ctxS $envR $resS $Rel from $s'))
    if innerJ.isEmpty then
      pure (← `(fun _ => $Rel), sR, ← `(fun _ => (show Cleap.Bridge.G16Guards.RC $ctxS $envR $resS $Rel from $c')), none)
    else do
    -- Step G17.2 (E6): the completeness readers keep the roots in scope. Each unknown's root is fresh for the roots in
    -- front of it, and each guard reads roots in scope only; `decide` checks both, and the refusals here name them.
    let mut X := frontRoots
    let mut hE ← `(Cleap.Bridge.PairEnvKit.env_reads (X := $(← rootsS X)) $R (by decide))
    let mut steps : Array (Term → TermElabM Term) := #[]
    for item in items do
      match item with
      | .guard g =>
        let atS := g.atom
        steps := steps.push fun c => `(Cleap.Bridge.G17Unknown.RCX.guard (G := $(g.guardR))
          (Cleap.Bridge.G17Unknown.GReads.atom $atS (by decide)) $(g.cG) $c)
      | .name b d =>
        steps := steps.push fun c => `(Cleap.Bridge.G17Unknown.RCX.name $d $c)
        hE ← `(Cleap.Bridge.G17Unknown.EReads.name (b := $b) $d $hE)
      | .unknown k =>
        let some (_, jr) := innerJ.find? (·.1 == k) | refuseP m!"internal: an unknown behind a guard without a root"
        if X.contains jr.root then
          refuseP m!"the unknown bound behind a guard as binding {k + 1} is on the root {jr.root}, which is in scope \
            in front of it: its identity has to be fresh (step G17.2)"
        let pS ← exprToSyntax (toExpr jr.root)
        let hE₀ := hE
        steps := steps.push fun c => `(Cleap.Bridge.G17Unknown.RCX.unknown (α' := $(jr.ty)) $pS $hE₀ (by decide)
          (by decide) $c)
        X := jr.root :: X
        hE ← `(Cleap.Bridge.G17Unknown.EReads.unknown (α' := $(jr.ty)) (p := $pS)
          (Cleap.Bridge.G17Unknown.EReads.mono (fun _ h => List.mem_cons_of_mem _ h) $hE) (List.mem_cons_self))
    let mut c ← `(Cleap.Bridge.G17Unknown.RCX.of_keep $fcR)
    for f in steps.reverse do c ← f c
    let X₀ ← rootsS frontRoots
    let reader ← `((show Cleap.Bridge.G17Unknown.RCX $ctxS $X₀ $envR $resS $Rel from $c))
    pure (← `(fun _ => $Rel), sR, ← `(fun _ => $reader), some ({ roots := X₀, reader } : JScope))
  let layerS (l : SLayer) : TermElabM Term := do
    match l with
    | .opening q forced =>
      if forced then `(Cleap.Bridge.G16Guards.Layer.forced $(← exprToSyntax (toExpr q)))
      else `(Cleap.Bridge.G16Guards.Layer.opening $(← exprToSyntax (toExpr q)))
    | .unknown q => `(Cleap.Bridge.G16Guards.Layer.unknown $(← exprToSyntax (toExpr q)))
    | .guard g C =>
      let some a := (← whnf C).getAppArgs.back? | refuseP m!"internal: a posted atom of another form"
      `(Cleap.Bridge.G16Guards.Layer.guard $(← exprToSyntax (← Meta.reduce g)) $(← exprToSyntax (← Meta.reduce a)))
  let layerTs ← layers.mapM layerS
  let layersS ← `([$layerTs,*])
  let layerCutTs ← (sp.cut?.getD #[]).mapM layerS
  let layersCutS ← `([$layerCutTs,*])
  -- The program's own layers decide it, so that a mutant that drops one is held against the key equation too.
  let layered := sp.isLayered || { sp with layers }.isLayered
  let (guard?, hPS, sR, keyText) ← match guard? with
  | some g => do
    let shapeTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      let term (stx : Term) : TermElabM Expr := withoutErrToSorry do
        let e ← elabTermEnsuringType stx (← inferType t0)
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let fuel ← if sp.cut?.isSome then mkAppM ``Nat.succ #[n] else pure n
      let rhs ← if layered then term (← `(Cleap.Bridge.G16Guards.below $layersS $TS))
        else if opens then term (← `(Cleap.Bridge.G15Open.openAt $qsS $(← exprToSyntax sp.body)))
        else pure t0
      mkForallFVars #[n] (← mkEq (mkApp2 P fuel root) rhs)
    let shapePf ← try
        withoutErrToSorry do
          let e ← elabTermEnsuringType (← `(fun n => Nat.casesOn n rfl fun _ => rfl)) shapeTy
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
      catch ex =>
        let m := logic.pairSource.mutantSecondGuard.get (← getOptions)
        unless m.isEmpty do
          refuseP m!"the mutant `mutantSecondGuard` ({m}) misreads the second guard, and the key equation of the \
            program's guards is refused"
        refuseP m!"the program is not the same guard at every fuel: {ex.toMessageData}"
    let shapeName := q ++ `guard_shape
    if shape then
      addGenTheorem shapeName shapeTy shapePf
      Cleap.Meta.recordDeclOrigin shapeName cmdName
    else
      let some ci := (← getEnv).find? shapeName
        | refuseP m!"`{shapeName}` is missing: run `#logic_pair_source {q}` first"
      unless ← isDefEq ci.type shapeTy do
        refuseP m!"`{shapeName}` does not state the program's guard at every fuel"
    let shapeId := mkCIdent shapeName
    -- Step G16 (E1): one guard is the list of one; the first guard's condition and the rest are read off the layers.
    if sp.cut?.isSome then
      let hPS ← `(Cleap.Bridge.G16Guards.layered_value_cut $sole (P := $PS) (t := $TS) (ls₀ := $layersCutS)
        (ls := $layersS) (G := $(g.guardR) 0) (R := $resultR 0)
        rfl $shapeId (by decide) (by decide) $naR (fun _ _ => Iff.rfl))
      -- The guard's reader says that the fuel is not 0; soundness drops that part.
      let g := { g with
        guardR := ← `(fun n σ => n ≠ 0 ∧ $(g.guardR) 0 σ)
        sG := ← `(fun n σ hσ h => $(g.sG) n σ hσ h.2) }
      pure (some g, hPS, sR, m!"key: {shapeName}; ")
    else
    -- The one guard of a program without another layer keeps its own lemma: the proofs that hand-written targets are
    -- compared with (`#compare_target`) stay what they were.
    let hPS ← if layers.size == 1 then
        `(fun n σ w _ => by
          show KicsLean.JointSem.semA σ ($(mkCIdent (q ++ `L)) n KicsLean.Supply.root) = _ ↔ _
          rw [$shapeId:ident n]
          exact $(mkCIdent (if numResult then ``Cleap.Bridge.PairEnvAtomMixed.guard_atom_value_n
            else ``Cleap.Bridge.PairEnvAtom.guard_atom_value)) σ $(g.gS) _ $naR w)
      else `(Cleap.Bridge.G16Guards.layered_value $sole (P := $PS) (t := $TS)
        (ls := $layersS) (G := $(g.guardR) 0) (R := $resultR 0)
        $shapeId (by decide) $naR (fun _ _ => Iff.rfl))
    pure (some g, hPS, sR, m!"key: {shapeName}; ")
  | none =>
    if opens then
      pure (none, ← `(Cleap.Bridge.G15Open.opened_result $sole (P := $PS) (t := $TS) (qs₀ := $qs₀S) (qs := $qsS) $cutS
        (by intro n; cases n <;> rfl) (by decide) (by decide) $naR),
        ← `(fun n σ w hσ (h : n ≠ 0 ∧ $resultR n σ w) => $sR n σ w hσ h.2), m!"")
    else
    -- The program is the result term `t` at every fuel: nothing is posted, and nothing else is read.
    pure (none, ← `($(mkCIdent `Cleap.Bridge.Graph.semA_noGuard) (P := $PS) (t := $TS)
      (by intro n; cases n <;> rfl) $naR), sR, m!"")
  let realText := String.intercalate ", " <| (List.range nb).map fun i =>
    match s[i]! with
    | some jr =>
      match dets[i]? with
      | some (some d) =>
        if d.pair then s!"binding {i + 1}: another name of the pair {pairOwner dets nb i + 1} (its one root; step G15.1)" else
        if d.failed then s!"binding {i + 1}: `failed`, unread (the value ⊥, `Real.det` with `DetT.failed`; step G9, T2)" else
        match d.src with
        | some src =>
          if let some f := d.field then s!"binding {i + 1}: deterministic, {String.join (List.replicate d.succs "succ ")}of field {f} of the pair {pairOwner dets nb src + 1} (one shared term, `Real.det` with `DetT.proj`; step G16)" else
          s!"binding {i + 1}: deterministic, {String.join (List.replicate d.succs "succ ")}of binding {src + 1} (one shared term, `Real.det`; step G9.2)"
        | none => s!"binding {i + 1}: the numeral {d.succs}, no unknown (`Real.det`; step G14.1)"
      | _ =>
        if jr.reserved.length > 1 then
          s!"binding {i + 1}: a shared choice of {jr.reserved.length + 1} alternatives, a tree of {jr.reserved.length} binary decisions on {jr.reserved} for every read (`Real.tree`; step G11.4)"
        else if jr.choiceTm.isSome then
          s!"binding {i + 1}: a shared choice of two alternatives, one decision on {jr.root} for every read (`Real.choice`; step G10.1)"
        else s!"binding {i + 1}: free, the {if jr.isPair then "pair " else ""}hole on {jr.root}"
    | none => ""
  return {
    stmt, bs := bsS, res := resS, real := R, guard?, target := TS, noAtom := naR
    env := ← `(fun _ => Cleap.Bridge.PairEnvKit.Real.env $R)
    resultR
    hP := hPS
    hbs := ← `(Cleap.Bridge.PairEnvKit.hbs_of $R)
    hbc := ← `(fun ρ _ hb _ _ => $hbc ρ hb)
    sR
    cR
    nb := nb
    binds := jrs
    realPrefix := prefixes
    numResult := numResult
    opened := if sp.cut?.isSome then openings else []
    openedCut := sp.openedCut
    scope?
    start := if sp.cut?.isSome then 1 else 0
    report := m!"{keyText}realisation: {realText}\n\
      {← openedText layers sp.cut?.isSome}\
      {← guardsText layers ((guard?.map (·.text)).toList ++ items.toList.filterMap fun | .guard g => some g.text | _ => none)}\n\
      {unknownText at_}\
      result: {if at_.isEmpty then "keeps the realisation" else "keeps the roots in scope in front of the guards (RCX; step G17.2)"}" }

/-- The guard's readers, for a request that needs a guarded query. -/
def JointParts.needGuard (jp : JointParts) : MetaM JGuard :=
  match jp.guard? with
  | some g => pure g
  | none => refuseP m!"internal: a query without a guard where one is read"

/-- The premises that a rule for a query with an unknown behind a guard shares (step G17.2): that the first guard reads
the roots in scope only, that it is the program's from the first fuel on, and its completeness. -/
def JointParts.scopedArgs (jp : JointParts) (g : JGuard) (sc : JScope) : TermElabM (Term × Term × Term) := do
  return (← `(Cleap.Bridge.G17Unknown.GReads.atom (X := $(sc.roots)) $(g.atom) (by decide)),
    ← if jp.start == 0 then `(fun _ h => h) else `(fun _ h => ⟨Nat.one_ne_zero, h⟩), g.cG)

/-- The completeness that `env_rule2` asks for, of such a query. -/
def JointParts.completesScoped (jp : JointParts) (g : JGuard) (sc : JScope) : TermElabM Term := do
  let (hr, hk, cG) ← jp.scopedArgs g sc
  `(Cleap.Bridge.G17Unknown.completes_scoped (G := fun _ σ => KicsLean.LinAtom.truth σ $(g.atom) = true)
    $(Syntax.mkNumLit (toString jp.start)) $hr $hk $cG $(sc.reader))

/-- What coverage asks for, of such a query: what the body derives, the program has at a valuation that agrees on the
roots in scope. -/
def JointParts.lateScoped (jp : JointParts) (g : JGuard) (sc : JScope) : TermElabM Term := do
  let (hr, hk, cG) ← jp.scopedArgs g sc
  `(fun _ σ w hσ d => Cleap.Bridge.G17Unknown.late_scoped (G := fun _ σ => KicsLean.LinAtom.truth σ $(g.atom) = true)
    $(Syntax.mkNumLit (toString jp.start)) $(jp.hP) $hr $hk $cG $(sc.reader) σ w hσ d)

/-- **`#logic_pair_source`, the joint route**: `q.sourceA` as one application of `env_rule2`; without a
guard (step G11.1), `q.source` as one application of `env_result_rule`, whose premises mention
none. -/
def emitJoint (q : Name) (P : Expr) (sp : Shape) : TermElabM MessageData := do
  let jp ← jointParts q P sp true
  let stmt := jp.stmt
  let opens := !jp.opened.isEmpty
  -- Step G15.1: the source theorem of an opened program without a guard, stated jointly.
  let openedA ← `(Cleap.Bridge.SourceLevelA.opened_result_rule (R := $(jp.resultR) 0) $(jp.real) (by decide) (by decide) $(jp.hP)
    (fun σ w hσ i => $(jp.sR) 1 σ w hσ ⟨Nat.one_ne_zero, i⟩) (fun σ w hσ d => $(jp.cR) 0 σ w hσ d))
  let (val, name, rule, reading) ← match jp.guard?, opens with
    | some g, _ => pure (← `(Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2 $(jp.bs) $(g.ec) $(jp.res)
        $(jp.env) $(g.guardR) $(jp.resultR) $(jp.hP) $(jp.hbs) $(jp.hbc) $(g.sG) $(jp.sR)
        $(← if let some sc := jp.scope? then jp.completesScoped g sc
            else if opens then `(Cleap.Bridge.G15Open.completes_opened (G := fun σ => _)
              (fun σ hσ d => $(g.cG) 0 σ hσ d) (fun σ w hσ d => $(jp.cR) 0 σ w hσ d))
            else `(Cleap.Bridge.PairEnvJoint.Completes.of_keep $(g.cG) $(jp.cR)))),
        q ++ `sourceA, ``Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2, "joint")
    | none, true => pure (← `(Cleap.Bridge.SourceLevelA.binding_of_opened $(soleTerm jp.numResult) (t := $(jp.target))
        (qs₀ := $(← exprToSyntax (toExpr jp.openedCut))) (qs := $(← exprToSyntax (toExpr jp.opened)))
        rfl (by intro n; cases n <;> rfl) $(jp.noAtom) $openedA),
        q ++ `source, ``Cleap.Bridge.SourceLevelA.opened_result_rule, "binding")
    | none, false => pure (← `(Cleap.Bridge.SourceLevel.env_result_rule (t := $(jp.target))
        (by intro n; cases n <;> rfl) $(jp.real) (by decide) (by decide)
        (fun σ w hσ i => $(jp.sR) 0 σ w hσ i) (fun σ w hσ d => $(jp.cR) 0 σ w hσ d)),
        q ++ `source, ``Cleap.Bridge.SourceLevel.env_result_rule, "binding")
  let pf ← try
      withoutErrToSorry do
        let e ← elabTermEnsuringType val stmt
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
    catch ex =>
      -- The proof's own error names metavariables, whose numbers change with any edit of the emitter.
      if logic.pairSource.mutantSwapResultFields.get (← getOptions) then
        refuseP m!"the mutant `mutantSwapResultFields` reads each field of the result as the other, and its \
          proof is refused"
      refuseP m!"the {if jp.guard?.isSome then "joint " else ""}obligations do not check: {ex.toMessageData}"
  if pf.hasMVar || pf.hasSyntheticSorry then refuseP m!"internal: the proof is not determined"
  addGenTheorem name stmt pf
  Cleap.Meta.recordDeclOrigin name cmdName
  Cleap.Meta.registerCapability name q .source none (origin := some cmdName)
  -- Without a guard the claims' route takes the joint statement of the same theorem.
  let joint ← if jp.guard?.isSome then pure m!"" else do
    let nameA := q ++ `sourceA
    let (_, args) := stmt.consumeMData.getAppFnArgs
    let #[_, _, _, _, S, e, enc, P'] := args
      | refuseP m!"internal: the `source` statement of `{q}` has another form"
    let stmtA ← mkAppOptM ``Cleap.Bridge.SourceLevelA
      #[none, none, none, none, some S, some e, some enc, some P']
    let pfA ← withoutErrToSorry do
      let e ← elabTermEnsuringType (← if opens then pure openedA else
        `($(mkCIdent `Cleap.Bridge.SourceLevel.joint_of_noGuard)
          (t := $(jp.target)) (by intro n; cases n <;> rfl) $(jp.noAtom) $(mkCIdent name))) stmtA
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    if pfA.hasMVar || pfA.hasSyntheticSorry then refuseP m!"internal: the proof is not determined"
    addGenTheorem nameA stmtA pfA
    Cleap.Meta.recordDeclOrigin nameA cmdName
    pure m!"\n{nameA}: the same, stated jointly (the program posts no atom), for `#logic_derive_claims`"
  return m!"{name}: one application of `{rule}` ({reading}); {jp.report}\nregistered as `source`{joint}"

/-- The joint route's parts for `q`, for a request other than `#logic_pair_source` (which must have
run for a guarded query: `q.guard_shape` is reused). Refuses a query the joint route doesn't read. -/
def jointPartsOf (q : Name) : TermElabM JointParts := do
  let some P ← Cleap.Meta.programOf q
    | refuseP m!"`{q}` has parameters, so it has no program"
  let sp ← checkShape P
  let guard? ← sp.guard?.mapM fun (g, C) => do
    let C ← whnf C
    unless C.isAppOf ``KicsLean.Constraint.atom do
      refuseP m!"`{q}`'s guard is not an atom: the joint route reads an atom guard"
    return (g, C)
  jointParts q P { sp with guard? } false

/-- Whether a source term has a leading binding that is neither `free` nor `failed` (a shared choice
or a deterministic one): the joint readers' bindings, which `env_rule`'s emitter does not read. -/
def hasTeleBinding (src : Expr) : MetaM Bool := do
  let mut body := src
  repeat
    let (c, args) ← view body
    if c != ``Cleap.Source.Tm.let_ then break
    let (bc, _) ← view args[args.size - 2]!
    unless bc == ``Cleap.Source.Tm.free || bc == ``Cleap.Source.Tm.failed do return true
    body := args.back!
  return false

/-- Whether a field of the result, under the leading bindings, has a successor (step G14.1): the joint readers'
fields. `false` when a field has a binding of its own (rule `priv`), which only the closed rule reads. -/
partial def hasSuccField (src : Expr) : MetaM Bool := do
  let mut body := src
  repeat
    let (c, args) ← view body
    if c != ``Cleap.Source.Tm.let_ then break
    body := args.back!
  let rec go (e : Expr) : MetaM (Option Bool) := do
    let (c, args) ← view e
    if c == ``Cleap.Source.Tm.pair then
      let #[_, _, _, l, r] := args | return none
      let (some a, some b) := (← go l, ← go r) | return none
      return some (a || b)
    if c == ``Cleap.Source.Tm.let_ then return none
    return some (c == ``Cleap.Source.Tm.succ)
  let (c, _) ← view body
  unless c == ``Cleap.Source.Tm.pair do return false
  return (← go body).getD false

/-- Whether a source term reads a field of a pair by a projection. -/
def hasProjection (src : Expr) : Bool :=
  (src.find? fun e => e.isConstOf ``Cleap.Source.Tm.fst || e.isConstOf ``Cleap.Source.Tm.snd).isSome

/-- The emitted proof and the lines of the report. -/
def emit (q : Name) : TermElabM MessageData := do
  let some P ← Cleap.Meta.programOf q
    | refuseP m!"`{q}` has parameters, so it has no program"
  let sp ← checkShape P
  let gC? := sp.guard?
  let mkT := sp.result
  if let some (g, C) := gC? then
    if (← whnf C).isAppOf ``KicsLean.Constraint.atom then
      return ← emitJoint q P { sp with guard? := some (g, ← whnf C) }
  -- Step G15.1: a program that opens a pair is the joint readers', with or without a guard.
  unless sp.opened.isEmpty do return ← emitJoint q P sp
  let src ← Cleap.Bridge.Extract.ofDecl q
  -- Step G11.1: without a guard, a shared choice or a deterministic binding is the joint readers'.
  if gC?.isNone then
    -- Step G14.1 (Y1): so is a field built by a successor.
    -- Step G17 (T5): and so is a projection.
    if (← hasTeleBinding src) || (← hasSuccField src) || hasProjection src then return ← emitJoint q P sp
  -- The shared bindings, outermost first.
  let mut body := src
  let mut binds : Array Expr := #[]
  let mut failedB : Array Bool := #[]
  repeat
    let (c, args) ← view body
    if c != ``Cleap.Source.Tm.let_ then break
    let b := args[args.size - 2]!
    let (bc, _) ← view b
    if bc == ``Cleap.Source.Tm.free then failedB := failedB.push false
    else if bc == ``Cleap.Source.Tm.failed then failedB := failedB.push true
    else refuseP m!"a shared binding whose term is `{tmName bc}`, not `free` or `failed`"
    binds := binds.push b
    body := args.back!
  -- The body: a pair, or a guard in front of a pair.
  let (bc, bargs) ← view body
  let (guard?, pairSrc) ← match bc with
    | ``Cleap.Source.Tm.pair => pure (none, body)
    | ``Cleap.Source.Tm.guard => pure (some bargs[bargs.size - 2]!, bargs.back!)
    | ``Cleap.Source.Tm.choice => refuseP m!"a choice above the pair (a pair below a choice)"
    | c => refuseP m!"the body `{tmName c}` is not a pair or a guarded pair"
  let (pc, pargs) ← view pairSrc
  unless pc == ``Cleap.Source.Tm.pair do
    refuseP m!"a guard whose body `{tmName pc}` is not a pair"
  let e₁ := pargs[pargs.size - 2]!
  let e₂ := pargs.back!
  if guard?.isSome != gC?.isSome then
    refuseP m!"the source and the program disagree on the guard"
  let (mh, margs) ← view mkT
  unless mh == ``Prod.L.mk do
    refuseP m!"a guard in front of `{mh}`, not a pair"
  -- The fixed statement (after the shape check, so a refusal names the shape first).
  let (stmt, _) ← Cleap.Meta.statementOf .source q P
  let tA ← Meta.reduce margs[margs.size - 2]!
  let tB ← Meta.reduce margs.back!
  -- Match the fields.
  let sh ← IO.mkRef ({ roots := binds.map fun _ => none, failed := failedB } : Shared)
  let ctx₀ : List Slot := (List.range binds.size).reverse.map Slot.shared
  let mA ← matchField sh ctx₀ true e₁ tA
  let mB ← matchField sh ctx₀ true e₂ tB
  -- The guard: `x =:= c` against `bind [(p, ctor j 0)]`.
  let mut guardInfo : Option (Name × List Nat × Expr × Expr × Expr) := none
  if let (some ec, some (g, C)) := (guard?, gC?) then
    let (ecc, ecargs) ← view ec
    unless ecc == ``Cleap.Source.Tm.eq do
      refuseP m!"a guard whose condition is `{tmName ecc}`, not `x =:= c` (rule `guard`)"
    let (xc, xargs) ← view ecargs[ecargs.size - 2]!
    unless xc == ``Cleap.Source.Tm.var do
      refuseP m!"a guard whose left side is `{tmName xc}`, not a shared variable (rule `guard`)"
    let k ← varIdx xargs.back!
    let (kc, _) ← view ecargs.back!
    let some (_, _, lem, j, α) := constTable.find? (·.1 == kc)
      | refuseP m!"a guard whose right side is `{tmName kc}`, not a constant of the table"
    let some site ← progRoot g | refuseP m!"a guard whose ID is not a root"
    -- The constraint must bind exactly the variable's hole to the constant.
    let (cc, cargs) ← view C
    unless cc == ``KicsLean.Constraint.bind do refuseP m!"a guard over an atom"
    let entries ← whnf cargs.back!
    let (lc, largs) ← view entries
    unless lc == ``List.cons do refuseP m!"a guard binding nothing"
    unless (← whnf largs[2]!).isAppOf ``List.nil do
      refuseP m!"a guard binding more than one ID"
    let (_, pr) ← view largs[1]!
    let some p ← progRoot pr[pr.size - 2]! | refuseP m!"a guard binding an ID that is not a root"
    -- Step G10.4 (Y7): the decision read as data (`ctor k a`), then compared.
    unless (← ctorDecisionOf? pr.back!) == some (j, 0) do
      refuseP m!"a guard whose decision is not the constant's constructor"
    let s ← sh.get
    let ki := binds.size - 1 - k
    if s.failed[ki]! then refuseP m!"a guard on a `failed` binding"
    match s.roots[ki]! with
    | none => sh.set { s with roots := s.roots.set! ki (some (p, α)) }
    | some (p', α') =>
      unless p == p' && α == α' do
        refuseP m!"the guard binds the root {p}, but the variable is realised by the hole on {p'}"
    guardInfo := some (lem, site, ec, g, C)
  -- Every `free` binding is realised by the hole a reader uses, or, unread, by the one the program
  -- allocates for it (step A8).
  for i in [0:binds.size] do
    let s ← sh.get
    if !s.failed[i]! && s.roots[i]!.isNone then
      sh.set { s with roots := s.roots.set! i (some (← unreadHole q i)) }
  let s ← sh.get
  let X : List (List Nat) := (s.roots.toList.filterMap id).map (·.1)
  -- The realisation and the bindings.
  let mut bsE := Lean.mkConst ``Cleap.Bridge.PairEnv.Binds.nil
  let mut R ← `(Cleap.Bridge.PairEnvKit.Real.nil)
  for i in [0:binds.size] do
    bsE ← mkAppM ``Cleap.Bridge.PairEnv.Binds.snoc #[bsE, binds[i]!]
    match s.roots[i]! with
    | some (p, α) =>
      let pl := (p.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray
      R ← `(Cleap.Bridge.PairEnvKit.Real.free (α := $(← holeTyStx α)) $R [$pl,*])
    | none => R ← `(Cleap.Bridge.PairEnvKit.Real.failed $R)
  let bsS ← exprToSyntax bsE
  R ← `(($R : Cleap.Bridge.PairEnvKit.Real $bsS))
  let e₁S ← exprToSyntax e₁
  let e₂S ← exprToSyntax e₂
  let tAS ← exprToSyntax tA
  let tBS ← exprToSyntax tB
  let Xs ← rootsStx X
  let hP ← `(by first | (intro n; rfl) | (intro n; cases n <;> rfl))
  let hbc ← `(Cleap.Bridge.PairEnvKit.hbc_of $R (by decide) (by decide))
  let anyPriv := mA.privRoot.isSome || mB.privRoot.isSome
  let KA := mA.privRoot.toList
  let KB := mB.privRoot.toList
  let mut lines : Array MessageData := #[]
  let (val, ruleName, mergeName, agree) ← match guardInfo with
    | none =>
      if !anyPriv then
        let v ← `(Cleap.Bridge.PairEnv.SourceLevel.env_rule (A := fun _ => $tAS) (B := fun _ => $tBS)
          $hP $bsS $e₁S $e₂S (fun _ => Cleap.Bridge.PairEnvKit.Real.env $R) Cleap.Bridge.PairEnv.extSame
          (Cleap.Bridge.PairEnvKit.hbs_of $R) (fun ρ _ _ hb _ _ => $hbc ρ hb)
          (Cleap.Bridge.PairEnvKit.sA_of $(← fsStx mA)) (Cleap.Bridge.PairEnvKit.sA_of $(← fsStx mB))
          (Cleap.Bridge.PairEnvKit.cSame_of $(← fcStx mA)) (Cleap.Bridge.PairEnvKit.cSame_of $(← fcStx mB))
          Cleap.Bridge.PairEnv.merge_same)
        pure (v, ``Cleap.Bridge.PairEnv.SourceLevel.env_rule, ``Cleap.Bridge.PairEnv.merge_same, false)
      else
        let KAX ← rootsStx (X ++ KA)
        let KBX ← rootsStx (X ++ KB)
        let ov ← `(fun _ p ha hb => (by decide : ∀ p, p ∈ $KAX → p ∈ $KBX → p ∈ $Xs) p ha hb)
        let v ← `(Cleap.Bridge.PairEnv.SourceLevel.env_rule (A := fun _ => $tAS) (B := fun _ => $tBS)
          $hP $bsS $e₁S $e₂S (fun _ => Cleap.Bridge.PairEnvKit.Real.env $R)
          (Cleap.Bridge.PairEnv.extAgree $Xs)
          (Cleap.Bridge.PairEnvKit.hbs_of $R) (fun ρ _ _ hb _ _ => $hbc ρ hb)
          (Cleap.Bridge.PairEnvKit.sA_of $(← fsStx mA)) (Cleap.Bridge.PairEnvKit.sA_of $(← fsStx mB))
          (Cleap.Bridge.PairEnvKit.cAgree_of $(← fcaStx R X mA))
          (Cleap.Bridge.PairEnvKit.cAgree_of $(← fcaStx R X mB))
          (Cleap.Bridge.PairEnv.merge_of_mergeOn (Cleap.Bridge.PairFrame.MergeOn.of_reads
            (fun _ => $KAX) (fun _ => $KBX) (fun _ => $(← readsStx KAX mA))
            (fun _ => $(← readsStx KBX mB)) $ov (Cleap.Bridge.PairFrame.Mono.const _ _)
            (Cleap.Bridge.PairFrame.Mono.const _ _))))
        pure (v, ``Cleap.Bridge.PairEnv.SourceLevel.env_rule, ``Cleap.Bridge.PairFrame.MergeOn.of_reads, true)
    | some (lem, site, ecE, gE, CE) =>
      let ecS ← exprToSyntax ecE
      let gS ← exprToSyntax gE
      let CS ← exprToSyntax CE
      let KG := [site]
      let KGX ← rootsStx (X ++ KG)
      let KAX ← rootsStx (X ++ KA)
      let KBX ← rootsStx (X ++ KB)
      let L := mkCIdent lem
      let v ← `(Cleap.Bridge.PairEnvGuard.SourceLevel.env_guard_rule (A := fun _ => $tAS)
          (B := fun _ => $tBS) (g := fun _ => $gS) (C := fun _ => $CS)
          $hP $bsS $ecS $e₁S $e₂S (fun _ => Cleap.Bridge.PairEnvKit.Real.env $R)
          (Cleap.Bridge.PairEnv.extAgree $Xs) (Cleap.Bridge.PairEnv.extAgree $Xs)
          (Cleap.Bridge.PairEnvKit.hbs_of $R) (fun ρ _ _ hb _ _ _ => $hbc ρ hb)
          (Cleap.Bridge.PairEnvKit.gS_of (Cleap.Bridge.PairEnvKit.GS.var_const $L fun _ => rfl))
          (Cleap.Bridge.PairEnvKit.sA_of $(← fsStx mA)) (Cleap.Bridge.PairEnvKit.sA_of $(← fsStx mB))
          (Cleap.Bridge.PairEnvKit.gAgree_of (Cleap.Bridge.PairEnvKit.GC.var_const $L fun _ => rfl))
          (Cleap.Bridge.PairEnvKit.cAgree_of $(← fcaStx R X mA))
          (Cleap.Bridge.PairEnvKit.cAgree_of $(← fcaStx R X mB))
          (Cleap.Bridge.PairEnvGuard.MergeExt3.of_reads (fun _ => $(← rootsStx KG))
            (fun _ => $(← rootsStx KA)) (fun _ => $(← rootsStx KB))
            (fun _ => Cleap.Bridge.PairEnvGuard.readsG_bind (K := $KGX) ⟨by decide, trivial, trivial⟩)
            (fun _ => $(← readsStx KAX mA)) (fun _ => $(← readsStx KBX mB))
            $(← disjStx KG X) $(← disjStx KA X) $(← disjStx KG KA) $(← disjStx KG KB)
            $(← disjStx KA KB)
            (Cleap.Bridge.PairEnvGuard.MonoG.const _ _) (Cleap.Bridge.PairFrame.Mono.const _ _)
            (Cleap.Bridge.PairFrame.Mono.const _ _)))
      lines := lines.push m!"guard: rule guard ({lem}), the constraint's own ID {site} is its private root; keeps the realisation (extSame), stated as extAgree for the merge"
      pure (v, ``Cleap.Bridge.PairEnvGuard.SourceLevel.env_guard_rule,
        ``Cleap.Bridge.PairEnvGuard.MergeExt3.of_reads, true)
  let pf ← try
      withoutErrToSorry do
        let e ← elabTermEnsuringType val stmt
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
    catch ex =>
      let em : MessageData := ex.toMessageData
      refuseP m!"the obligations do not check (a root not typed in `{q}.ctx`, or roots that are \
        not distinct): {em}"
  if pf.hasMVar || pf.hasSyntheticSorry then refuseP m!"internal: the proof is not determined"
  let name := q ++ `source
  addGenTheorem name stmt pf
  Cleap.Meta.recordDeclOrigin name cmdName
  Cleap.Meta.registerCapability name q .source none (origin := some cmdName)
  let realText := String.intercalate ", " <| (List.range binds.size).map fun i =>
    match s.roots[i]! with
    | some (p, _) => s!"binding {i + 1}: free, the hole on {p}"
    | none => s!"binding {i + 1}: failed, ⊥ (not demanded)"
  let rules := #[`hbs_of, `hbc_of] ++ (if guardInfo.isSome then #[`guard] else #[]) ++
    mA.rules ++ mB.rules
  return m!"{name}: one application of `{ruleName}`; realisation: {realText}; shared roots {X}\n\
    field 1: {extText mA agree}\nfield 2: {extText mB agree}\n" ++
    MessageData.joinSep lines.toList "\n" ++ (if lines.isEmpty then m!"" else m!"\n") ++
    m!"merge: {mergeName}; rules: {histogram rules}\nregistered as `source`"

syntax (name := logicPairSource) "#logic_pair_source " ident : command

/-- `#logic_pair_source q`: emits and registers `q.source` (atomic: a refusal adds nothing). -/
@[command_elab logicPairSource] def elabLogicPairSource : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  for n in [q ++ `source, q ++ `sourceA] do
    if (← getEnv).contains n then
      throwError m!"#logic_pair_source: `{n}` already exists; nothing is added"
  -- All or none (doc/TASK-E8.md H1).
  Cleap.Meta.Atomic.atomically do
    let msg ← Command.liftTermElabM (emit q)
    if ← Cleap.Meta.Messages.long then logInfo msg
    else
      -- U1.3: the short report names the theorem, its reading and the printed source term.
      let short ← Command.liftTermElabM do
        -- Step G11.1: a query without a guard has both; its registered statement is the binding one.
        let joint := !(← getEnv).contains (q ++ `source)
        let name := if joint then q ++ `sourceA else q ++ `source
        let term ← Cleap.Bridge.Printer.printQuery q
        return m!"{MessageData.ofConstName name}: the answers of `{q}` are exactly the observations \
          of its source term{if joint then " (joint reading)" else ""}, registered as `source`:\n  \
          {term}"
      logInfo short

syntax (name := logicPairShape) "#logic_pair_shape " term : command

/-- `#logic_pair_shape P`: the shape check alone, on a program `P` (M1: hand programs such as a
pair cut at fuel 0). -/
@[command_elab logicPairShape] def elabLogicPairShape : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let P ← elabTerm stx[1] none
    synthesizeSyntheticMVarsNoPostponing
    let P ← instantiateMVars P
    let sp ← checkShape P
    -- Step G15.1 (Y1): a program alone carries no source, so nothing says that a pair is opened there.
    unless sp.opened.isEmpty do
      refuseP m!"a choice with one alternative on each of {sp.opened}: a program alone doesn't say that it \
        opens an unknown pair, so its alternative may not be taken for the pair (step G15.1)"
    logInfo m!"#logic_pair_shape: {if sp.guard?.isSome then "a guarded pair" else "a pair"} at every fuel checked (fuel 0 and 1 agree)"

end Cleap.Meta.PairEnvEmit
