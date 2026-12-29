import Cleap.Meta.Body
import Cleap.Bridge.Extract
import Cleap.Bridge.REP156Runs

/-!
# Cleap.Bridge.REP166Read: the text of a query with unknown pairs, read from its definition (step REP166, an experiment)

doc/TASK-LEAN-AFTER-1379.md, "REP166"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP166.md. Step REP156 proves that a
generated query with unknown pairs of bits follows a typed text. There the text and the choice of the rules were written by hand.

* **`pairs% q`**: the text of the `@[logic]` query `q`, a term of type `REP156.Query Γ`, read from the definition as it was
  written.
* **`pair_agreement% q`**: the proof of `Follows q.L (pairs% q)`. `pair_agreement% q for r` tries the text of another query `r`.

**How it reads.** The generator puts what a match has found in the place of the name that it matched on. The reader does the
same, so a name stands for a place, for a known bit, or for a pair of those. `source%` can't be used here: it reads a match on a
pair as projections, and the generator's fuel is spent at the match.

**Known bits.** An equality of two known bits has a label but no constraint, and what follows on `false` or in a branch that
isn't taken has labels too. The text has none of these. So the next constraint in it gets its label by `skip`, which passes over
labels with equalities `x =:= x`.

**It isn't trusted.** The kernel checks the proof. Outside the fragment the reader names the construct, and where a program
differs from a text the prover shows both. **No command, rule or table reads this module.**
-/

namespace Cleap.REP166

open KicsLean Cleap.REP51 Cleap.REP156
open Cleap.REP41 (Var)
open Cleap.REP76 (IsTest Match Own ensure_ref)
open Cleap.REP77 (Ctx Locs)

/-! ## Labels that the text passes over -/

/-- The query `q`, with its labels `m` later. The equalities `x =:= x` say nothing and have no constraint. -/
def skip {Γ : Ctx} (x : Var Γ bitTy) : Nat → Query Γ → Query Γ
  | 0, q => q
  | m + 1, q => .same (.bit x) (.bit x) (skip x m q)

/-- It means the same. -/
theorem skip_eval {Γ : Ctx} (x : Var Γ bitTy) (q : Query Γ) (ρ : REP41.Env Γ) : ∀ m, (skip x m q).eval ρ = q.eval ρ
  | 0 => rfl
  | m + 1 => by simp only [skip, Query.eval, ite_true]; exact skip_eval x q ρ m

theorem skip_run {Γ : Ctx} (x : Var Γ bitTy) (q : Query Γ) (ι : Nat → ID) (live : Bool) (L : Locs Γ) :
    ∀ m k, (skip x m q).run ι live L k = q.run ι live L (k + m)
  | 0, _ => rfl
  | m + 1, k => by
    simp only [skip, Query.run, under, ite_true]
    rw [skip_run x q ι live L m (k + 1), Nat.add_assoc, Nat.add_comm 1 m]

/-! ## Rules for known bits and for equalities the other way round -/

/-- A known bit in a program. -/
abbrev lit (b : Bool) : Own := bif b then .true else .false

namespace Follow

variable {n : Nat} {s : Supply} {Γ : Ctx} {L : Locs Γ} {k : Nat} {q : Query Γ} {t : Own}

theorem skip {x : Var Γ bitTy} (m : Nat) (h : Follow n s L q t (k + m)) : Follow n s L (skip x m q) t k :=
  Eq.trans h (skip_run x q _ _ L m k).symm

/-- `(true =:= a) &> q` and `(false =:= a) &> q`. -/
theorem is_rev {a : Place Γ} {b : Bool} (h : Follow n s L q t (k + 1)) :
    Follow n s L (.is a b q)
      (ensure.L n (_root_.Bool.L.ofRef (unify (Supply.site k s) (lit b) (a.term L))).toRef t) k := by
  unfold Follow at *
  rw [ensure_ref, h, _root_.Bool.L.toRef_ofRef]
  cases a <;> cases b <;> cases n <;> rfl

/-- An equality of two known bits that agree: only a label. -/
theorem agree {j : Nat} (b : Bool) (h : Follow n s L q t k) :
    Follow n s L q (ensure.L n (_root_.Bool.L.ofRef (unify (Supply.site j s) (lit b)
      (lit b))).toRef t) k := by
  unfold Follow at *
  rw [ensure_ref, h, _root_.Bool.L.toRef_ofRef]
  cases b <;> cases n <;> rfl

/-- An equality of two known bits that differ. Nothing behind it counts. -/
theorem clash {j : Nat} (b : Bool) : Follow n s L (.fail : Query Γ)
    (ensure.L n (_root_.Bool.L.ofRef (unify (Supply.site j s) (lit b)
      (lit !b))).toRef t) k := by
  unfold Follow
  rw [ensure_ref, _root_.Bool.L.toRef_ofRef]
  cases b <;> cases n <;> rfl

/-- `true &> t`. -/
theorem pass (h : Follow n s L q t k) : Follow n s L q (ensure.L n (lit true).toRef t) k := by
  unfold Follow at *; rw [ensure_ref, h]; cases n <;> rfl

/-- `false &> t`. -/
theorem stop : Follow n s L (.fail : Query Γ) (ensure.L n (lit false).toRef t) k := by
  unfold Follow; rw [ensure_ref]; cases n <;> rfl

/-- **A match on a known bit** costs no fuel. -/
theorem known {M : Match} (hM : IsTest M) (b : Bool) {f t : Unit → Own} (h : Follow n s L q (bif b then t () else f ()) k) :
    Follow n s L q (M n f t (lit b)) k := by
  unfold Follow at *; rw [hM, ← h]; cases b <;> cases n <;> rfl

/-- **A match on an unknown pair**, whose branch takes both bits, one of them or none (`ap`): the generator leaves out a bit that
isn't used. -/
theorem split {F : Type} (ap : F → Own → Own → Own) {M : Nat → F → Prod.L Own Own → Own}
    (hM : ∀ n f i, M n f (.hole i) = .choice i [2] fun
      | 0 => bif decide (0 < n) then ap f (.hole (.arg 0 i)) (.hole (.arg 1 i)) else .cut
      | _ + 1 => .fail)
    {x : Var Γ pairTy} {f : F} {q : Query (bitTy :: bitTy :: Γ)}
    (h : Follow n s (inner L x) q (ap f (.hole (.arg 0 (L x))) (.hole (.arg 1 (L x)))) k) :
    Follow n s L (.split x q) (M n f (.hole (L x))) k := by
  rw [hM]
  exact REP156.Follow.split (M := fun n g p => match p with
    | .hole i => .choice i [2] fun
      | 0 => bif decide (0 < n) then g (.hole (.arg 0 i)) (.hole (.arg 1 i)) else .cut
      | _ + 1 => .fail
    | _ => .fail) (fun _ _ _ => rfl) (f := ap f) h

/-- A match on a pair whose bits have names. -/
theorem opened {F : Type} (ap : F → Own → Own → Own) {M : Nat → F → Prod.L Own Own → Own}
    (hM : ∀ n f a b, M n f (.mk a b) = ap f a b) {f : F} {a b : Own} (h : Follow n s L q (ap f a b) k) :
    Follow n s L q (M n f (.mk a b)) k := by
  rw [hM]; exact h

end Follow

/-! ## The reader -/

open Lean Meta Elab Term

/-- Why there is no text. -/
def refuse {α : Type} (what : MessageData) : MetaM α := throwError "pairs%: {what}"

/-- A name of the text, counted from the last one, so that it stays when more names come. -/
abbrev Spot := Nat

/-- What a bit is: known, an unknown one, or a projection of an unknown pair. -/
inductive Bitv
  | lit (b : Bool)
  | bit (x : Spot)
  | fst (x : Spot)
  | snd (x : Spot)

/-- What a name stands for. -/
inductive Value
  | bit (b : Bitv)
  | whole (x : Spot)
  | both (a b : Bitv)

/-- **A query as it was read**, with one construct for each rule. -/
inductive Reading
  | ret (b : Bool)
  | fail
  | test (a : Bitv) (f t : Reading)
  | ensure (a : Bitv) (q : Reading)
  | same (a b : Bitv) (q : Reading)
  | is (a : Bitv) (b rev : Bool) (q : Reading)
  | split (x : Spot) (q : Reading)
  /-- Constructs that leave nothing in the text. -/
  | agree (b : Bool) (q : Reading)
  | clash (b : Bool)
  | pass (q : Reading)
  | stop
  | known (b : Bool) (q : Reading)
  | opened (q : Reading)
  | skip (m : Nat) (q : Reading)

abbrev Names := List (FVarId × Value)

/-- What an expression stands for, if it is a name, a known bit, a projection of such a thing, or a pair of them. -/
def valueOf (σ : Names) : Nat → Expr → Option Value
  | 0, _ => none
  | fuel + 1, e =>
    let half (first : Bool) (p : Expr) : Option Value := match valueOf σ fuel p with
      | some (.whole x) => some (.bit (if first then .fst x else .snd x))
      | some (.both a b) => some (.bit (if first then a else b))
      | _ => none
    match e with
    | .fvar x => (σ.find? (·.1 == x)).map (·.2)
    | .proj ``Prod i p => half (i == 0) p
    | _ => match e.getAppFnArgs with
      | (``Bool.true, #[]) => some (.bit (.lit true))
      | (``Bool.false, #[]) => some (.bit (.lit false))
      | (``Prod.fst, #[_, _, p]) => half true p
      | (``Prod.snd, #[_, _, p]) => half false p
      | (``Prod.mk, #[_, _, a, b]) => match valueOf σ fuel a, valueOf σ fuel b with
        | some (.bit a), some (.bit b) => some (.both a b)
        | _, _ => none
      | _ => none

/-- An expression outside the fragment, with the construct that it is. -/
def outside {α : Type} (what : String) (e : Expr) : MetaM α := do
  let env ← getEnv
  let why : MessageData := match e.getAppFn.constName? with
    | some ``Logic.free => "an unknown that isn't drawn at the start"
    | some ``Logic.choice => "a choice `<|>`"
    | some ``Logic.unify => "an equality used as a bit"
    | some ``Logic.ensure => "a guarded expression"
    | some c => m!"a use of `{Cleap.Meta.publicName env c}`"
    | none => "an expression without a rule"
  refuse m!"{what} is {why}, which is not in the fragment:{indentExpr e}"

/-- The next labels, the generator's and that of the text. The first is never less. -/
structure Labels where
  gen : Nat
  text : Nat

/-- A constraint of the text. If the text's label is behind, it first passes over the labels in between. -/
def Labels.at (l : Labels) (q : Reading) : Reading := if l.gen ≤ l.text then q else .skip (l.gen - l.text) q

/-- **Reads an expression that gives a bit**, with `len` names in the text and the next labels, and returns the labels behind it.
What can't be reached is read too, because it has labels. -/
def read : Nat → Names → Nat → Labels → Expr → MetaM (Reading × Labels)
  | 0, _, _, _, _ => refuse "the query is too deep"
  | fuel + 1, σ, len, l, e => do
    let value := valueOf σ 64
    let bit (what : String) (e : Expr) : MetaM Bitv := match value e with
      | some (.bit b) => pure b
      | _ => outside what e
    if let .letE n ty v body _ := e then
      let some x := value v | outside s!"the value of `{n}`" v
      return ← withLocalDeclD n ty fun y => read fuel ((y.fvarId!, x) :: σ) len l (body.instantiate1 y)
    if let some m ← matchMatcherApp? e then
      unless m.discrs.size == 1 && m.remaining.isEmpty do refuse m!"a match on more than one expression:{indentExpr e}"
      let d := m.discrs[0]!
      if m.alts.size == 1 && m.altNumParams[0]! == 2 then
        return ← lambdaBoundedTelescope m.alts[0]! 2 fun xs body => do
          unless xs.size == 2 do refuse m!"a match whose branch isn't a function of the two bits:{indentExpr e}"
          let inside (a b : Bitv) (len : Nat) :=
            -- The generator puts the opened pair in the place of the name that was matched on.
            let σ := match d with | .fvar p => (p, .both a b) :: σ | _ => σ
            read fuel ((xs[0]!.fvarId!, .bit a) :: (xs[1]!.fvarId!, .bit b) :: σ) len l body
          match value d with
          | some (.whole x) =>
            let (q, l) ← inside (.bit (len + 1)) (.bit len) (len + 2)
            return (.split x q, l)
          | some (.both a b) =>
            let (q, l) ← inside a b len
            return (.opened q, l)
          | _ => outside "what is matched on" d
      unless (← whnf (← inferType d)).isConstOf ``Bool && m.alts.size == 2 do
        refuse m!"a match on something that is neither a bit nor a pair of bits:{indentExpr e}"
      let a ← bit "what is matched on" d
      let branch (b : Bool) (l : Labels) : MetaM (Reading × Labels) := do
        let k ← Cleap.Bridge.Extract.altFor m (if b then ``Bool.true else ``Bool.false)
        let .lam _ _ body _ := m.alts[k]! | refuse m!"a branch that isn't read:{indentExpr m.alts[k]!}"
        if body.hasLooseBVars then refuse m!"a branch that isn't read:{indentExpr m.alts[k]!}"
        -- The generator puts the known bit in the place of the name that was matched on.
        let σ := match d with | .fvar x => (x, .bit (.lit b)) :: σ | _ => σ
        read fuel σ len l body
      let (f, l₁) ← branch false l
      match a with
      | .lit false =>
        let (_, l₂) ← branch true l₁
        return (.known false f, ⟨l₂.gen, l₁.text⟩)
      | .lit true =>
        let (t, l₂) ← branch true ⟨l₁.gen, l.text⟩
        return (.known true t, l₂)
      | _ =>
        let (t, l₂) ← branch true l₁
        return (.test a f t, l₂)
    match e.getAppFnArgs with
    | (``Logic.failed, _) => return (.fail, l)
    | (``Logic.ensure, #[_, c, body]) =>
      if let (``Logic.unify, #[_, x, y]) := c.getAppFnArgs then
        let a ← bit "one side of `=:=`" x
        let b ← bit "one side of `=:=`" y
        let behind (l : Labels) := read fuel σ len l body
        match a, b with
        | .lit a, .lit b =>
          let (q, l₁) ← behind ⟨l.gen + 1, l.text⟩
          return if a == b then (.agree a q, l₁) else (.clash a, ⟨l₁.gen, l.text⟩)
        | _, _ =>
          let (q, l₁) ← behind ⟨l.gen + 1, l.gen + 1⟩
          return (l.at (match a, b with
            | .lit a, b => .is b a true q
            | a, .lit b => .is a b false q
            | a, b => .same a b q), l₁)
      let a ← bit "the left side of `&>`" c
      let (q, l₁) ← read fuel σ len l body
      return match a with
        | .lit true => (.pass q, l₁)
        | .lit false => (.stop, ⟨l₁.gen, l.text⟩)
        | a => (.ensure a q, l₁)
    | _ => match value e with
      | some (.bit (.lit b)) => return (.ret b, l)
      | some (.bit _) => refuse m!"the answer is an unknown bit, and not `true` or `false`:{indentExpr e}"
      | _ => outside "the answer" e

/-- The unknowns at the start of a query, then the rest. For each one: whether it is a pair. -/
def start : Nat → Names → List Bool → Expr → MetaM (List Bool × Reading)
  | 0, _, _, _ => refuse "the query is too deep"
  | fuel + 1, σ, Γ, e => do
    match e with
    | .letE n ty v body _ =>
      if v.isAppOf ``Logic.free then
        let ty' ← whnf ty
        let isBit (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``Bool
        let pair ← if ← isBit ty then pure false else
          let no := refuse m!"the unknown `{n}` is neither a bit nor a pair of bits, its type is{indentExpr ty}"
          match ty'.getAppFnArgs with
          | (``Prod, #[a, b]) => if (← isBit a) && (← isBit b) then pure true else no
          | _ => no
        withLocalDeclD n ty fun y => do
          -- For now the spot is the place from the start. `start` turns it round, once all are known.
          let v : Value := if pair then .whole Γ.length else .bit (.bit Γ.length)
          start fuel ((y.fvarId!, v) :: σ) (Γ ++ [pair]) (body.instantiate1 y)
      else
        let some x := valueOf σ 64 v | outside s!"the value of `{n}`" v
        withLocalDeclD n ty fun y => start fuel ((y.fvarId!, x) :: σ) Γ (body.instantiate1 y)
    | e =>
      let k := Γ.length
      let turn (x : Spot) : Spot := k - 1 - x
      let turned : Bitv → Bitv
        | .lit b => .lit b
        | .bit x => .bit (turn x)
        | .fst x => .fst (turn x)
        | .snd x => .snd (turn x)
      let σ := σ.map fun (y, v) => (y, match v with
        | .bit b => .bit (turned b)
        | .whole x => .whole (turn x)
        | .both a b => .both (turned a) (turned b))
      return (Γ, (← read 1000 σ k ⟨k, k⟩ e).1)

/-- The reading of the `@[logic]` definition `n`, with its unknowns. -/
def readDef (n : Name) : MetaM (List Bool × Reading) := do
  let some ci := (← getEnv).find? (`LogicSkel ++ n) | refuse m!"`{n}` is not a `@[logic]` definition"
  if (← whnf ci.type).isForall then refuse m!"`{n}` has parameters"
  let some v := Cleap.Meta.valueOrProof? ci | refuse m!"`{n}` has no value"
  start 1000 [] [] (← Cleap.Bridge.Extract.bare v)

/-! ## The text -/

/-- The name at a spot, where the text has the names `Γ`. -/
def name (Γ : List Bool) (x : Spot) : TermElabM Term := do
  let rec go : Nat → TermElabM Term
    | 0 => `(Cleap.REP41.Var.z)
    | i + 1 => do `(Cleap.REP41.Var.s $(← go i))
  go (Γ.length - 1 - x)

def place (Γ : List Bool) : Bitv → TermElabM Term
  | .lit _ => refuse "internal error, a known bit has no place"
  | .bit x => do `(Place.bit $(← name Γ x))
  | .fst x => do `(Place.fst $(← name Γ x))
  | .snd x => do `(Place.snd $(← name Γ x))

def bool (b : Bool) : TermElabM Term := if b then `(true) else `(false)

/-- An unknown bit among the names, for `skip`. -/
def anyBit (Γ : List Bool) : TermElabM Term := do
  let some i := Γ.findIdx? (!·)
    | refuse "an equality of two known bits takes a label, and there is no unknown bit whose equality could take it in the text"
  name Γ (Γ.length - 1 - i)

/-- **The text of a reading.** -/
def text (Γ : List Bool) : Reading → TermElabM Term
  | .ret b => do `(Query.ret $(← bool b))
  | .fail | .clash _ | .stop => `(Query.fail)
  | .test a f t => do `(Query.test $(← place Γ a) $(← text Γ t) $(← text Γ f))
  | .ensure a q => do `(Query.test $(← place Γ a) $(← text Γ q) Query.fail)
  | .same a b q => do `(Query.same $(← place Γ a) $(← place Γ b) $(← text Γ q))
  | .is a b _ q => do `(Query.is $(← place Γ a) $(← bool b) $(← text Γ q))
  | .split x q => do `(Query.split $(← name Γ x) $(← text (false :: false :: Γ) q))
  | .skip m q => do `(skip $(← anyBit Γ) $(quote m) $(← text Γ q))
  | .agree _ q | .pass q | .known _ q | .opened q => text Γ q

/-- The type of the text. -/
def textType (Γ : List Bool) : TermElabM Expr := do
  let ts ← Γ.toArray.mapM fun pair => if pair then `(pairTy) else `(bitTy)
  elabType (← `(Query [$ts,*]))

def textOf (Γ : List Bool) (r : Reading) : TermElabM Expr := do
  let e ← elabTermEnsuringType (← text Γ r) (← textType Γ)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-! ## The proof -/

/-- The program under the names that the generator gives to some bits. -/
def strip : Nat → Expr → Expr
  | 0, t => t
  | fuel + 1, t => match t.headBeta with
    | .letE _ _ v body _ => strip fuel (body.instantiate1 v)
    | t => t

/-- The ways in which the branch of a match on a pair takes the two bits. -/
def branches : TermElabM (Array Term) := do
  return #[← `(fun (f : Own → Own → Own) a b => f a b), ← `(fun (f : Own → Own) a _ => f a),
    ← `(fun (f : Own → Own) _ b => f b), ← `(fun (f : Unit → Own) _ _ => f ())]

/-- One rule for a goal `Follow n s L q t k`. The construct picks it, so nothing is searched. -/
def rule (what : String) (goal : MVarId) (by' : TSyntax `tactic) (count : Nat) : TermElabM (List MVarId) := goal.withContext do
  let args := (← instantiateMVars (← goal.getType)).getAppArgs
  let label ← reduce args[6]!
  let failed {α : Type} : TermElabM α := throwError
    "pair_agreement%: the text has {what} here, with the label {label}:{indentExpr args[4]!}\nand the generated program has{
      indentExpr (strip 100 args[5]!)}"
  let gs ← try withoutErrToSorry (Tactic.run goal (Tactic.withoutRecover (Tactic.evalTactic by'))) catch _ => failed
  unless gs.length == count do failed
  return gs

/-- The match at the head of the program. -/
def headMatch (what : String) (goal : MVarId) : TermElabM Name := goal.withContext do
  let t := strip 100 (← instantiateMVars (← goal.getType)).getAppArgs[5]!
  match t.getAppFn.constName? with
  | some (.str p "L") => return p
  | _ => throwError "pair_agreement%: the text has {what} here, and the generated program has{indentExpr t}"

/-- **Proves the goal `Follow n s L q t k` for the text of a reading**, by recursion on the reading. -/
def prove : Reading → MVarId → TermElabM Unit
  | .ret b, g => do discard <| rule s!"the answer `{b}`" g (← `(tactic| exact REP156.Follow.ret $(← bool b))) 0
  | .fail, g => do discard <| rule "`failed`" g (← `(tactic| exact REP156.Follow.fail)) 0
  | .clash b, g => do discard <| rule "an equality of different bits" g (← `(tactic| exact Follow.clash $(← bool b))) 0
  | .stop, g => do discard <| rule "`false &> …`" g (← `(tactic| exact Follow.stop)) 0
  | .test _ f t, g => do
    let c ← headMatch "a match on a bit" g
    let [g₁, g₂] ← rule "a match on a bit" g (← `(tactic|
      refine REP156.Follow.test (M := $(mkIdent (c ++ `L))) (Cleap.REP76.isTest $(mkIdent (c ++ `G))) ?_ ?_)) 2 | return
    prove f g₁; prove t g₂
  | .ensure _ q, g => do one (prove q) <| ← rule "`a &> …`" g (← `(tactic| refine REP156.Follow.ensure ?_)) 1
  | .same _ _ q, g => do one (prove q) <| ← rule "an equality of two places" g (← `(tactic| refine REP156.Follow.same ?_)) 1
  | .is _ b false q, g => do
    one (prove q) <| ← rule s!"an equality with `{b}`" g (← `(tactic| refine REP156.Follow.is (b := $(← bool b)) ?_)) 1
  | .is _ b true q, g => do
    one (prove q) <| ← rule s!"an equality with `{b}` on the left" g (← `(tactic| refine Follow.is_rev (b := $(← bool b)) ?_)) 1
  | .split _ q, g => do
    let c ← headMatch "a match on a pair" g
    -- Of a match on a pair and a match on its bit right below, the generator makes one. Its fuel is spent twice.
    if q matches .test .. then
      if (← getEnv).contains (c ++ `A2.G) then
        throwError "pair_agreement%: `{c}.L` is a match on a pair joined with the match on a bit right below it. {
          ""}It needs fuel 2, and in the text any match needs only fuel 1, so the program doesn't follow the text"
    let ways ← (← branches).mapM fun ap => `(tactic|
      refine Follow.split $ap (M := $(mkIdent (c ++ `L))) (fun n f i => match n with
        | 0 => congrArg (_root_.Bool.L.choice i [2]) (funext fun | 0 => rfl | _ + 1 => rfl)
        | 1 => congrArg (_root_.Bool.L.choice i [2]) (funext fun | 0 => rfl | _ + 1 => rfl)
        | _ + 2 => congrArg (_root_.Bool.L.choice i [2]) (funext fun | 0 => rfl | _ + 1 => rfl)) ?_)
    one (prove q) <| ← rule "a match on a pair" g (← `(tactic| first $[| $ways:tactic]*)) 1
  | .agree b q, g => do one (prove q) <| ← rule "an equality of equal bits" g (← `(tactic| refine Follow.agree $(← bool b) ?_)) 1
  | .pass q, g => do one (prove q) <| ← rule "`true &> …`" g (← `(tactic| refine Follow.pass ?_)) 1
  | .known b q, g => do
    let c ← headMatch "a match on a known bit" g
    one (prove q) <| ← rule "a match on a known bit" g (← `(tactic|
      refine Follow.known (M := $(mkIdent (c ++ `L))) (Cleap.REP76.isTest $(mkIdent (c ++ `G))) $(← bool b) ?_)) 1
  | .opened q, g => do
    let c ← headMatch "a match on an opened pair" g
    let ways ← (← branches).mapM fun ap => `(tactic|
      refine Follow.opened $ap (M := $(mkIdent (c ++ `L))) (fun n f a b => match n with | 0 => rfl | _ + 1 => rfl) ?_)
    one (prove q) <| ← rule "a match on an opened pair" g (← `(tactic| first $[| $ways:tactic]*)) 1
  | .skip m q, g => do one (prove q) <| ← rule "labels without a constraint" g (← `(tactic| refine Follow.skip $(quote m) ?_)) 1
where
  one (go : MVarId → TermElabM Unit) : List MVarId → TermElabM Unit
    | [g] => go g
    | _ => return

/-- The definition that an identifier names, found by its program. -/
def defOf (id : Ident) : TermElabM Name := do
  let n ← try realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L)) catch _ =>
    throwErrorAt id "pairs%: `{id.getId}` is not a `@[logic]` definition"
  return n.getPrefix

/-- **`pairs% q`**: the text of the query `q`, read from its definition. -/
elab "pairs% " id:ident : term => do
  let (Γ, r) ← readDef (← defOf id)
  textOf Γ r

/-- The proof that the program of `n` follows the text of `r`, if it does. -/
def agreement (n r : Name) : TermElabM Expr := do
  let (Γ, r) ← readDef r
  let ty ← mkAppM ``Follows #[Lean.mkConst (n ++ `L), ← textOf Γ r]
  let main ← mkFreshExprSyntheticOpaqueMVar ty
  let [g] ← Tactic.run main.mvarId! (Tactic.evalTactic (← `(tactic| intro n s; delta $(mkIdent (n ++ `L)))))
    | throwError "pair_agreement%: `{n}` has no program"
  prove r g
  mkExpectedTypeHint (← instantiateMVars main) ty

/-- **`pair_agreement% q`**: the generated program of `q` follows its text. -/
elab "pair_agreement% " id:ident : term => do
  let n ← defOf id
  agreement n n

/-- `pair_agreement% q for r`: the program of `q` follows the text of `r`, if it does. -/
elab "pair_agreement% " id:ident " for " other:ident : term => do agreement (← defOf id) (← defOf other)

end Cleap.REP166
