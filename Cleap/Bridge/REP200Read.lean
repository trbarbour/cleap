import Cleap.Bridge.REP167Read
import Cleap.Bridge.REP190Fuels

/-!
# Cleap.Bridge.REP200Read: the text with two fuels, read from a definition (step REP200, an experiment)

doc/TASK-LEAN-AFTER-1570.md, "REP200"; doc/DESIGN.md D3, D12, D23, D24, Q22; doc/reports/REPORT-REP200.md. Step REP190 has a recursive text
with two fuels, and its text and proof for a caller of a joined match were written by hand.

* **`fuels% f`**: the text of `f`, of type `REP190.Rec m`, where `m` is the number of the bits among its parameters.
* **`fuels_agreement% f`**: the proof that the generated program follows it, at every fuel and place, for every number tree.
  `fuels_agreement% f for g` tries the text of `g`.

**How it reads.** As step REP167 does. A match in the definition itself gives its branches the fuel of the definition. But a called definition that
begins with a match on a parameter, or takes a pair, is read as step REP178 does, with the rest of the fuel for what stands below its match.
`Text.placed` puts the arguments of the call into that text. A pair in a call must be written out as `(a, b)`. The match that opens it takes no
fuel then, since nothing is unknown.

**It isn't trusted.** The kernel checks the proof. What isn't in the fragment is named, and a refusal leaves no
declaration behind. **No command, rule or table reads this module.**
-/

namespace Cleap.REP190

open KicsLean Cleap.REP76
open Cleap.REP31 (push)
open Cleap.REP157 (Bit)
open Cleap.REP178 (Shape Var Env)

/-! ## Arguments that are pairs -/

/-- Where the caller has an argument: a bit is one of its variables, and a pair is there as such. -/
inductive Arg (Δ : Nat) : Shape → Type
  | bit (x : Fin Δ) : Arg Δ .bit
  | pair {a b : Shape} (u : Arg Δ a) (v : Arg Δ b) : Arg Δ (.pair a b)

/-- The arguments of a call. -/
inductive Args (Δ : Nat) : List Shape → Type
  | nil : Args Δ []
  | cons {a : Shape} {Γ : List Shape} (u : Arg Δ a) (f : Args Δ Γ) : Args Δ (a :: Γ)

def Args.get {Δ : Nat} : {Γ : List Shape} → {a : Shape} → Args Δ Γ → Var Γ a → Arg Δ a
  | _, _, .cons u _, .z => u
  | _, _, .cons _ f, .s x => f.get x

/-- A tree is this argument. -/
def Arg.Is {Δ : Nat} (env : Fin Δ → Bit) : {a : Shape} → Arg Δ a → a.Val → Prop
  | _, .bit x, t => Bool.L.toRef t = env x
  | _, .pair u v, t => ∃ t₁ t₂, t = _root_.Prod.L.mk t₁ t₂ ∧ u.Is env t₁ ∧ v.Is env t₂

def Args.Are {Δ : Nat} (env : Fin Δ → Bit) : {Γ : List Shape} → Args Δ Γ → Env Γ → Prop
  | _, .nil, _ => True
  | _, .cons u f, .cons t e => u.Is env t ∧ f.Are env e

section
variable {Δ : Nat} {env : Fin Δ → Bit}

theorem Arg.Is.bit {x : Fin Δ} {t : Own} (h : t.toRef = env x) : (Arg.bit x).Is env t := h
theorem Arg.Is.pair {a b : Shape} {u : Arg Δ a} {v : Arg Δ b} {t₁ : a.Val} {t₂ : b.Val} (h₁ : u.Is env t₁) (h₂ : v.Is env t₂) :
    (Arg.pair u v).Is env (_root_.Prod.L.mk t₁ t₂) := ⟨t₁, t₂, rfl, h₁, h₂⟩
theorem Args.Are.nil {e : Env []} : (Args.nil : Args Δ []).Are env e := trivial
theorem Args.Are.cons {a : Shape} {Γ : List Shape} {u : Arg Δ a} {f : Args Δ Γ} {t : a.Val} {e : Env Γ} (h : u.Is env t) (h' : f.Are env e) :
    (Args.cons u f).Are env (.cons t e) := ⟨h, h'⟩
end

theorem Args.Are.get {Δ : Nat} {env : Fin Δ → Bit} : ∀ {Γ : List Shape} {a : Shape} {f : Args Δ Γ} {e : Env Γ}, f.Are env e →
    ∀ x : Var Γ a, (f.get x).Is env (e.get x)
  | _, _, .cons _ _, .cons _ _, h, .z => h.1
  | _, _, .cons _ _, .cons _ _, h, .s x => Args.Are.get h.2 x

namespace Text

variable {rec : Bool} {m : Nat}

/-- **A text of step REP178 at the place of a call.** A pair that is there is opened at once. -/
def placed {Δ : Nat} : {Γ : List Shape} → REP178.Text Γ → Args Δ Γ → Text rec m Δ
  | _, .lit b, _ => .lit b
  | _, .var x, f => match f.get x with | .bit y => .var y
  | _, .test x t e, f => match f.get x with | .bit y => .test (.var y) (placed t f) (placed e f)
  | _, .split x q, f => match f.get x with | .pair u v => placed q (.cons u (.cons v f))
  | _, .enter q, f => .enter (placed q f)
  | _, .leave q, f => .leave (placed q f)

/-- **It runs as the called definition does**, at both fuels, and takes no label. -/
theorem placed_run (self : Calls m Bit) {Δ : Nat} {env : Fin Δ → Bit} : ∀ {Γ : List Shape} (q : REP178.Text Γ) (f : Args Δ Γ) (e : Env Γ),
    f.Are env e → ∀ (n o : Nat) (s : Supply) (k : Nat), (q.run n o e).toRef = (placed (rec := rec) q f).run self n o s env k
  | _, .lit b, _, _, _, _, _, _, _ => by cases b <;> rfl
  | _, .var x, f, e, h, _, _, _, _ => by
    have h := h.get x
    show Bool.L.toRef (e.get x) = _
    unfold placed
    generalize f.get x = a at h
    cases a with
    | bit y => exact h
  | _, .test x t u, f, e, h, n, o, s, k => by
    have hx := h.get x
    have iht := placed_run self t f e h
    have ihf := placed_run self u f e h
    show (REP178.onBit _ _ _ _ (e.get x)).toRef = _
    unfold placed
    generalize f.get x = a at hx
    cases a with
    | bit y =>
      show _ = REP31.test.G _ _ _ (env y)
      rw [← show Bool.L.toRef (e.get x) = env y from hx]
      induction e.get x with
      | false => exact ihf n o s _
      | true => exact iht n o s _
      | fail | cut => rfl
      | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
      | hole i =>
        refine congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun | 0 => ?_ | 1 => ?_ | _ + 2 => rfl)
        · cases n with
          | zero => rfl
          | succ n => exact ihf n o s _
        · cases n with
          | zero => rfl
          | succ n => exact iht n o s _
      | guard g c y ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
  | _, .split x q, f, e, h, n, o, s, k => by
    have hx := h.get x
    show (REP178.onPair _ _ (e.get x)).toRef = _
    unfold placed
    generalize f.get x = a at hx
    cases a with
    | pair u v =>
      obtain ⟨t₁, t₂, ht, h₁, h₂⟩ := hx
      rw [ht]
      exact placed_run self q (.cons u (.cons v f)) (.cons t₁ (.cons t₂ e)) ⟨h₁, h₂, h⟩ n o s k
  | _, .enter q, f, e, h, n, _, s, k => placed_run self q f e h n n s k
  | _, .leave q, f, e, h, _, o, s, k => placed_run self q f e h o o s k

end Text

namespace Writes

variable {n : Nat} {rec : Bool} {m Γ : Nat} {c : Calls m Bit} {s : Supply} {env : Fin Γ → Bit} {k : Nat}

/-- **A match in the definition itself.** Its branches are handed to it, so they have the fuel of the definition. -/
theorem match' {M : Match} (hM : IsTest M) {a t f : Text rec m Γ} {e : Own} {t' f' : Unit → Own}
    (he : Writes n c s env a e k) (hf : Writes n c s env f (f' ()) (a.next k))
    (ht : Writes n c s env t (t' ()) (f.next (a.next k))) : Writes n c s env (.enter (.test a (.leave t) (.leave f))) (M n f' t' e) k := by
  unfold Writes at *
  rw [hM, he, hf, ht]
  exact (Text.opened_const _ _ n _).symm

/-- **A call of a definition that step REP178 reads**, on bits and pairs that are there. -/
theorem fused {Δ : List Shape} (q : REP178.Text Δ) (f : Args Γ Δ) {a : Text rec m Γ} (ha : Text.placed q f = a) {e : Env Δ}
    (he : f.Are env e) {p : Own} (hp : p = q.run n n e) : Writes n c s env (.inside a) p k := by
  unfold Writes; rw [hp, ← ha]; exact Text.placed_run c q f e he n n (Supply.site k s) 0

end Writes

end Cleap.REP190

namespace Cleap.REP200

open Lean Meta Elab Term
open Cleap.REP190
open Cleap.REP167 (Name' Shape isBit vector cases index)

/-! ## Reading -/

/-- Why there is no text. -/
def refuse {α : Type} (what : MessageData) : MetaM α := throwError "fuels%: {what}"

/-- What a name stands for. -/
inductive Value
  | lit (b : Bool)
  | var (x : Name')

/-- An argument: a variable, or a pair of arguments. -/
inductive Tree
  | bit (x : Name')
  | pair (u v : Tree)

/-- **A body as it was read.** -/
inductive Reading
  | lit (b : Bool)
  | var (x : Name')
  | free
  | test (e t f : Reading)
  | bind (a b : Reading)
  | post (a b : Reading)
  | inside (f : Name) (a : Reading)
  /-- A call of a definition that step REP178 reads. -/
  | fused (f : Name) (q : REP178.Reading) (xs : List Tree)
  | self (xs : List Name')
  /-- The `i`-th bit among the arguments of the call behind it isn't a variable, so it is bound first. -/
  | arg (i : Nat) (a b : Reading)

/-- The names in scope. The number of the definition isn't among them. -/
abbrev Names := List (FVarId × Value)

/-- An expression outside the fragment, with the construct that it is. -/
def outside {α : Type} (e : Expr) : MetaM α := do
  let env ← getEnv
  let why : MessageData := match e.getAppFn.constName? with
    | some ``Logic.choice => "a choice `<|>`"
    | some ``Logic.unify => "an equality `=:=`"
    | some ``Logic.failed => "`failed`"
    | some c => m!"a use of `{Cleap.Meta.publicName env c}`"
    | none => "an expression without a rule"
  refuse m!"{why} is not in the fragment:{indentExpr e}"

/-- **An argument of a call**, read by `read` under `d` names, where `i` bits stand before it. A bit that isn't a variable is bound first.
`call` gets the new `d` and `i`. -/
def tree (read : Nat → Expr → MetaM Reading) : Nat → Nat → Nat → Expr → (Nat → Nat → Tree → MetaM Reading) → MetaM Reading
  | 0, _, _, _, _ => refuse "an argument is too deep"
  | fuel + 1, d, i, a, call => do
    if ← isBit a then
      match ← read d a with
      | .var x => call d (i + 1) (.bit x)
      | r => return .arg i r (← call (d + 1) (i + 1) (.bit (.bound d)))
    else match a.getAppFnArgs with
      | (``Prod.mk, #[_, _, u, v]) => tree read fuel d i u fun d i u => tree read fuel d i v fun d i v => call d i (.pair u v)
      | _ => refuse m!"an argument that is neither a bit nor a pair written as `(a, b)`:{indentExpr a}"

/-- All arguments of a call. -/
def trees (read : Nat → Expr → MetaM Reading) (call : Nat → List Tree → MetaM Reading) :
    Nat → Nat → List Tree → List Expr → MetaM Reading
  | d, _, done, [] => call d done.reverse
  | d, i, done, a :: as => tree read 64 d i a fun d i x => trees read call d i (x :: done) as

/-- Arguments that are all bits. -/
def bits (e : Expr) (xs : List Tree) : MetaM (List Name') := xs.mapM fun
  | .bit x => return x
  | .pair _ _ => refuse m!"a pair as an argument here:{indentExpr e}"

/-- **Reads a body** with `d` bound names. `self` is the definition with the name of the predecessor, if calls are allowed. -/
def read (self : Option (Shape × FVarId)) : Nat → Names → Nat → Expr → MetaM Reading
  | 0, _, _, _ => refuse "the definition is too deep"
  | fuel + 1, σ, d, e => do
    let e := e.headBeta
    if let .fvar x := e then
      match σ.find? (·.1 == x) with
      | some (_, .lit b) => return .lit b
      | some (_, .var x) => return .var x
      | none => refuse m!"the number `{e}` is used outside the call of the definition itself"
    if let .letE n ty v body _ := e then
      unless (← whnf ty).isConstOf ``Bool do refuse m!"the name `{n}` isn't a bit, its type is{indentExpr ty}"
      let a ← read self fuel σ d v
      return ← withLocalDeclD n ty fun y => do
        return .bind a (← read self fuel ((y.fvarId!, .var (.bound d)) :: σ) (d + 1) (body.instantiate1 y))
    if let some m ← matchMatcherApp? e then
      let #[x] := m.discrs | refuse m!"a match that isn't on one bit:{indentExpr e}"
      unless m.remaining.isEmpty && m.alts.size == 2 && (← isBit x) do refuse m!"a match that isn't on one bit:{indentExpr e}"
      let branch (b : Bool) : MetaM Reading := do
        let k ← Cleap.Bridge.Extract.altFor m (if b then ``Bool.true else ``Bool.false)
        let .lam _ _ body _ := m.alts[k]! | refuse m!"a branch that isn't read:{indentExpr m.alts[k]!}"
        if body.hasLooseBVars then refuse m!"a branch that isn't read:{indentExpr m.alts[k]!}"
        -- The generator puts the known bit in the place of the name that was matched on.
        let σ := match x with | .fvar x => (x, .lit b) :: σ | _ => σ
        read self fuel σ d body
      return .test (← read self fuel σ d x) (← branch true) (← branch false)
    match e.getAppFnArgs with
    | (``Bool.true, #[]) => return .lit true
    | (``Bool.false, #[]) => return .lit false
    | (``Logic.free, _) => return .free
    | (``Logic.ensure, #[_, a, b]) => return .post (← read self fuel σ d a) (← read self fuel σ d b)
    | (c, xs) =>
      if let some (f, p) := self then
        if c == `LogicSkel ++ f.name then
          let some x := xs[f.number]? | outside e
          unless xs.size == f.bits + 1 do outside e
          unless x == .fvar p do refuse m!"the number in the self-call isn't the predecessor:{indentExpr e}"
          return ← trees (read self fuel σ) (fun _ xs => return .self (← bits e xs)) d 0 [] (xs.toList.eraseIdx f.number)
      let env ← getEnv
      if (Structural.eqnInfoExt.find? env c).isSome then outside e
      unless (`LogicSkel).isPrefixOf c do outside e
      let some v := (env.find? c).bind Cleap.Meta.valueOrProof? | outside e
      let f := c.replacePrefix `LogicSkel .anonymous
      -- A match on a parameter is joined with what stands below it, so the definition has a body `f.G` of its own.
      if env.contains (f ++ `G) || !(← xs.allM isBit) then
        let (Γ, q) ← REP178.readDef f
        unless Γ.length == xs.size do outside e
        return ← trees (read self fuel σ) (fun _ xs => return .fused f q xs) d 0 [] xs.toList
      let v ← Cleap.Bridge.Extract.bare v
      -- Another definition: its parameters stand for the arguments, and it can't see the names of its caller.
      trees (read self fuel σ) (fun d ys => lambdaBoundedTelescope v xs.size fun ps body => do
        unless ps.size == xs.size do outside e
        return .inside f (← read none fuel ((ps.toList.map (·.fvarId!)).zip ((← bits e ys).map .var)) d body)) d 0 [] xs.toList

/-- **The readings of the two branches.** -/
def readDef (f : Name) : MetaM (Shape × Reading × Reading) := do
  let (sh, v) ← REP167.shape f
  lambdaTelescope v fun xs body => do
    let x := xs[sh.number]!
    let σ : Names := ((xs.toList.eraseIdx sh.number).map (·.fvarId!)).zipIdx.map fun (x, i) => (x, .var (.param i))
    let base ← read none 1000 σ 0 (← REP167.at' m!"`{f}`" (body.replaceFVar x (Lean.mkConst ``Cleap.Std.N.zero)))
    let step ← withLocalDeclD `k (Lean.mkConst ``Cleap.Std.N) fun k => do
      read (some (sh, k.fvarId!)) 1000 σ 0 (← REP167.at' m!"`{f}`" (body.replaceFVar x (mkApp (Lean.mkConst ``Cleap.Std.N.succ) k)))
    return (sh, base, step)

/-! ## The text -/

/-- The variable of an argument that is a bit. -/
def bitOf (d : Nat) (names : List Tree) (x : Nat) : TermElabM Term := match names[x]? with
  | some (.bit x) => `(Text.var $(index d x))
  | _ => throwError "fuels%: a variable of a called definition has the wrong type"

/-- **`Text.placed`, worked out**: the text of a called definition for the arguments `names`, by level. -/
def placed (d : Nat) : List Tree → REP178.Reading → TermElabM Term
  | _, .lit b => do `(Text.lit $(quote b))
  | names, .var x => bitOf d names x
  | names, .test x t f => do `(Text.test $(← bitOf d names x) $(← placed d names t) $(← placed d names f))
  | names, .split x q => match names[x]? with
    | some (.pair u v) => placed d (names ++ [v, u]) q
    | _ => throwError "fuels%: a variable of a called definition has the wrong type"
  | names, .enter q => do `(Text.enter $(← placed d names q))
  | names, .leave q => do `(Text.leave $(← placed d names q))

/-- **The text of a reading** under `d` bound names. -/
def text (d : Nat) : Reading → TermElabM Term
  | .lit b => do `(Text.lit $(quote b))
  | .var x => `(Text.var $(index d x))
  | .free => `(Text.free)
  | .test e t f => do `(Text.enter (Text.test $(← text d e) (Text.leave $(← text d t)) (Text.leave $(← text d f))))
  | .bind a b | .arg _ a b => do `(Text.bind $(← text d a) $(← text (d + 1) b))
  | .post a b => do `(Text.post $(← text d a) $(← text d b))
  | .inside _ a => do `(Text.inside $(← text d a))
  | .fused _ q xs => do `(Text.inside $(← placed d xs.reverse q))
  | .self xs => do `(Text.self rfl $(← vector (xs.map (index d))))

/-- The text of a definition. -/
def textOf (sh : Shape) (base step : Reading) : TermElabM Expr := do
  let e ← `(({ base := $(← text 0 base), step := $(← text 0 step) } : Rec $(quote sh.bits)))
  let e ← withoutErrToSorry (elabTerm e none)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-! ## The proof -/

/-- What the prover knows of the program. -/
structure Site where
  shape : Shape
  /-- The body of the program with the arguments in a function, at the fuel and the number of the call. -/
  call : Term
  /-- What is known of the self-call. -/
  known : Term

/-- The parts of a goal `Writes n self s env a t k`: the text `a`, the program `t` and the label `k`. -/
def parts (g : MVarId) : MetaM (Expr × Expr × Expr) := g.withContext do
  let args := (← instantiateMVars (← g.getType)).getAppArgs
  return (args[7]!, args[8]!, args[9]!)

/-- The same goal with the program `t`. -/
def withProgram (g : MVarId) (t : Expr) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  g.change (mkAppN ty.getAppFn (ty.getAppArgs.set! 8 t))

/-- The text and the program differ. -/
def differ {α : Type} (what : MessageData) (g : MVarId) : MetaM α := g.withContext do
  let (a, t, k) ← parts g
  throwError "fuels_agreement%: the text has {what} here, with the label {← reduce k}:{indentExpr (← whnfR a)}\n{
    ""}and the generated program has{indentExpr t}"

/-- One rule for a goal, with the number of its premises. The construct picks it, so nothing is searched. -/
def rule (what : MessageData) (g : MVarId) (r : Term) (count : Nat) : TermElabM (List MVarId) := g.withContext do
  let gs ← try
      withoutErrToSorry (Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic (← `(tactic| refine $r)))))
    catch _ => differ what g
  unless gs.length == count do differ what g
  return gs

/-- A bound expression of the program, `t = body e`, is proved once. -/
def bound (what : MessageData) (g : MVarId) (e body : Expr) : TermElabM (MVarId × MVarId) := g.withContext do
  let [g₁, g₂] ← rule what g (← `(Writes.bind (e := $(← exprToSyntax e)) (body := $(← exprToSyntax body)) ?_ ?_)) 2
    | differ what g
  let (_, g₂) ← g₂.intro1P
  return (g₁, g₂)

/-- The bits in an argument of the program, those in a pair that is there too, each changed by `f`, which gets its number from `i` on. -/
def leaves (f : Nat → Expr → Expr) : Nat → Nat → Expr → MetaM (Expr × Nat)
  | 0, i, a => return (a, i)
  | fuel + 1, i, a => do
    if (← whnf (← inferType a)).isConstOf ``_root_.Bool.L then return (f i a, i + 1)
    match a.getAppFnArgs with
    | (``_root_.Prod.L.mk, #[α, β, u, v]) =>
      let (u, i) ← leaves f fuel i u
      let (v, i) ← leaves f fuel i v
      return (mkAppN a.getAppFn #[α, β, u, v], i)
    | _ => return (a, i)

/-- The same for all arguments of a call. -/
def callLeaves (f : Nat → Expr → Expr) (t : Expr) : MetaM Expr := do
  let (args, _) ← t.getAppArgs.foldlM (fun (done, i) a => return (done.push (← leaves f 64 i a).1, (← leaves f 64 i a).2)) (#[], 0)
  return mkAppN t.getAppFn args

/-- The `i`-th bit among the arguments of a call. -/
def leaf? (t : Expr) (i : Nat) : MetaM (Option Expr) := do
  let found ← IO.mkRef Option.none
  let mark (j : Nat) (a : Expr) : Expr := if i == j then mkApp (.const `found []) a else a
  let t' ← callLeaves mark t
  if let some e := t'.find? (·.isAppOfArity `found 1) then found.set (some e.appArg!)
  found.get

/-- The places of the bits among the arguments of a call. -/
def bitArgs (g : MVarId) (t : Expr) : MetaM (List Nat) := g.withContext do
  let args := t.getAppArgs
  (List.range args.size).filterM fun k => return (← whnf (← inferType args[k]!)).isConstOf ``_root_.Bool.L

/-- The program without the names that only the generator gives: it names the bit of some matches first. -/
def strip : Nat → Expr → Expr
  | 0, t => t
  | fuel + 1, t => match t.headBeta with
    | .letE _ _ e body _ => strip fuel (body.instantiate1 e)
    | t => t

/-- An argument as a term of `Arg`, and the proof that the program has it. -/
def argTerm (d : Nat) : Tree → TermElabM Term
  | .bit x => `(Arg.bit $(index d x))
  | .pair u v => do `(Arg.pair $(← argTerm d u) $(← argTerm d v))

def argProof : Tree → TermElabM Term
  | .bit _ => `(Arg.Is.bit rfl)
  | .pair u v => do `(Arg.Is.pair $(← argProof u) $(← argProof v))

/-- **Proves a goal `Writes n self s env a t k` for the text of a reading** under `d` bound names, by recursion on the reading. -/
def prove (site : Site) : Nat → Reading → MVarId → TermElabM Unit
  | d, .bind a b, g => do
    let .letE x ty e body _ := (← parts g).2.1.headBeta | differ "a `let`" g
    let (g₁, g₂) ← bound "a `let`" g e (.lam x ty body .default)
    prove site d a g₁; prove site (d + 1) b g₂
  | _, .lit b, g => do last m!"the bit `{b}`" (← stripped g) (← `(Writes.lit $(quote b)))
  | _, .var _, g => do last "a variable" (← stripped g) (← `(Writes.var _ rfl))
  | _, .free, g => do last "a draw" (← stripped g) (← `(Writes.free))
  | d, .test e t f, g => do
    let g ← stripped g
    let some (.str c "L") := (← parts g).2.1.getAppFn.constName? | differ "a match" g
    let [g₁, g₂, g₃] ← rule "a match" g (← `(Writes.match' (M := $(mkIdent (c ++ `L)))
      (Cleap.REP76.isTest $(mkIdent (c ++ `G))) ?_ ?_ ?_)) 3 | differ "a match" g
    prove site d e g₁; prove site d f g₂; prove site d t g₃
  | d, .post a b, g => do
    let g ← stripped g
    let [g₁, g₂] ← rule "`&>`" g (← `(Writes.post ?_ ?_)) 2 | differ "`&>`" g
    prove site d a g₁; prove site d b g₂
  | d, .inside f a, g => do
    let what := m!"the body of `{f}`"
    let g ← stripped g
    unless (← parts g).2.1.isAppOf (f ++ `L) do differ what g
    let [g'] ← rule what g (← `(Writes.inside ?_)) 1 | differ what g
    let some t ← g'.withContext do delta? (← parts g').2.1 | differ what g
    prove site d a (← withProgram g' t)
  | d, .fused f _ xs, g => do
    let what := m!"the joined match of `{f}`"
    let g ← stripped g
    let t := (← parts g).2.1
    unless t.isAppOf (f ++ `L) do differ what g
    let args ← (t.getAppArgs.toList.drop 1).mapM fun a => g.withContext (exprToSyntax a)
    unless args.length == xs.length do differ what g
    let id := mkIdent f
    let env ← args.foldrM (fun a e => `(REP178.Env.cons $a $e)) (← `(REP178.Env.nil))
    let places ← xs.foldrM (fun x e => do `(Args.cons $(← argTerm d x) $e)) (← `(Args.nil))
    let proofs ← xs.foldrM (fun x e => do `(Args.Are.cons $(← argProof x) $e)) (← `(Args.Are.nil))
    let [g₀, g₁, g₂] ← rule what g (← `(Writes.fused (joined% $id) $places ?_ (e := $env) ?_ ?_)) 3 | differ what g
    last what g₀ (← `(rfl))
    last what g₁ proofs
    last what g₂ (← `((joined_agreement% $id) _ $(args.toArray)*))
  | _, .self _, g => do
    let what : MessageData := "the call of the definition itself"
    let g ← stripped g
    let t := (← parts g).2.1
    let ks ← bitArgs g t
    unless t.isAppOf (site.shape.name ++ `G) && ks.length == site.shape.bits do differ what g
    let env ← ks.mapM fun k => g.withContext (exprToSyntax t.getAppArgs[k]!)
    let each ← cases env.length
    last what g (← `(Writes.self (m := $(quote site.shape.bits)) (q := $site.call) $site.known rfl _ $(← vector env) $each))
  | d, .arg i a b, g => do
    let what : MessageData := "an argument that is bound first"
    let g ← stripped g
    let t := (← parts g).2.1
    let some e ← g.withContext (leaf? t i) | differ what g
    let body ← g.withContext (callLeaves (fun j a => if i == j then .bvar 0 else a) t)
    let (g₁, g₂) ← bound what g e (.lam `y (Lean.mkConst ``_root_.Bool.L) body .default)
    prove site d a g₁; prove site (d + 1) b g₂
where
  stripped (g : MVarId) : TermElabM MVarId := do withProgram g (strip 100 (← parts g).2.1)
  last (what : MessageData) (g : MVarId) (r : Term) : TermElabM Unit := do discard <| rule what g r 0

/-- If `x` fails, the matches that Lean has declared for it go away. -/
def leavingNothing {α : Type} (x : TermElabM α) : TermElabM α := do
  let env ← getEnv
  try x catch e => setEnv env; throw e

/-- **The proof** that the program of `f` follows the text of `h`. -/
def agreement (f h : Name) : TermElabM Expr := leavingNothing do
  let (sh, _) ← REP167.shape f
  let (sh', base, step) ← readDef h
  unless sh.bits == sh'.bits do throwError "fuels_agreement%: `{f}` has {sh.bits} bits as arguments, and `{h}` has {sh'.bits}"
  let takesPlace ← forallTelescope (← getConstInfo (f ++ `L)).type fun xs _ => xs.anyM fun x =>
    return (← inferType x).isConstOf ``KicsLean.Supply
  unless takesPlace do
    throwError "fuels_agreement%: `{f}` has no draw, so its program takes no place for labels. There is no rule for that"
  let r ← textOf sh' base step
  let r' ← exprToSyntax r
  let (L, G) := (mkIdent (f ++ `L), mkIdent (f ++ `G))
  let number := Lean.mkConst ``Cleap.Std.N.L
  -- The order of the arguments in the generated body, and in the program below that it takes.
  let order (ty : Expr) (skip : Nat) : MetaM (List Bool) := forallTelescope ty fun xs _ =>
    (xs.toList.drop skip).mapM fun x => return (← inferType x) == number
  let ty := (← getConstInfo (f ++ `G)).type
  let outer ← order ty 3
  let inner ← order ty.bindingDomain! 1
  let ats (e : Term) : TermElabM (List Term) := (List.range sh.bits).mapM fun i => `($e $(quote i))
  -- The bits `bs` in their order, with the number `x` where it stands.
  let place (ns : List Bool) (x : Term) (bs : List Term) : List Term :=
    (ns.foldl (fun (acc, bs) isNumber => if isNumber then (x :: acc, bs) else match bs with
      | b :: bs => (b :: acc, bs)
      | [] => (acc, [])) (([] : List Term), bs)).1.reverse
  let bs : List Term := (List.range sh.bits).map fun i => mkIdent (.mkSimple s!"b{i}")
  let below ← `(fun s $((place inner (← `(y)) bs).toArray)* => k s y $(← vector bs))
  let front := (List.range (sh.bits + 1)).map (· == sh.number)
  let program ← `(fun n s x e => $L n s $((place front (← `(x)) (← ats (← `(e)))).toArray)*)
  let body ← `(fun k n s x e => $G $below n s $((place outer (← `(x)) (← ats (← `(e)))).toArray)*)
  let eta ← cases sh.bits
  let goal ← elabTermEnsuringType (← `(Follows $program $r')) (some (.sort .zero))
  synthesizeSyntheticMVarsNoPostponing
  let main ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars goal)
  let gs ← withoutErrToSorry <| Tactic.run main.mvarId! <| Tactic.withoutRecover <| Tactic.evalTactic (← `(tactic|
    refine Rec.follows $body (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
      (fun k n s i e => (funext $eta : $(← vector (← ats (← `(e)))) = e) ▸
        congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)) ?_ ?_))
  let [g₀, g₁] := gs | throwError "fuels_agreement%: `{f}.G` doesn't have the generator's equations"
  -- The goal of a branch, with the program's body in it.
  let start (g : MVarId) (names : List Name) (reading : Reading) : TermElabM Unit := do
    let (xs, g) ← g.introN names.length names
    g.withContext do
      let t := (← parts g).2.1.headBeta
      let g ← withProgram g (← REP167.bodyAt f t.getAppArgs)
      let (call, known) ← match ← xs.toList.mapM fun x => exprToSyntax (.fvar x) with
        | [k, n, _, x, _, _, h] => pure (← `(fun s e => $body $k $n s $x e), h)
        -- At `zero` the text can't have a call of the definition itself.
        | _ => pure (← `(fun _ _ => .fail), ← `(rfl))
      prove { shape := sh, call, known } 0 reading g
  start g₀ [`k, `n, `s, `e] base
  start g₁ [`k, `n, `s, `x, `e, `self, `h] step
  mkExpectedTypeHint (← instantiateMVars main) (← instantiateMVars goal)

/-- The definition that an identifier names, found by its program. -/
def defOf (id : Ident) : TermElabM Name := do
  let n ← try realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L)) catch _ =>
    throwErrorAt id "fuels%: `{id.getId}` is not a `@[logic]` definition"
  return n.getPrefix

/-- **`fuels% f`**: the text of `f` with both fuels, read from its definition. -/
elab "fuels% " id:ident : term => do
  let (sh, base, step) ← readDef (← defOf id)
  leavingNothing (textOf sh base step)

/-- **`fuels_agreement% f`**: the generated program of `f` follows its text, at every fuel. -/
elab "fuels_agreement% " id:ident : term => do
  let f ← defOf id
  agreement f f

/-- `fuels_agreement% f for g`: the program of `f` follows the text of `g`, if it does. -/
elab "fuels_agreement% " id:ident " for " other:ident : term => do agreement (← defOf id) (← defOf other)

end Cleap.REP200
