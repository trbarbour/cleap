import Cleap.Meta.Body
import Cleap.Bridge.Extract
import Cleap.Bridge.REP157Recursion
import Cleap.Bridge.REP96Exact
import Cleap.Std.ProdInst

/-!
# Cleap.Bridge.REP178Joined: matches that the generator joins, with the fuel of each level (step REP178, an experiment)

doc/TASK-LEAN-AFTER-1440.md, "REP178"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP178.md. Steps REP166 and REP167
stopped at the same place. Where a match on a component stands right below the match on its pair, or where a definition begins with a
match on its parameter, the generator writes one recursion for the levels. Each unknown that it opens takes one unit of fuel, and
what stands below has only the rest.

* `Text Γ`: matches on bits and pairs, nested to any depth, over parameters of the types `Γ`. `run n o` has two fuels: `n` is what
  the joined match has left, and `o` what its caller had. **`enter`** begins a match of its own, with all the fuel there is.
  **`leave`** goes back to the caller's fuel.
* A definition that begins with a match on a parameter has no `leave`: **its branches run on the rest of the fuel**. A match that is
  written behind a `let` or in a branch gets the ends of its branches from outside, so they have the caller's fuel. A match that
  stands directly in such a branch doesn't: it runs on the rest too.
* **`joined% f`** reads the text of `f` from its definition, and **`joined_agreement% f`** proves that the generated program is this
  text, at every fuel and for all trees as arguments, open or not. `joined_agreement% f for g` tries the text of `g`.
* **`need`**, `run_whole`: a fuel from which on nothing is cut.
* **`called_ref`**, `writes_called`: a call of a definition that is one match is step REP157's text, if its branches use no fuel. So a
  recursive caller with such a call follows its text.

**It isn't trusted**: the kernel checks the proof. **No command, rule or table reads this module.**
-/

namespace Cleap.REP178

open KicsLean Cleap.REP76
open Cleap.REP96 (Whole)

/-! ## Types and arguments -/

/-- A bit, or a pair of such types. -/
inductive Shape
  | bit
  | pair (a b : Shape)
  deriving DecidableEq

/-- The generated trees of a type. -/
@[reducible] def Shape.Val : Shape → Type
  | .bit => Own
  | .pair a b => _root_.Prod.L a.Val b.Val

/-- An unknown of a type. -/
@[reducible] def Shape.hole : (a : Shape) → ID → a.Val
  | .bit, i => .hole i
  | .pair _ _, i => .hole i

/-- A parameter or a component, by its place from the last one. -/
inductive Var : List Shape → Shape → Type
  | z {Γ : List Shape} {a : Shape} : Var (a :: Γ) a
  | s {Γ : List Shape} {a b : Shape} (x : Var Γ a) : Var (b :: Γ) a

/-- Trees for all of them. -/
inductive Env : List Shape → Type
  | nil : Env []
  | cons {a : Shape} {Γ : List Shape} (v : a.Val) (e : Env Γ) : Env (a :: Γ)

@[reducible] def Env.get : {Γ : List Shape} → {a : Shape} → Env Γ → Var Γ a → a.Val
  | _, _, .cons v _, .z => v
  | _, _, .cons _ e, .s x => e.get x

/-! ## The text -/

/-- **A body with matches**, over the types `Γ`. -/
inductive Text : List Shape → Type
  | lit {Γ : List Shape} (b : Bool) : Text Γ
  | var {Γ : List Shape} (x : Var Γ .bit) : Text Γ
  /-- A level of a joined match: `match x with | true => t | false => f`. -/
  | test {Γ : List Shape} (x : Var Γ .bit) (t f : Text Γ) : Text Γ
  /-- A level of a joined match: `match x with | (u, v) => q`. The components are the last two variables. -/
  | split {Γ : List Shape} {a b : Shape} (x : Var Γ (.pair a b)) (q : Text (a :: b :: Γ)) : Text Γ
  /-- A match of its own begins, with all the fuel that is there. -/
  | enter {Γ : List Shape} (q : Text Γ) : Text Γ
  /-- The match ends, and its branch has the caller's fuel. -/
  | leave {Γ : List Shape} (q : Text Γ) : Text Γ

/-- What an opened unknown goes on with: one unit of fuel less, or a cut. -/
def after (f : Nat → Own) : Nat → Own
  | 0 => .cut
  | n + 1 => f n

/-- The branches of an unknown bit. -/
def two (f t : Own) : Nat → Own
  | 0 => f
  | 1 => t
  | _ + 2 => .fail

/-- The branch of an unknown pair. -/
def one (t : Own) : Nat → Own
  | 0 => t
  | _ + 1 => .fail

/-- A match on a bit: what it gives for `false` and `true`, and for both once more if the bit was unknown. -/
def onBit (f t f' t' : Own) : Own → Own
  | .false => f
  | .true => t
  | .choice i ars alts => .choice i ars fun j => onBit f t f' t' (alts j)
  | .fail => .fail
  | .hole i => .choice i [0, 0] (two f' t')
  | .guard g c x => .guard g c (onBit f t f' t' x)
  | .cut => .cut

/-- A match on a pair: what it gives for the components, and for an unknown pair. -/
def onPair {A B : Type} (q : A → B → Own) (h : ID → Own) : _root_.Prod.L A B → Own
  | .mk a b => q a b
  | .choice i ars alts => .choice i ars fun j => onPair q h (alts j)
  | .fail => .fail
  | .hole i => .choice i [2] (one (h i))
  | .guard g c x => .guard g c (onPair q h x)
  | .cut => .cut

namespace Text

/-- **What the generator writes**, with the fuel `n` for the joined match and `o` for its caller. -/
def run : {Γ : List Shape} → Text Γ → Nat → Nat → Env Γ → Own
  | _, .lit b, _, _, _ => bif b then .true else .false
  | _, .var x, _, _, e => e.get x
  | _, .test x t f, n, o, e => onBit (f.run n o e) (t.run n o e) (after (f.run · o e) n) (after (t.run · o e) n) (e.get x)
  | _, .split (a := a) (b := b) x q, n, o, e => onPair (fun u v => q.run n o (.cons u (.cons v e)))
      (fun i => after (fun n => q.run n o (.cons (a.hole (.arg 0 i)) (.cons (b.hole (.arg 1 i)) e))) n) (e.get x)
  | _, .enter q, n, _, e => q.run n n e
  | _, .leave q, _, o, e => q.run o o e

/-- The fuel that a text needs, for the joined match and for its caller. -/
def costs : {Γ : List Shape} → Text Γ → Nat × Nat
  | _, .lit _ => (0, 0)
  | _, .var _ => (0, 0)
  | _, .test _ t f => (max t.costs.1 f.costs.1 + 1, max t.costs.2 f.costs.2)
  | _, .split _ q => (q.costs.1 + 1, q.costs.2)
  | _, .enter q => (max q.costs.1 q.costs.2, 0)
  | _, .leave q => (0, max q.costs.1 q.costs.2)

/-- **The fuel from which on nothing is cut.** -/
def need {Γ : List Shape} (q : Text Γ) : Nat := max q.costs.1 q.costs.2

end Text

/-! ## Nothing is cut from `need` on -/

/-- A tree of pairs in which nothing is cut. -/
inductive WholePair {A B : Type} (P : A → Prop) (Q : B → Prop) : _root_.Prod.L A B → Prop
  | mk {a : A} {b : B} : P a → Q b → WholePair P Q (.mk a b)
  | choice {i : ID} {ars : List Nat} {alts : Nat → _root_.Prod.L A B} :
      (∀ j, WholePair P Q (alts j)) → WholePair P Q (.choice i ars alts)
  | fail : WholePair P Q .fail
  | hole {i : ID} : WholePair P Q (.hole i)
  | guard {g : ID} {bs : Binds} {x : _root_.Prod.L A B} : WholePair P Q x → WholePair P Q (.guard g (.bind bs) x)

/-- Nothing is cut in an argument. -/
def Shape.Whole : (a : Shape) → a.Val → Prop
  | .bit => fun t => REP96.Whole t.toRef
  | .pair a b => WholePair a.Whole b.Whole

theorem Shape.hole_whole : ∀ (a : Shape) (i : ID), a.Whole (a.hole i)
  | .bit, _ => .hole
  | .pair _ _, _ => .hole

def Env.Whole : {Γ : List Shape} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (a := a) v e => a.Whole v ∧ e.Whole

theorem Env.Whole.cons {a : Shape} {Γ : List Shape} {v : a.Val} {e : Env Γ} (hv : a.Whole v) (he : e.Whole) : (Env.cons v e).Whole :=
  ⟨hv, he⟩

theorem Env.get_whole : ∀ {Γ : List Shape} {a : Shape} {e : Env Γ}, e.Whole → ∀ x : Var Γ a, a.Whole (e.get x)
  | _, _, .cons _ _, h, .z => h.1
  | _, _, .cons _ _, h, .s x => get_whole h.2 x

theorem onBit_whole {f t f' t' : Own} (hf : Whole f.toRef) (ht : Whole t.toRef) (hf' : Whole f'.toRef) (ht' : Whole t'.toRef) :
    ∀ x : Own, Whole x.toRef → Whole (onBit f t f' t' x).toRef := by
  intro x
  induction x with
  | false => exact fun _ => hf
  | true => exact fun _ => ht
  | choice i ars alts ih => exact fun h => match h with | .choice h => .choice fun j => ih j (h j)
  | fail => exact fun _ => .fail
  | hole i => exact fun _ => .choice fun
    | 0 => hf'
    | 1 => ht'
    | _ + 2 => .fail
  | guard g c x ih => exact fun h => match c, h with | _, .guard h => .guard (ih h)
  | cut => exact fun h => nomatch h

theorem onPair_whole {A B : Type} {P : A → Prop} {Q : B → Prop} {q : A → B → Own} {h : ID → Own}
    (hq : ∀ a b, P a → Q b → Whole (q a b).toRef) (hh : ∀ i, Whole (h i).toRef) {x : _root_.Prod.L A B} (hx : WholePair P Q x) :
    Whole (onPair q h x).toRef := by
  induction hx with
  | mk ha hb => exact hq _ _ ha hb
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | hole => exact .choice fun
    | 0 => hh _
    | _ + 1 => .fail
  | guard _ ih => exact .guard ih

theorem after_whole {f : Nat → Own} {c n : Nat} (h : ∀ n, c ≤ n → Whole (f n).toRef) (hn : c + 1 ≤ n) : Whole (after f n).toRef :=
  match n, hn with
  | _ + 1, hn => h _ (Nat.le_of_succ_le_succ hn)

theorem costs_whole : ∀ {Γ : List Shape} (q : Text Γ) (n o : Nat) (e : Env Γ), q.costs.1 ≤ n → q.costs.2 ≤ o → e.Whole →
    Whole (q.run n o e).toRef
  | _, .lit b, _, _, _, _, _, _ => by cases b <;> constructor
  | _, .var x, _, _, _, _, _, he => Env.get_whole he x
  | _, .test x t f, n, o, e, hn, ho, he => by
    have ht := Nat.le_max_left t.costs.1 f.costs.1
    have hf := Nat.le_max_right t.costs.1 f.costs.1
    have ot := Nat.le_trans (Nat.le_max_left t.costs.2 f.costs.2) ho
    have of := Nat.le_trans (Nat.le_max_right t.costs.2 f.costs.2) ho
    have hm := Nat.le_of_succ_le hn
    exact onBit_whole (costs_whole f n o e (Nat.le_trans hf hm) of he) (costs_whole t n o e (Nat.le_trans ht hm) ot he)
      (after_whole (fun n h => costs_whole f n o e (Nat.le_trans hf h) of he) hn)
      (after_whole (fun n h => costs_whole t n o e (Nat.le_trans ht h) ot he) hn) _ (Env.get_whole he x)
  | _, .split x q, n, o, e, hn, ho, he =>
    onPair_whole (fun u v hu hv => costs_whole q n o (.cons (a := _) u (.cons (a := _) v e)) (Nat.le_of_succ_le hn) ho
        (.cons hu (.cons hv he)))
      (fun _ => after_whole (fun n h => costs_whole q n o (.cons _ (.cons _ e)) h ho
        (.cons (Shape.hole_whole _ _) (.cons (Shape.hole_whole _ _) he))) hn)
      (Env.get_whole he x)
  | _, .enter q, n, _, e, hn, _, he =>
    costs_whole q n n e (Nat.le_trans (Nat.le_max_left _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hn) he
  | _, .leave q, _, o, e, _, ho, he =>
    costs_whole q o o e (Nat.le_trans (Nat.le_max_left _ _) ho) (Nat.le_trans (Nat.le_max_right _ _) ho) he

/-- **From `need` on a text cuts nothing**, for arguments in which nothing is cut, such as unknowns. -/
theorem run_whole {Γ : List Shape} (q : Text Γ) {n : Nat} (hn : q.need ≤ n) {e : Env Γ} (he : e.Whole) : Whole (q.run n n e).toRef :=
  costs_whole q n n e (Nat.le_trans (Nat.le_max_left _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hn) he

/-! ## Agreement -/

/-- **The program `F` is the text `q`**, at all fuels. The second fuel is that of the closures that a match gets from outside. -/
def Agrees {Γ : List Shape} (F : Nat → Nat → Own) (q : Text Γ) (e : Env Γ) : Prop := ∀ n o, F n o = q.run n o e

/-- The equations of a joined match in a bit. An unknown is opened with one unit of fuel less. -/
structure IsBit (g : Nat → Nat → Own → Own) : Prop where
  choice : ∀ n o i ars alts, g n o (.choice i ars alts) = .choice i ars fun j => g n o (alts j)
  fail : ∀ n o, g n o .fail = .fail
  guard : ∀ n o i c x, g n o (.guard i c x) = .guard i c (g n o x)
  cut : ∀ n o, g n o .cut = .cut
  hole : ∀ n o i, g n o (.hole i) = .choice i [0, 0] (two (after (g · o .false) n) (after (g · o .true) n))

/-- The equations of a joined match in a pair. -/
structure IsPair {a b : Shape} (g : Nat → Nat → (Shape.pair a b).Val → Own) : Prop where
  choice : ∀ n o i ars alts, g n o (.choice i ars alts) = .choice i ars fun j => g n o (alts j)
  fail : ∀ n o, g n o .fail = .fail
  guard : ∀ n o i c x, g n o (.guard i c x) = .guard i c (g n o x)
  cut : ∀ n o, g n o .cut = .cut
  hole : ∀ n o i, g n o (.hole i) = .choice i [2] (one (after (g · o (.mk (a.hole (.arg 0 i)) (b.hole (.arg 1 i)))) n))

namespace Agrees

variable {Γ : List Shape} {e : Env Γ}

theorem lit (b : Bool) : Agrees (fun _ _ => bif b then .true else .false) (.lit b) e := fun _ _ => rfl
theorem var (x : Var Γ .bit) : Agrees (fun _ _ => e.get x) (.var x) e := fun _ _ => rfl

/-- **A level on a bit.** -/
theorem test {g : Nat → Nat → Own → Own} (h : IsBit g) (x : Var Γ .bit) {t f : Text Γ} (ht : Agrees (g · · .true) t e)
    (hf : Agrees (g · · .false) f e) : Agrees (fun n o => g n o (e.get x)) (.test x t f) e := by
  intro n o
  show g n o (e.get x) = onBit _ _ _ _ (e.get x)
  induction e.get x with
  | false => exact hf n o
  | true => exact ht n o
  | choice i ars alts ih => rw [h.choice]; exact congrArg (_root_.Bool.L.choice i ars) (funext ih)
  | fail => exact h.fail n o
  | hole i =>
    rw [h.hole]
    exact congrArg (_root_.Bool.L.choice i [0, 0]) (by rw [funext fun n => hf n o, funext fun n => ht n o])
  | guard i c x ih => rw [h.guard]; exact congrArg (_root_.Bool.L.guard i c) ih
  | cut => exact h.cut n o

/-- **A level on a pair.** -/
theorem split {a b : Shape} {g : Nat → Nat → (Shape.pair a b).Val → Own} (h : IsPair g) (x : Var Γ (.pair a b))
    {q : Text (a :: b :: Γ)} (hq : ∀ (u : a.Val) (v : b.Val), Agrees (g · · (.mk u v)) q (.cons u (.cons v e))) :
    Agrees (fun n o => g n o (e.get x)) (.split x q) e := by
  intro n o
  show g n o (e.get x) = onPair _ _ (e.get x)
  generalize e.get x = y
  induction y using _root_.Prod.L.rec with
  | mk u v => exact hq u v n o
  | choice i ars alts ih => rw [h.choice]; exact congrArg (_root_.Bool.L.choice i ars) (funext ih)
  | fail => exact h.fail n o
  | hole i => rw [h.hole]; exact congrArg (_root_.Bool.L.choice i [2]) (by rw [funext fun n => hq _ _ n o])
  | guard i c x ih => rw [h.guard]; exact congrArg (_root_.Bool.L.guard i c) ih
  | cut => exact h.cut n o

theorem enter {F : Nat → Nat → Own} {q : Text Γ} (h : Agrees F q e) : Agrees (fun n _ => F n n) (.enter q) e := fun n _ => h n n
theorem leave {F : Nat → Own} {q : Text Γ} (h : Agrees (fun n _ => F n) q e) : Agrees (fun _ o => F o) (.leave q) e := fun _ o => h o o
/-- The generator's equations, at fuel 0 and at a successor. -/
theorem step {F F' : Nat → Nat → Own} {q : Text Γ} (h : ∀ n o, F n o = F' n o) (h' : Agrees F' q e) : Agrees F q e := fun n o =>
  (h n o).trans (h' n o)

end Agrees

/-! ## A call in the text of step REP157 -/

/-- A text that uses no fuel. -/
def Text.still {Γ : List Shape} (q : Text Γ) : Prop := ∀ n o n' o' e, q.run n o e = q.run n' o' e

/-- **One level whose branches use no fuel is an ordinary match.** So it doesn't matter there that a definition's branches have less
fuel. -/
theorem called_ref {Γ : List Shape} (x : Var Γ .bit) {t f : Text Γ} (ht : t.still) (hf : f.still) (n o : Nat) (e : Env Γ) :
    ((Text.test x t f).run n o e).toRef = REP31.test (t.run 0 0 e).toRef (f.run 0 0 e).toRef n (e.get x).toRef := by
  show (onBit _ _ _ _ (e.get x)).toRef = _
  rw [hf n o 0 0 e, ht n o 0 0 e]
  have body : ∀ (f' t' : Own) (k : KicsLean.Bool.L → KicsLean.Bool.L), f'.toRef = k .false → t'.toRef = k .true → ∀ y : Own,
      (onBit (f.run 0 0 e) (t.run 0 0 e) f' t' y).toRef =
        REP31.test.G (t.run 0 0 e).toRef (f.run 0 0 e).toRef k y.toRef := by
    intro f' t' k h₀ h₁ y
    induction y with
    | false | true | fail | cut => rfl
    | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
    | hole i => exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun | 0 => h₀ | 1 => h₁ | _ + 2 => rfl)
    | guard g c y ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
  cases n with
  | zero => exact body _ _ _ rfl rfl _
  | succ n =>
    exact body _ _ (REP31.test _ _ n) (by rw [after, hf n o 0 0 e]; cases n <;> rfl)
      (by rw [after, ht n o 0 0 e]; cases n <;> rfl) _

/-- **The missing rule of step REP167**: a call of a definition that is one match on a parameter. -/
theorem writes_called {n : Nat} {rec : Bool} {m Δ : Nat} {c : REP157.Text.Calls m REP157.Bit} {s : Supply} {env : Fin Δ → REP157.Bit}
    {k : Nat} {Γ : List Shape} {x : Var Γ .bit} {t f : Text Γ} (ht : t.still) (hf : f.still) {e : Env Γ}
    {a t' f' : REP157.Text rec m Δ}
    {p : Own} (hp : p = (Text.test x t f).run n n e) (h : REP157.Writes n c s env a (e.get x) k)
    (h₀ : REP157.Writes n c s env f' (f.run 0 0 e) (a.next k))
    (h₁ : REP157.Writes n c s env t' (t.run 0 0 e) (f'.next (a.next k))) :
    REP157.Writes n c s env (.test a t' f') p k := by
  unfold REP157.Writes at *
  rw [hp, called_ref x ht hf, h, h₀, h₁]; rfl

/-! ## The reader -/

open Lean Meta Elab Term

/-- Why there is no text. -/
def refuse {α : Type} (what : MessageData) : MetaM α := throwError "joined%: {what}"

/-- What a name stands for: a known bit, a variable of the text (by its level), or a pair that is opened. -/
inductive Value
  | lit (b : Bool)
  | var (level : Nat)
  | both (a b : Value)

/-- **A body as it was read.** The variables have their levels. -/
inductive Reading
  | lit (b : Bool)
  | var (x : Nat)
  | test (x : Nat) (t f : Reading)
  | split (x : Nat) (q : Reading)
  | enter (q : Reading)
  | leave (q : Reading)

/-- Where an expression stands. In front of a match that joins, `fresh` has the names that a match on may join. A match that is
handed its branches has `closed`. -/
structure Place where
  fresh : List FVarId
  closed : Bool

/-- The type as a tree of pairs of bits. -/
def shapeOf : Nat → Expr → MetaM (Option Shape)
  | 0, _ => return none
  | fuel + 1, ty => do
    let ty ← whnf ty
    match ty.getAppFnArgs with
    | (``Bool, #[]) => return some .bit
    | (``Prod, #[a, b]) =>
      let some a ← shapeOf fuel a | return none
      let some b ← shapeOf fuel b | return none
      return some (.pair a b)
    | _ => return none

def outside {α : Type} (e : Expr) : MetaM α := do
  let env ← getEnv
  let why : MessageData := match e.getAppFn.constName? with
    | some c => m!"a use of `{Cleap.Meta.publicName env c}`"
    | none => "an expression without a rule"
  refuse m!"{why} is not in the fragment:{indentExpr e}"

abbrev Names := List (FVarId × Value)

/-- What an expression stands for. -/
def valueOf (σ : Names) (e : Expr) : Option Value := match e with
  | .fvar x => (σ.find? (·.1 == x)).map (·.2)
  | _ => match e.getAppFnArgs with
    | (``Bool.true, #[]) => some (.lit true)
    | (``Bool.false, #[]) => some (.lit false)
    | _ => none

/-- **Reads a body** with `d` variables. In a joined match only the match right below, on a component of the pair just opened, joins.
Anything else ends the match. -/
def read : Nat → Place → Names → Nat → Expr → MetaM Reading
  | 0, _, _, _, _ => refuse "the definition is too deep"
  | fuel + 1, pl, σ, d, e => do
    let ended (r : MetaM Reading) : MetaM Reading := do
      let r ← r
      return if pl.closed then .leave r else r
    if let .letE n ty v body _ := e then
      let some x := valueOf σ v | refuse m!"the value of `{n}` isn't a variable:{indentExpr v}"
      return ← ended <| withLocalDeclD n ty fun y => read fuel ⟨[], false⟩ ((y.fvarId!, x) :: σ) d (body.instantiate1 y)
    if let some m ← matchMatcherApp? e then
      unless m.discrs.size == 1 && m.remaining.isEmpty do refuse m!"a match on more than one expression:{indentExpr e}"
      let #[x] := m.discrs | outside e
      let .fvar y := x | refuse m!"a match on something that isn't a name:{indentExpr x}"
      let joins := pl.fresh.contains y
      let below (fresh : List FVarId) (σ : Names) (d : Nat) (e : Expr) := read fuel ⟨fresh, if joins then pl.closed else true⟩ σ d e
      let here (r : Reading) : MetaM Reading := return if joins || pl.closed then r else .enter r
      match valueOf σ x with
      | some (.var l) =>
        if m.alts.size == 1 && m.altNumParams[0]! == 2 then
          let q ← lambdaBoundedTelescope m.alts[0]! 2 fun xs body => do
            let #[u, v] := xs | refuse m!"a match whose branch isn't a function of the two components:{indentExpr e}"
            let σ := (u.fvarId!, .var (d + 1)) :: (v.fvarId!, .var d) :: (y, .both (.var (d + 1)) (.var d)) :: σ
            below [u.fvarId!, v.fvarId!] σ (d + 2) body
          here (.split l q)
        else
          let ty ← whnf (← inferType x)
          unless ty.isConstOf ``Bool && m.alts.size == 2 do refuse m!"a match on something that is neither a bit nor a pair:{indentExpr e}"
          let branch (b : Bool) : MetaM Reading := do
            let k ← Cleap.Bridge.Extract.altFor m (if b then ``Bool.true else ``Bool.false)
            let .lam _ _ body _ := m.alts[k]! | refuse m!"a branch that isn't read:{indentExpr m.alts[k]!}"
            if body.hasLooseBVars then refuse m!"a branch that isn't read:{indentExpr m.alts[k]!}"
            below [] ((y, .lit b) :: σ) d body
          here (.test l (← branch true) (← branch false))
      | _ => refuse m!"a match on `{x}`, which is known there"
    else match valueOf σ e with
      | some (.lit b) => ended (return .lit b)
      | some (.var x) => ended (return .var x)
      | _ => outside e

/-- The types of the parameters, and the reading of the `@[logic]` definition `f`. -/
def readDef (f : Name) : MetaM (List Shape × Reading) := do
  let some v := ((← getEnv).find? (`LogicSkel ++ f)).bind Cleap.Meta.valueOrProof? | refuse m!"`{f}` has no body"
  lambdaTelescope (← Cleap.Bridge.Extract.bare v) fun xs body => do
    unless (← whnf (← inferType body)).isConstOf ``Bool do refuse m!"the result of `{f}` isn't a bit"
    let mut Γ := []
    for x in xs do
      let ty ← inferType x
      let some a ← shapeOf 64 ty | refuse m!"the parameter `{x}` isn't made of bits and pairs:{indentExpr ty}"
      Γ := Γ ++ [a]
    -- The first parameter is the last variable.
    let σ := xs.toList.zipIdx.map fun (x, i) => (x.fvarId!, Value.var (xs.size - 1 - i))
    return (Γ, ← read 1000 ⟨xs.toList.map (·.fvarId!), false⟩ σ xs.size body)

def shapeTerm : Shape → TermElabM Term
  | .bit => `(Shape.bit)
  | .pair a b => do `(Shape.pair $(← shapeTerm a) $(← shapeTerm b))

def varTerm : Nat → TermElabM Term
  | 0 => `(Var.z)
  | n + 1 => do `(Var.s $(← varTerm n))

/-- The variable of a level, under `d` variables. -/
def varAt (d l : Nat) : TermElabM Term := varTerm (d - 1 - l)

/-- **The text of a reading.** -/
def text (d : Nat) : Reading → TermElabM Term
  | .lit b => `(Text.lit $(quote b))
  | .var x => do `(Text.var $(← varAt d x))
  | .test x t f => do `(Text.test $(← varAt d x) $(← text d t) $(← text d f))
  | .split x q => do `(Text.split $(← varAt d x) $(← text (d + 2) q))
  | .enter q => do `(Text.enter $(← text d q))
  | .leave q => do `(Text.leave $(← text d q))

def textOf (Γ : List Shape) (r : Reading) : TermElabM Expr := do
  let ts ← Γ.mapM shapeTerm
  let e ← withoutErrToSorry (elabTerm (← `(($(← text Γ.length r) : Text [$(ts.toArray),*]))) none)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-! ## The prover -/

/-- The parts `F`, `q` and the program under two fuel names of a goal `Agrees F q e`. -/
def withProgram {α : Type} (g : MVarId) (k : Expr → Expr → Expr → TermElabM α) : TermElabM α := g.withContext do
  let args := (← instantiateMVars (← g.getType)).getAppArgs
  let F := args[1]!
  withLocalDeclD `n (Lean.mkConst ``Nat) fun n => withLocalDeclD `o (Lean.mkConst ``Nat) fun o => k n o (F.beta #[n, o]).headBeta

/-- The arguments of a goal `Agrees F q e`. -/
def envOf (g : MVarId) : TermElabM Term := g.withContext do
  let e := (← instantiateMVars (← g.getType)).appArg!
  exprToSyntax e

def differ {α : Type} (what : MessageData) (g : MVarId) : TermElabM α := withProgram g fun _ _ p => do
  throwError "joined_agreement%: the text has {what} here, and the generated program has{indentExpr p}"

/-- One rule for a goal, with the number of its premises. -/
def rule (what : MessageData) (g : MVarId) (r : Term) (count : Nat) : TermElabM (List MVarId) := g.withContext do
  let gs ← try
      withoutErrToSorry (Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic (← `(tactic| refine $r)))))
    catch _ => differ what g
  unless gs.length == count do differ what g
  return gs

/-- **What a program is once its joined match is decided**, by the generator's equations at a successor `n + 1`. -/
def decided : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    let e := e.headBeta
    let some (.str _ "G") := e.getAppFn.constName? | return e
    let some i := Structural.eqnInfoExt.find? (← getEnv) e.getAppFn.constName! | return e
    match ← reduceMatcher? (i.value.beta e.getAppArgs) with
    | .reduced e => decided fuel e
    | _ => return e

/-- The lets of a program are opened. -/
def opened : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e => match e.headBeta with
    | .letE _ _ v b _ => opened fuel (b.instantiate1 v)
    | e => e

/-- One step of the program `p` with the fuel `n`, up to where its joined match ends, or `none` if a variable stops it. -/
def stepped (n p : Expr) : MetaM (Option Expr) := do
  let some c := p.getAppFn.constName? | return none
  let args := p.getAppArgs
  unless args[0]? == some n do return none
  let some i := Structural.eqnInfoExt.find? (← getEnv) c | return (← delta? p).map (opened 100)
  let next := mkApp (Lean.mkConst ``Nat.succ) n
  let .reduced e ← reduceMatcher? (i.value.beta (args.set! 0 next)) | return none
  let e ← decided 100 e
  if let some (.str _ "G") := e.getAppFn.constName? then return none
  return some (opened 100 (e.replace fun t => if t == next || t == mkNatAdd n (mkNatLit 1) then some n else none))

/-- Goes on with the program `F'`, which is the same at fuel 0 and at each successor. -/
def toward (what : MessageData) (g : MVarId) (F : Expr) : TermElabM MVarId := g.withContext do
  let [g] ← rule what g (← `(Agrees.step (F' := $(← exprToSyntax F)) (fun | 0, _ => rfl | _ + 1, _ => rfl) ?_)) 1 | differ what g
  return g

/-- Goes to the end of the joined match, or of several if one stands in a branch of the other. -/
def settle : Nat → MVarId → TermElabM MVarId
  | 0, g => return g
  | fuel + 1, g => do
    let F ← withProgram g fun n o p => do
      let some e ← stepped n p | return none
      return some (← mkLambdaFVars #[n, o] e)
    let some F := F | return g
    settle fuel (← toward "the end of a joined match" g F)

/-- **Proves `Agrees F q e` for the text of a reading.** `names` are the arguments, by level. `top` says that the program is still in
front of its joined match. -/
def prove : Reading → List FVarId → Bool → MVarId → TermElabM Unit
  | .lit b, _, top, g => do
    let g ← if top then settle 100 g else pure g
    discard <| rule m!"the bit `{b}`" g (← `(Agrees.lit $(quote b))) 0
  | .var x, names, top, g => do
    let g ← if top then settle 100 g else pure g
    discard <| rule "a variable" g (← `(Agrees.var (e := $(← envOf g)) $(← varAt names.length x))) 0
  | .test x t f, names, _, g => do
    let what : MessageData := "a joined match on a bit"
    let some y := names[x]? | differ what g
    let G ← withProgram g fun n o p => do
      mkLambdaFVars #[n, o] (← mkLambdaFVars #[.fvar y] p)
    let [g₁, g₂] ← rule what g (← `(Agrees.test (e := $(← envOf g)) (g := $(← g.withContext (exprToSyntax G)))
      ⟨fun | 0, _, _, _, _ => rfl | _ + 1, _, _, _, _ => rfl, fun | 0, _ => rfl | _ + 1, _ => rfl,
        fun | 0, _, _, _, _ => rfl | _ + 1, _, _, _, _ => rfl, fun | 0, _ => rfl | _ + 1, _ => rfl,
        fun
        | 0, _, i => congrArg (_root_.Bool.L.choice i [0, 0]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
        | 1, _, i => congrArg (_root_.Bool.L.choice i [0, 0]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
        | _ + 2, _, i => congrArg (_root_.Bool.L.choice i [0, 0]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)⟩
      $(← varAt names.length x) ?_ ?_)) 2 | differ what g
    prove t names true g₁; prove f names true g₂
  | .split x q, names, _, g => do
    let what : MessageData := "a joined match on a pair"
    let some y := names[x]? | differ what g
    let G ← withProgram g fun n o p => do
      mkLambdaFVars #[n, o] (← mkLambdaFVars #[.fvar y] p)
    let [g] ← rule what g (← `(Agrees.split (e := $(← envOf g)) (g := $(← g.withContext (exprToSyntax G)))
      ⟨fun | 0, _, _, _, _ => rfl | _ + 1, _, _, _, _ => rfl, fun | 0, _ => rfl | _ + 1, _ => rfl,
        fun | 0, _, _, _, _ => rfl | _ + 1, _, _, _, _ => rfl, fun | 0, _ => rfl | _ + 1, _ => rfl,
        fun
        | 0, _, i => congrArg (_root_.Bool.L.choice i [2]) (funext fun | 0 => rfl | _ + 1 => rfl)
        | 1, _, i => congrArg (_root_.Bool.L.choice i [2]) (funext fun | 0 => rfl | _ + 1 => rfl)
        | _ + 2, _, i => congrArg (_root_.Bool.L.choice i [2]) (funext fun | 0 => rfl | _ + 1 => rfl)⟩
      $(← varAt names.length x) ?_)) 1 | differ what g
    let (xs, g) ← g.introN 2 [`u, `v]
    let #[u, v] := xs | differ what g
    prove q (names ++ [v, u]) true g
  | .enter q, names, top, g => do
    let what : MessageData := "a match of its own"
    let g ← if top then settle 100 g else pure g
    let F ← withProgram g fun n o p => do
      let args := p.getAppArgs
      unless args[0]? == some n do differ what g
      let rest := (args.extract 1 args.size).map (·.replaceFVar n o)
      mkLambdaFVars #[n, o] (mkAppN p.getAppFn (#[n] ++ rest))
    let [g] ← rule what g (← `(Agrees.enter (F := $(← g.withContext (exprToSyntax F))) ?_)) 1 | differ what g
    prove q names true g
  | .leave q, names, top, g => do
    let what : MessageData := "the end of a match"
    let g ← if top then settle 100 g else pure g
    let F ← withProgram g fun n o p => do
      if p.containsFVar n.fvarId! then differ what g
      mkLambdaFVars #[o] p
    let [g] ← rule what g (← `(Agrees.leave (F := $(← g.withContext (exprToSyntax F))) ?_)) 1 | differ what g
    prove q names false g

/-- **The proof that the program of `f` is the text of `h`.** -/
def agreement (f h : Name) : TermElabM Expr := do
  let (Γ, _) ← readDef f
  let (Γ', r) ← readDef h
  unless Γ == Γ' do throwError "joined_agreement%: `{f}` and `{h}` have different parameters"
  let q ← exprToSyntax (← textOf Γ r)
  let xs : List Term := (List.range Γ.length).map fun i => mkIdent (.mkSimple s!"p{i}")
  let env ← xs.foldrM (fun x e => `(Env.cons $x $e)) (← `(Env.nil))
  let ts ← Γ.mapM fun a => do `(Shape.Val $(← shapeTerm a))
  let mut goal ← `(($(mkIdent (f ++ `L)) n $(xs.toArray)* : Own) = Text.run $q n n $env)
  for (i, t) in (List.range Γ.length).zip ts |>.reverse do goal ← `(∀ $(mkIdent (.mkSimple s!"p{i}")) : $t, $goal)
  let ty ← elabTermEnsuringType (← `(∀ n : Nat, $goal)) (some (.sort .zero))
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let main ← mkFreshExprSyntheticOpaqueMVar ty
  let (n, g) ← main.mvarId!.intro `n
  let (ys, g) ← g.introN xs.length ((List.range Γ.length).map fun i => .mkSimple s!"p{i}")
  let args ← g.withContext (ys.mapM fun y => exprToSyntax (.fvar y))
  let env ← args.toList.foldrM (fun x e => `(Env.cons $x $e)) (← `(Env.nil))
  let [g] ← g.withContext do
      Tactic.run g (Tactic.evalTactic (← `(tactic|
        refine (?_ : Agrees (fun n _ => $(mkIdent (f ++ `L)) n $args*) $q $env) $(← exprToSyntax (.fvar n)) _)))
    | throwError "joined_agreement%: `{f}` has no program"
  -- The levels are counted from the last parameter.
  prove r ys.toList.reverse true g
  mkExpectedTypeHint (← instantiateMVars main) ty

def defOf (id : Ident) : TermElabM Name := do
  let n ← try realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L)) catch _ =>
    throwErrorAt id "joined%: `{id.getId}` is not a `@[logic]` definition"
  return n.getPrefix

/-- **`joined% f`**: the text of `f`, read from its definition. -/
elab "joined% " id:ident : term => do
  let (Γ, r) ← readDef (← defOf id)
  textOf Γ r

/-- **`joined_agreement% f`**: `∀ n p…, f.L n p… = (joined% f).run n n (p…)`. -/
elab "joined_agreement% " id:ident : term => do
  let f ← defOf id
  agreement f f

/-- `joined_agreement% f for g`: the program of `f` is the text of `g`, if it is. -/
elab "joined_agreement% " id:ident " for " other:ident : term => do agreement (← defOf id) (← defOf other)

end Cleap.REP178
