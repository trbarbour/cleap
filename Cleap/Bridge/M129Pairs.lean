import Cleap.Bridge.NegShow
import Std.Data.HashMap

/-!
# Cleap.Bridge.M129Pairs: a proof for inputs that are pairs of written numbers (step M129, a study)

doc/TASK-LEAN-AFTER-1017.md, M129; doc/reports/REPORT-M129.md; doc/trace/M129.md. Step M103's proof takes the place of a reply's test for total inputs where every input is written as a number. Here an input may also be a
tree of pairs whose leaves are all written as numbers. Everything else keeps the whole test: one unknown, one leaf of another form or one part that isn't known yet is enough. **No table and no command uses this module.**

* Two forms of the proof, for the same statement: `steps`, one lemma for each pair, which names both parts; and `tree`, where a tree of numbers says what the input is, and one theorem (`Trees.total`) says that such inputs are total.
* `written?`: finds the proof from how the inputs are written. No number is counted, and a part that occurs again is looked at once.
* `settle?`: the answer without the test, with the proof that it is the same answer. That is step M103's equation (`NegSettled.settled_eq`), which asks only for a proof that the input is total.
-/

namespace Cleap.Bridge.M129Pairs

open Cleap.Source (Ctx Ty Val Env Total)
open Cleap.Bridge.NegTable

/-! ## One lemma for each step -/

theorem total_cons {Γ : Ctx} {a : Ty} {v : Val a} {ρ : Env Γ} (h : Total v) (hs : EnvTotal ρ) : EnvTotal (.cons v ρ) := ⟨h, hs⟩

/-! ## One theorem for all trees -/

/-- A pair of pairs … of numbers. There is no constructor for anything else. -/
inductive Tree : Ty → Type
  | number (n : Nat) : Tree .nat
  | pair {a b : Ty} (l : Tree a) (r : Tree b) : Tree (.pair a b)

def Tree.val : {a : Ty} → Tree a → Val a
  | _, .number n => .ofNat n
  | _, .pair l r => .pair l.val r.val

theorem Tree.total : {a : Ty} → (t : Tree a) → Total t.val
  | _, .number n => Total.ofNat n
  | _, .pair l r => .pair l.total r.total

/-- A tree for each input. -/
inductive Trees : Ctx → Type
  | nil : Trees []
  | cons {Γ : Ctx} {a : Ty} (t : Tree a) (ts : Trees Γ) : Trees (a :: Γ)

def Trees.env : {Γ : Ctx} → Trees Γ → Env Γ
  | _, .nil => .nil
  | _, .cons t ts => .cons t.val ts.env

/-- **Inputs that are trees of numbers are total**, whatever the numbers are. -/
theorem Trees.total : {Γ : Ctx} → (ts : Trees Γ) → EnvTotal ts.env
  | _, .nil => trivial
  | _, .cons t ts => ⟨t.total, ts.total⟩

/-- An environment with an unknown is no tree of numbers. -/
theorem Trees.no_unknown {Γ : Ctx} {a : Ty} {ρ : Env Γ} (ts : Trees (a :: Γ)) : ts.env ≠ .cons .bot ρ := fun h => by
  have := ts.total
  rw [h] at this
  exact nomatch this.1

/-! ## Finding the proof -/

open Lean Meta

inductive Form where
  | steps | tree
  deriving DecidableEq, Repr

/-- What was found for the parts looked at so far. -/
abbrev Seen : Type := Std.HashMap Expr (Option Expr)

/-- Unfold definitions until the head is one of these. -/
def upTo (heads : List Name) (e : Expr) : MetaM Expr := whnfHeadPred e fun e => return !heads.any e.isAppOf

/-- A value's proof, or its tree. `none` at the first leaf that isn't written as a number. -/
def leafs? (form : Form) : Nat → Expr → StateT Seen MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, v => do
    if let some r := (← get)[v]? then return r
    let w ← upTo [``Val.ofNat, ``Val.pair, ``Val.succ, ``Val.bot, ``Val.nzero, ``Val.zero, ``Val.one] v
    let made ← if w.isAppOfArity ``Val.ofNat 1 then
        some <$> mkAppM (match form with | .steps => ``Total.ofNat | .tree => ``Tree.number) #[w.appArg!]
      else if w.isAppOfArity ``Val.pair 4 then do
        let some l ← leafs? form fuel w.appFn!.appArg! | pure none
        let some r ← leafs? form fuel w.appArg! | pure none
        some <$> mkAppM (match form with | .steps => ``Total.pair | .tree => ``Tree.pair) #[l, r]
      else pure none
    modify (·.insert v made)
    return made

def inputs? (form : Form) : Nat → Expr → StateT Seen MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, ρ => do
    let w ← upTo [``Env.cons, ``Env.nil] ρ
    if w.isAppOfArity ``Env.nil 0 then return some (mkConst (match form with | .steps => ``NegSettled.written_nil | .tree => ``Trees.nil))
    unless w.isAppOfArity ``Env.cons 4 do return none
    let some p ← leafs? form fuel w.appFn!.appArg! | return none
    let some ps ← inputs? form fuel w.appArg! | return none
    some <$> mkAppM (match form with | .steps => ``total_cons | .tree => ``Trees.cons) #[p, ps]

/-- **The proof that an environment is total**, if all its leaves are written as numbers. Nothing is proved about a term with parts that aren't known yet. -/
def written? (form : Form) (ρ : Expr) : MetaM (Option Expr) := do
  let ρ ← instantiateMVars ρ
  if ρ.hasMVar then return none
  let some p ← (inputs? form NegTableGen.readDepth ρ).run' {} | return none
  match form with
  | .steps => return some p
  | .tree => some <$> mkAppM ``Trees.total #[p]

/-- **The answer without its test**, and the proof that it is the same answer (`NegShow.Asked.settle?` with this module's proof). `none`: the test stays. -/
def settle? (form : Form) (a : NegShow.Asked) : MetaM (Option (Expr × Expr)) := do
  let some total ← written? form (← a.env) | return none
  let some reply ← whnfUntil a.answer ``replyG | return none
  let (vars, _, concl) ← forallMetaTelescopeReducing (← inferType (mkConst ``NegSettled.settled_eq))
  let some (_, lhs, rhs) := concl.eq? | return none
  unless ← isDefEq lhs reply do return none
  vars[vars.size - 3]!.mvarId!.assign (← mkAppOptM ``Iff.mpr #[none, none, ← mkAppOptM ``Inp.total_iff #[none, reply.getArg! 3], total])
  return some (← instantiateMVars rhs, ← instantiateMVars (mkAppN (mkConst ``NegSettled.settled_eq) vars))

/-- What the command would show. -/
def answerText (form : Form) (e : Lean.Term) : Elab.TermElabM String := do
  let asked ← NegShow.ask e
  asked.text (← tryCatchRuntimeEx (settle? form asked) fun _ => return none)

end Cleap.Bridge.M129Pairs
