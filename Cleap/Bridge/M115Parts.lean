import Cleap.Bridge.NegShow

/-!
# Cleap.Bridge.M115Parts: a proof for the inputs that are written as numbers, a test for the rest (step M115, a study)

doc/TASK-LEAN-AFTER-928.md, M115; doc/reports/REPORT-M115.md; doc/trace/M115.md. Step M103's proof takes the place of a reply's test for total inputs only where **every** input is written as a number. Here the two are
mixed, input by input. **`#logic_neg_find` uses it** (`NegFind`, step LU4), no table and no other command does.

* `Part v`, `Parts ρ`: how each part of a value or an environment is dealt with: proved, because it is written as a number, or tested. The type names the value, so no part can be left out unnoticed.
* `Parts.test`: the test of the parts that aren't proved. `Parts.test_iff`: it holds exactly if every input is total.
* `mixed`: the reply with that test. `mixed_eq`: it is the same reply, also where an input isn't total.
* `parts`: finds the parts from how an input is written. `mix?`: the answer with the smaller test, with the proof that it is the same answer, in the form in which `NegShow.Asked.text` takes it.
-/

namespace Cleap.Bridge.M115Parts

open Cleap.Source (Ctx Ty Val Env Total)
open Cleap.Bridge.NegTable
open KicsLean (Valuation Program)

/-! ## The parts -/

/-- How a value is dealt with. -/
inductive Part : {a : Ty} → Val a → Type
  /-- Written as a number: total, whatever the number is. -/
  | number (n : Nat) : Part (.ofNat n)
  | succ {v : Val .nat} : Part v → Part (.succ v)
  | pair {a b : Ty} {v : Val a} {w : Val b} : Part v → Part w → Part (.pair v w)
  /-- Anything else is tested. -/
  | tested {a : Ty} (v : Val a) : Part v

/-- How each input is dealt with. -/
inductive Parts : {Γ : Ctx} → Env Γ → Type
  | nil : Parts .nil
  | cons {Γ : Ctx} {a : Ty} {v : Val a} {ρ : Env Γ} : Part v → Parts ρ → Parts (.cons v ρ)
  /-- Inputs that can't be told apart are tested together. -/
  | tested {Γ : Ctx} (ρ : Env Γ) : Parts ρ

/-- The test of what isn't proved. -/
def Part.test : {a : Ty} → {v : Val a} → Part v → Bool
  | _, _, .number _ => true
  | _, _, .succ p => p.test
  | _, _, .pair p q => p.test && q.test
  | _, _, .tested v => isTotal v

def Parts.test : {Γ : Ctx} → {ρ : Env Γ} → Parts ρ → Bool
  | _, _, .nil => true
  | _, _, .cons p ps => p.test && ps.test
  | _, _, .tested ρ => envIsTotal ρ

theorem Part.test_iff {a : Ty} {v : Val a} (p : Part v) : p.test = true ↔ Total v := by
  induction p with
  | number n => exact ⟨fun _ => Total.ofNat n, fun _ => rfl⟩
  | succ _ ih => exact ih.trans ⟨.succ, fun h => by cases h with | succ h => exact h⟩
  | pair _ _ ih jh =>
    refine (Bool.and_eq_true_iff.trans (and_congr ih jh)).trans ⟨fun h => .pair h.1 h.2, fun h => ?_⟩
    cases h with | pair h g => exact ⟨h, g⟩
  | tested v => exact isTotal_iff v

/-- **The smaller test decides the same.** -/
theorem Parts.test_iff {Γ : Ctx} {ρ : Env Γ} (ps : Parts ρ) : ps.test = true ↔ EnvTotal ρ := by
  induction ps with
  | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | cons p _ ih => exact Bool.and_eq_true_iff.trans (and_congr p.test_iff ih)
  | tested ρ => exact envIsTotal_iff ρ

theorem Parts.total {Γ : Ctx} {input : Inp Γ} (ps : Parts (Inp.env input)) : ps.test = true ↔ Inp.Total input :=
  ps.test_iff.trans (Inp.total_iff input).symm

/-! ## The reply -/

variable {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {input : Inp Γ} {E : Valuation → Type} {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- The reply with the smaller test. -/
def mixed (ps : Parts (Inp.env input)) (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ) (rep : RunReport q.S P) : AnswerG q input E β rep where
  cuts := rep.cuts β
  cuts_eq := rfl
  outcome :=
    if h : ps.test = true then .at (q.canon input) (q.canon_dom input) (q.canon_env (ps.total.mp h)) (f _ (q.canon_env (ps.total.mp h)))
    else .unattainable (fun hu => h (ps.total.mpr hu)) (q.exhaustive.map fun ex => ⟨q.noVal ex.down fun hu => h (ps.total.mpr hu)⟩)

/-- **It is the reply.** -/
theorem mixed_eq (ps : Parts (Inp.env input)) (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ) (rep : RunReport q.S P) :
    replyG (β := β) q input E f rep = mixed ps f rep := by
  unfold replyG mixed
  by_cases h : ps.test = true
  · rw [dite_eq_left h, dite_eq_left (ps.total.mp h)]
  · rw [dite_eq_right h, dite_eq_right fun hu => h (ps.total.mpr hu)]

/-- Where everything is written as a number, it is step M103's. -/
theorem mixed_settled (ps : Parts (Inp.env input)) (h : ps.test = true) (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ) (rep : RunReport q.S P) :
    mixed (β := β) ps f rep = NegSettled.settled (ps.total.mp h) f rep :=
  (mixed_eq ps f rep).symm.trans (NegSettled.settled_eq _ f rep)

/-! ## Finding the parts -/

open Lean Meta

/-- Unfold definitions until the head is one of these. No number is counted. -/
def upTo (heads : List Name) (e : Expr) : MetaM Expr :=
  whnfHeadPred e fun e => return !heads.any e.isAppOf

/-- What was found: the parts, and whether anything is proved. -/
structure Found where
  parts : Expr
  proved : Bool

/-- How many successors and pairs are looked through for a number. Beyond them, a search for one would be a count. -/
def levels : Nat := 20

/-- **How a value is written.** Up to `fuel` levels are looked at; what lies deeper, or isn't recognised, is tested. -/
def part : Nat → Expr → MetaM Found
  | 0, v => return ⟨← mkAppM ``Part.tested #[v], false⟩
  | fuel + 1, v => do
    let w ← upTo [``Val.ofNat, ``Val.succ, ``Val.pair, ``Val.bot, ``Val.nzero, ``Val.zero, ``Val.one] v
    if w.isAppOfArity ``Val.ofNat 1 then return ⟨← mkAppM ``Part.number #[w.appArg!], true⟩
    if w.isAppOfArity ``Val.succ 1 then
      let p ← part fuel w.appArg!
      if p.proved then return ⟨← mkAppM ``Part.succ #[p.parts], true⟩
    if w.isAppOfArity ``Val.pair 4 then
      let (p, q) := (← part fuel w.appFn!.appArg!, ← part fuel w.appArg!)
      if p.proved || q.proved then return ⟨← mkAppM ``Part.pair #[p.parts, q.parts], true⟩
    return ⟨← mkAppM ``Part.tested #[v], false⟩

/-- **How each input is written.** -/
def parts : Nat → Expr → MetaM Found
  | 0, ρ => return ⟨← mkAppM ``Parts.tested #[ρ], false⟩
  | fuel + 1, ρ => do
    let w ← upTo [``Env.cons, ``Env.nil] ρ
    if w.isAppOfArity ``Env.nil 0 then return ⟨mkConst ``Parts.nil, false⟩
    unless w.isAppOfArity ``Env.cons 4 do return ⟨← mkAppM ``Parts.tested #[ρ], false⟩
    let (p, ps) := (← part levels w.appFn!.appArg!, ← parts fuel w.appArg!)
    return ⟨← mkAppM ``Parts.cons #[p.parts, ps.parts], p.proved || ps.proved⟩

/-- **The answer with the smaller test**, and the proof that it is the same answer. `none` where nothing is proved: then the reply's own test stays. -/
def mix? (a : NegShow.Asked) : MetaM (Option (Expr × Expr)) := do
  let found ← parts NegTableGen.readDepth (← a.env)
  unless found.proved do return none
  let some reply ← whnfUntil a.answer ``replyG | return none
  let (vars, _, concl) ← forallMetaTelescopeReducing (← inferType (mkConst ``mixed_eq))
  let some (_, lhs, rhs) := concl.eq? | return none
  unless ← isDefEq lhs reply do return none
  vars[vars.size - 3]!.mvarId!.assign found.parts
  return some (← instantiateMVars rhs, ← instantiateMVars (mkAppN (mkConst ``mixed_eq) vars))

/-- What the command would show. An answer without such parts, for whatever reason, is read with its test. -/
def answerText (e : Lean.Term) : Elab.TermElabM String := do
  let asked ← NegShow.ask e
  asked.text (← tryCatchRuntimeEx (mix? asked) fun _ => return none)

end Cleap.Bridge.M115Parts
