import Cleap.Bridge.V23Fixtures
import Cleap.Bridge.V21Twin
import Cleap.Bridge.V20G3Class

/-!
# Cleap.Bridge.V23Tests: the tests of step V23 (T1 to T5)

doc/TASK-V23.md. The terms of T1 and the mutations of T2 are over `List.filter`'s frame and matcher.
-/

namespace Cleap.Bridge.V23Tests

open Lean Meta
open Lean.Elab.Term (TermElabM)
open Cleap.Bridge.V23Term Cleap.Bridge.V23Arm Cleap.Bridge.V24Decide Cleap.Bridge.V23Class
open KicsLean (ID Supply NonDet)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.V23Term.once_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V23Term.once_sound

/-- info: 'Cleap.Bridge.V23Term.den_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V23Term.den_congr

/-- info: 'Cleap.Bridge.V23Rec.Made.disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V23Rec.Made.disjoint

/-- info: 'Cleap.Bridge.V23Rec.covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V23Rec.covers

/-- info: 'Cleap.Bridge.V23Rec.obl_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V23Rec.obl_of

/-- info: 'Cleap.Bridge.V23Rec.filterTerm_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V23Rec.filterTerm_inv

/-! ## T1: runs -/

/-- The recursion bound once, read in each arm. -/
def filt : Tm [] [] .list := .bind (.call 1) (.select (.ask 0) (.read .here) (.op1 0 (.read .here)))
/-- The recursion and the predicate given one supply. -/
def clash : Tm [] [] .list := .bind (.call 0) (.select (.ask 0) (.read .here) (.op1 0 (.read .here)))
/-- The recursion delayed: one run in each arm, never two together. -/
def filtD : Tm [] [] .list := .delay (.call 1) (.select (.ask 0) (.run .here) (.op1 0 (.run .here)))
/-- A delayed call inside a second delayed computation, which is run twice. -/
def nest : Tm [] [] .list :=
  .delay (.call 1) (.delay (.op1 0 (.run .here)) (.op2 0 (.run .here) (.run .here)))
/-- One result read twice. -/
def twice : Tm [] [] .list := .bind (.call 1) (.op2 0 (.read .here) (.read .here))
/-- Bound and unused: one run. Delayed and unused: none. -/
def unusedB : Tm [] [] .list := .bind (.call 1) (.op0 0)
def unusedD : Tm [] [] .list := .delay (.call 1) (.op0 0)

#guard [filt, clash, filtD, nest, twice, unusedB, unusedD].map (fun e => (e.runs.length, e.once))
  = [(2, true), (2, false), (3, true), (2, false), (1, true), (1, true), (0, true)]

/-- A selection inside a delayed computation, run once: its two calls may have one site. -/
def inner : Tm [] [] .list :=
  .delay (.select (.ask 0) (.call 1) (.op1 0 (.call 1))) (.op1 1 (.run .here))
/-- Run twice: the predicate is asked twice at one site, and each call may be made twice. The two
selections are two, though one was written: their arms don't exclude each other. -/
def innerTwice : Tm [] [] .list :=
  .delay (.select (.ask 0) (.call 1) (.op1 0 (.call 1))) (.op2 0 (.run .here) (.run .here))

#guard [inner, innerTwice].map (fun e => (e.runs.length, e.once)) = [(3, true), (6, false)]

-- the address of a run goes through the run of the delayed computation it is inside
#guard innerTwice.runs.map (·.addr) =
  [[0, 0], [0, 1], [0, 2, 0], [1, 0], [1, 1], [1, 2, 0]]

/-! ## T2: S5, and mutations of the arm -/

/-- How many operations of `k` results a term has. -/
def opCount (k : Nat) : {Γ Δ : Cx} → {a : Ty} → Tm Γ Δ a → Nat
  | _, _, _, .call _ | _, _, _, .ask _ | _, _, _, .read _ | _, _, _, .run _ => 0
  | _, _, _, .bind c e | _, _, _, .delay c e => opCount k c + opCount k e
  | _, _, _, .select c e₁ e₂ => opCount k c + opCount k e₁ + opCount k e₂
  | _, _, _, .op0 _ => if k = 0 then 1 else 0
  | _, _, _, .op1 _ x => (if k = 1 then 1 else 0) + opCount k x
  | _, _, _, .op2 _ x y => (if k = 2 then 1 else 0) + opCount k x + opCount k y

/-- The tests' operations, one for each place of a term: `[]`, the head's `cons`, the twins' `glue`. -/
def tab (F : Frame) (e : Tm [] [] .list) : OpTab :=
  let β := F.ty .list
  let lam (b : Expr) : Expr := .lam `r β b .default
  { ops0 := .replicate (opCount 0 e) (.app (.const ``_root_.List.L.nil []) F.α)
    ops1 := .replicate (opCount 1 e) (lam (mkApp3 (.const ``_root_.List.L.cons []) F.α F.h (.bvar 0)))
    ops2 := .replicate (opCount 2 e) (lam (lam (mkApp3 (.const ``V21Twin.glue []) F.α (.bvar 1) (.bvar 0)))) }

/-- What S4 and S5 say of an arm, for a term. -/
def judge (F : Frame) (arm : Expr) (e : Tm [] [] .list) : MetaM String := do
  let s5 := match ← readBack F arm e (tab F e) with
    | none => "same"
    | some w => w.kind
  return s!"S4 {← F.s4 (tab F e) e arm}, S5 {s5}"

/-- At `List.filter`'s frame. -/
def atFilter {β : Type} (k : Frame → MetaM β) : MetaM β := do
  let some u ← subject? ``List.filter | throwError "not lifted"
  withArm u fun F _ => k F

-- every form is written and read back
/--
info: ["S4 true, S5 same", "S4 true, S5 same", "S4 true, S5 same", "S4 true, S5 same", "S4 true, S5 same", "S4 true, S5 same",
  "S4 true, S5 same", "S4 true, S5 same", "S4 true, S5 same"]
-/
#guard_msgs in
#eval atFilter fun F => [filt, clash, filtD, nest, twice, unusedB, unusedD, inner, innerTwice].mapM
  fun e => do judge F (← ofExcept (F.emit (tab F e) e)) e

/-- Drops an outer binding that isn't used. -/
def dropLet : Expr → Expr
  | .letE _ _ _ b _ => b.lowerLooseBVars 1 1
  | e => e

/-- Delays an outer bound result: each read becomes a run. -/
def delayLet : Expr → Expr
  | .letE n t v b _ =>
    let unit := mkConst ``Unit
    .letE n (.forallE `u unit t .default) (.lam `u unit (v.liftLooseBVars 0 1) .default)
      ((b.liftLooseBVars 1 1).instantiate1 (.app (.bvar 0) (mkConst ``Unit.unit))) false
  | e => e

/-- Computes an outer delayed computation at once: each run becomes a read. -/
def bindDelay : Expr → Expr
  | .letE n (.forallE _ _ t _) (.lam _ _ v _) b _ =>
    .letE n t (v.lowerLooseBVars 1 1)
      ((b.liftLooseBVars 1 1).instantiate1 (.lam `u (mkConst ``Unit) (.bvar 1) .default)) false
  | e => e

/-- Exchanges the two arms of the matcher, under outer bindings. -/
def swapArms : Expr → Expr
  | .letE n t v b nd => .letE n t v (swapArms b) nd
  | .app (.app (.app f c₁) c₂) d => .app (.app (.app f c₂) c₁) d
  | e => e

/-- Writes an outer binding as a redex. -/
def asRedex : Expr → Expr
  | .letE n t v b _ => .app (.lam n t b .default) v
  | e => e

/-- Metadata on every application. -/
def annotate (e : Expr) : Expr := .mdata {} (e.replace fun
  | .letE n t v b nd => some (.letE n t (.mdata {} v) (.mdata {} b) nd)
  | _ => none)

/-- A mutation of the arm written from a term, judged for that term. -/
def mutated (e : Tm [] [] .list) (m : Frame → Expr → Expr) : MetaM String := atFilter fun F => do
  let arm ← ofExcept (F.emit (tab F e) e)
  let arm' := m F arm
  if arm' == arm then throwError "the mutation changes nothing"
  check arm'
  judge F arm' e

-- One mutation for each form. The values agree wherever only the runs differ, so S4 is blind to
-- them; S5 finds each.
/--
info: [("a discarded binding dropped", "S4 true, S5 another term"), ("a delayed one dropped", "S4 true, S5 another term"),
  ("a binding delayed", "S4 true, S5 another term"), ("a delayed one bound", "S4 true, S5 unreadable"),
  ("two calls for two reads", "S4 true, S5 another term"), ("the arms exchanged", "S4 false, S5 another term"),
  ("a binding written as a redex", "S4 true, S5 unreadable"),
  ("another site for the call", "S4 false, S5 another term"), ("another operation", "S4 false, S5 other operations")]
-/
#guard_msgs in
#eval show MetaM _ from do return [
  ("a discarded binding dropped", ← mutated unusedB fun _ => dropLet),
  ("a delayed one dropped", ← mutated unusedD fun _ => dropLet),
  ("a binding delayed", ← mutated twice fun _ => delayLet),
  ("a delayed one bound", ← mutated filtD fun _ => bindDelay),
  ("two calls for two reads", ← mutated twice fun F _ =>
    mkApp3 (mkConst ``V21Twin.glue) F.α (F.call 1) (F.call 1)),
  ("the arms exchanged", ← mutated filt fun _ => swapArms),
  ("a binding written as a redex", ← mutated twice fun _ => asRedex),
  ("another site for the call", ← mutated twice fun F _ => .letE `r (F.ty .list) (F.call 2)
    (mkApp3 (mkConst ``V21Twin.glue) F.α (.bvar 0) (.bvar 0)) false),
  ("another operation", ← mutated unusedB fun F _ => .letE `r (F.ty .list) (F.call 1)
    (.app (mkConst ``_root_.List.L.fail) F.α) false)]

-- what S5 ignores: metadata
/-- info: "S4 true, S5 same" -/
#guard_msgs in
#eval atFilter fun F => do judge F (annotate (← ofExcept (F.emit (tab F filt) filt))) filt

-- S1 is a check of its own: `clash` is written and read as it is, and the exception is withheld.
/-- info: some "shared on a path" -/
#guard_msgs in
#eval atFilter fun F => do
  let arm ← ofExcept (F.emit (tab F clash) clash)
  return (← decideArm F arm clash (tab F clash)).map Withheld.kind

/-! ## T3: the refusals of steps V20 and V21 -/

/-- What the decision says of a hand-written level as `List.filter`'s lift, and what its own arm is
read as. -/
def twin (t : Name) (matcher : Name := ``List.filter.M1.L) : MetaM String := do
  let u : Subject := ⟨t, ``List.filter, matcher⟩
  let own ← withArm u fun F arm => do
    match F.read arm with
    | .error why => do return s!"refused: {← (← addMessageContextFull why).toString}"
    | .ok (e, _) => return s!"{text e}, one run for a site on a path: {e.once}"
  let d ← match ← decideUnit u with
    | .ok _ => pure "the exception holds"
    | .error (.notClass why) => pure s!"outside the class: {why}"
    | .error w => pure w.kind
  return s!"{t}: {d}. Read: {own}"

-- a call run twice, and shared; a delayed call run on two branches, and twice on one
/--
info: Cleap.Bridge.V21Twin.twice: another term. Read: bind (ask 0) (select (read 0) (op2 0 (call 1) (call 1)) (op1 0 (call 2))), one run for a site on a path: false
---
info: Cleap.Bridge.V21Twin.shared: another term. Read: bind (ask 0) (select (read 0) (bind (call 1) (op2 0 (read 0) (read 0))) (op1 0 (call 2))), one run for a site on a path: true
---
info: Cleap.Bridge.V21Twin.closureBranches: another term. Read: bind (ask 0) (delay (call 1) (select (read 0) (run 0) (op1 0 (run 0)))), one run for a site on a path: true
---
info: Cleap.Bridge.V21Twin.closureTwice: another term. Read: bind (ask 0) (delay (call 1) (select (read 0) (op2 0 (run 0) (run 0)) (op1 0 (run 0)))), one run for a site on a path: false
-/
#guard_msgs in
#eval show MetaM _ from [`twice, `shared, `closureBranches, `closureTwice].forM fun t => do
  logInfo (← twin (`Cleap.Bridge.V21Twin ++ t))

-- calls discarded by an operation or a redex, hidden in `()` or in a digit
/--
info: Cleap.Bridge.V21Twin.discardOne: another term. Read: bind (ask 0) (select (read 0) (bind (call 1) (op0 0)) (op1 0 (call 2))), one run for a site on a path: true
---
info: Cleap.Bridge.V21Twin.discardTwo: another term. Read: bind (ask 0) (select (read 0) (bind (call 1) (bind (call 1) (op0 0))) (op1 0 (call 2))), one run for a site on a path: false
---
info: Cleap.Bridge.V21Twin.redexDropped: unreadable. Read: refused: a function applied where it is written: `(fun x => Cleap.Bridge.V21Twin.glue #0 #0)
  (Cleap.Bridge.V21Twin.redexDropped.G k lvl (Cleap.Supply.site 1 s) p t)`
---
info: Cleap.Bridge.V21Twin.redexShared: unreadable. Read: refused: a function applied where it is written: `(fun r => Cleap.Bridge.V21Twin.glue r (Cleap.Bridge.V21Twin.glue r #0))
  (Cleap.Bridge.V21Twin.redexShared.G k lvl (Cleap.Supply.site 1 s) p t)`
---
info: Cleap.Bridge.V21Twin.unitArg: unreadable. Read: refused: a delayed computation run at something other than `()`: `@#0
  (let _r := Cleap.Bridge.V21Twin.unitArg.G k lvl (Cleap.Supply.site 1 s) p t;
  ())`
---
info: Cleap.Bridge.V21Twin.digitCall: unreadable. Read: refused: a recursive call at a supply that isn't a literal site of the step's: `Cleap.Bridge.V21Twin.digitCall.G k lvl
  (Cleap.Supply.site ((fun x => 1) (Cleap.Bridge.V21Twin.digitCall.G k lvl (Cleap.Supply.site 1 s) p t)) s) p t`
-/
#guard_msgs in
#eval show MetaM _ from [`discardOne, `discardTwo, `redexDropped, `redexShared, `unitArg,
  `digitCall].forM fun t => do logInfo (← twin (`Cleap.Bridge.V21Twin ++ t))

/-- `List.filter`'s `cons` arm, and a guard's arm that runs its call twice. -/
def besideTwice.G {α : Type} [NonDet α] (k : Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α)
    (lvl : Nat) (s : Supply) (p : V20Filter.Pred α) : _root_.List.L α → _root_.List.L α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl (fun _ => besideTwice.G k lvl (Cleap.Supply.site 1 s) p t)
      (fun _ => .cons h (besideTwice.G k lvl (Cleap.Supply.site 2 s) p t)) d
  | .choice i ars alts => NonDet.choice i ars fun m => besideTwice.G k lvl s p (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (let _r := besideTwice.G k lvl s p x; besideTwice.G k lvl s p x)
  | .cut => NonDet.cut

/-- `List.filter`'s arms, with a matcher that runs a continuation twice. -/
def matcherTwo.G {α : Type} [NonDet α] (k : Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α)
    (lvl : Nat) (s : Supply) (p : V20Filter.Pred α) : _root_.List.L α → _root_.List.L α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    V21Twin.runsTwice.L lvl (fun _ => matcherTwo.G k lvl (Cleap.Supply.site 1 s) p t)
      (fun _ => .cons h (matcherTwo.G k lvl (Cleap.Supply.site 2 s) p t)) d
  | .choice i ars alts => NonDet.choice i ars fun m => matcherTwo.G k lvl s p (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (matcherTwo.G k lvl s p x)
  | .cut => NonDet.cut

/-- `List.filter`'s arms and matcher, with a fuel level that runs the level twice. -/
def fuelTwo.G {α : Type} [NonDet α] (k : Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α)
    (lvl : Nat) (s : Supply) (p : V20Filter.Pred α) : _root_.List.L α → _root_.List.L α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl (fun _ => fuelTwo.G k lvl (Cleap.Supply.site 1 s) p t)
      (fun _ => .cons h (fuelTwo.G k lvl (Cleap.Supply.site 2 s) p t)) d
  | .choice i ars alts => NonDet.choice i ars fun m => fuelTwo.G k lvl s p (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (fuelTwo.G k lvl s p x)
  | .cut => NonDet.cut

@[inherit_doc fuelTwo.G]
def fuelTwo.L {α : Type} [NonDet α] : Nat → Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α
  | 0 => fuelTwo.G (fun _ _ _ => NonDet.cut) 0
  | n + 1 => fun s p x => let _r := fuelTwo.G (fuelTwo.L n) (n + 1) s p x; fuelTwo.G (fuelTwo.L n) (n + 1) s p x

-- the arm is `List.filter`'s in each, and reads as its term; what is beside the arm runs a call twice
/--
info: Cleap.Bridge.V23Tests.besideTwice: outside the class: the occurrences of `Cleap.Bridge.V23Tests.besideTwice.G` cannot be read: `Cleap.Bridge.V23Tests.besideTwice.G k n s p
  (List.L.guard g c x)` is `KicsLean.NonDet.guard g c
  (have _r := Cleap.Bridge.V23Tests.besideTwice.G k n s p x;
  Cleap.Bridge.V23Tests.besideTwice.G k n s p
    x)`, not `KicsLean.NonDet.guard g c (Cleap.Bridge.V23Tests.besideTwice.G k n s p x)` as written. Read: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2))), one run for a site on a path: true
---
info: Cleap.Bridge.V23Tests.matcherTwo: outside the class: the occurrences of `Cleap.Bridge.V23Tests.matcherTwo.G` cannot be read: its matcher `Cleap.Bridge.V21Twin.runsTwice.L` may run a continuation otherwise than once: `Cleap.Bridge.V21Twin.runsTwice.G
  k n c c₁ Bool.L.false` is `have _r := c ();
c ()`, not `c ()` as written. Read: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2))), one run for a site on a path: true
---
info: Cleap.Bridge.V23Tests.fuelTwo: outside the class: its fuel level may make another call than its one: `Cleap.Bridge.V23Tests.fuelTwo.L (n + 1) s p
  x` is `have _r := Cleap.Bridge.V23Tests.fuelTwo.G (Cleap.Bridge.V23Tests.fuelTwo.L n) (n + 1) s p x;
Cleap.Bridge.V23Tests.fuelTwo.G (Cleap.Bridge.V23Tests.fuelTwo.L n) (n + 1) s p
  x`, not `Cleap.Bridge.V23Tests.fuelTwo.G (fun s p t => Cleap.Bridge.V23Tests.fuelTwo.L n s p t) (n + 1) s p
  x` as written. Read: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2))), one run for a site on a path: true
-/
#guard_msgs in
#eval show MetaM _ from do
  logInfo (← twin `Cleap.Bridge.V23Tests.besideTwice)
  logInfo (← twin `Cleap.Bridge.V23Tests.matcherTwo ``V21Twin.runsTwice.L)
  logInfo (← twin `Cleap.Bridge.V23Tests.fuelTwo)

/-- Whether the exception holds for a unit, with a theorem consulted. -/
def holds (u thm : Name) : TermElabM MessageData := do
  let some s ← subject? u | throwError "not lifted"
  return (← noException? s thm).getD m!"holds"

-- the unit's own theorem; another unit's; another statement about this unit; no theorem
/--
info: holds
---
info: `Cleap.Bridge.V23Lams.redex.occObl` has another type than this unit's
---
info: `List.filter.g3Obl` has another type than this unit's
---
info: there is no `nothing`
-/
#guard_msgs in
#eval show TermElabM _ from do
  for thm in [``List.filter.occObl, ``V23Lams.redex.occObl, ``List.filter.g3Obl, `nothing] do
    logInfo (← holds ``List.filter thm)

/-- `takeOrStop`'s own term under its name, with another table: its element once, and not twice. -/
def _root_.Cleap.Bridge.V23Lams.takeOrStop.occTerm : Tm [] [] .list :=
  .bind (.ask 0) (.select (.read .here) (.op0 0) (.op1 0 (.call 1)))
def _root_.Cleap.Bridge.V23Lams.takeOrStop.occOps {α : Type} [NonDet α] (h : α) :
    V21Occ.Ops (_root_.List.L α) := .ofLists .fail [.nil] [.cons h] []

-- the same occurrences, another table: the data isn't the unit's
/-- info: `Cleap.Bridge.V23Lams.takeOrStop.occOps` is not its table of operations -/
#guard_msgs in
#eval show TermElabM _ from do
  logInfo (← holds `Cleap.Bridge.V23Lams.takeOrStop ``List.filter.occObl)

-- and the kernel doesn't take the table for the unit's: S4 fails
/-- info: (true, false) -/
#guard_msgs in
#eval show MetaM _ from do
  let some u ← subject? `Cleap.Bridge.V23Lams.takeOrStop | throwError "not lifted"
  withArm u fun F arm => do
    let (e, T) ← V23Source.sourceTerm u.source F.α F.h
    return (← F.s4 T e arm, ← F.s4 { T with ops1 := (tab F e).ops1 } e arm)

/-! ## T4: the term from the source, and the arm production has -/

/-- Step V21's data for a term, where it has one: no Boolean but the matcher's scrutinee, asked where
the matcher is, and the matcher in tail position. `ρ` and `δ` give the place of each list. -/
def toCtx : {Γ Δ : Cx} → {a : Ty} → Nat → Env (fun _ => Option Nat) Γ → Env (fun _ => Nat) Δ →
    Tm Γ Δ a → Option V21Occ.Ctx
  | _, _, _, _, _, _, .call d => some (.call d)
  | _, _, _, _, _, _, .ask _ => none
  | _, _, _, n, ρ, δ, .bind (a := .list) c e =>
    return .letV (← toCtx n ρ δ c) (← toCtx (n + 1) (.cons (b := .list) (some n) ρ) δ e)
  | _, _, _, _, _, _, .bind (a := .bool) _ _ => none
  | _, _, _, n, ρ, δ, .delay c e =>
    return .letC (← toCtx n ρ δ c) (← toCtx (n + 1) ρ (.cons n δ) e)
  | _, _, _, n, ρ, _, .read i => (ρ _ i).map fun k => .ref (n - 1 - k)
  | _, _, _, n, _, δ, .run i => some (.ref (n - 1 - δ _ i))
  | _, _, _, _, _, _, .select .. => none
  | _, _, _, _, _, _, .op0 f => some (.op0 f)
  | _, _, _, n, ρ, δ, .op1 f x => (toCtx n ρ δ x).map (.op1 f)
  | _, _, _, n, ρ, δ, .op2 f x y => return .op2 f (← toCtx n ρ δ x) (← toCtx n ρ δ y)

/-- `toCtx` for a body. -/
def toBody : {Γ Δ : Cx} → {a : Ty} → Nat → Env (fun _ => Option Nat) Γ → Env (fun _ => Nat) Δ →
    Tm Γ Δ a → Option V21Occ.Body
  | _, _, _, n, ρ, δ, .bind (.ask a) (.select (.read .here) e₁ e₂) =>
    return .mtch a (← toBody n (.cons (b := .bool) none ρ) δ e₁) (← toBody n (.cons (b := .bool) none ρ) δ e₂)
  | _, _, _, n, ρ, δ, .bind (a := .list) c e =>
    return .letV (← toCtx n ρ δ c) (← toBody (n + 1) (.cons (b := .list) (some n) ρ) δ e)
  | _, _, _, n, ρ, δ, e => (toCtx n ρ δ e).map .tail

/-- Whether two units' levels are taken for candidates: the class's type. -/
def candidate (u : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? (u ++ `L) | return false
  return ci.levelParams.isEmpty && (← isDefEq ci.type (mkConst ``FuelTy))

/-- **The comparison of step V23.4 over every lifted unit in scope**: for each of the class's type,
whether the arm written from its source's term is production's, and whether step V21's reader reads the
same occurrences, where it reads the unit. -/
def scan : MetaM (Array (Name × String × String)) := do
  let mut out := #[]
  for (_, lf) in (Cleap.Meta.liftedFunExt.getState (← getEnv)).toList do
    let u := lf.lift.getPrefix
    unless ← candidate u do continue
    let some s ← subject? u | continue
    match ← decideUnit s with
    | .error w => out := out.push (u, w.kind, "")
    | .ok f =>
      let v21 ← try
          let b := (← V21Read.readBody s.G).body
          pure <| match toBody 0 .nil .nil f.term with
            | some b' => if b' == b then "the same" else "another"
            | none => "no such data"
        catch _ => pure "unread"
      out := out.push (u, "equal", v21)
  return out.qsort fun a b => a.1.toString < b.1.toString

/--
info: 7 of 8 units compared: equal
---
info: Cleap.Bridge.V23Lams.early: equal; step V21's reader: the same
---
info: Cleap.Bridge.V23Lams.inside: equal; step V21's reader: unread
---
info: Cleap.Bridge.V23Lams.nested: unreadable
---
info: Cleap.Bridge.V23Lams.redex: equal; step V21's reader: the same
---
info: Cleap.Bridge.V23Lams.reject: equal; step V21's reader: the same
---
info: Cleap.Bridge.V23Lams.takeOrStop: equal; step V21's reader: the same
---
info: Cleap.Bridge.V23Lams.unused: equal; step V21's reader: the same
---
info: List.filter: equal; step V21's reader: the same
-/
#guard_msgs in
#eval show MetaM _ from do
  let l ← scan
  logInfo m!"{(l.filter (·.2.1 == "equal")).size} of {l.size} units compared: equal"
  for (u, a, b) in l do logInfo m!"{u}: {a}{if b == "" then "" else s!"; step V21's reader: {b}"}"

/-! ## T5: the exception answers G3, and nothing else -/

/-- A unit that fails G3, by its matcher, and another check: the digit of one call is a parameter's
value. -/
def both.G {α : Type} [NonDet α] (j : Nat) (k : Supply → _root_.List.L α → _root_.List.L α) (lvl : Nat)
    (s : Supply) (p : V20Filter.Pred α) : _root_.List.L α → _root_.List.L α
  | .nil => .nil
  | .cons h t => List.filter.M1.L lvl (fun _ => both.G j k lvl (Cleap.Supply.site 1 s) p t)
      (fun _ => .cons h (both.G j k lvl (Cleap.Supply.site j s) p t)) (p (Cleap.Supply.site 0 s) h)
  | .choice i ars alts => NonDet.choice i ars fun m => both.G j k lvl s p (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s)
  | .guard g c x => NonDet.guard g c (both.G j k lvl s p x)
  | .cut => NonDet.cut

/-- Its fuel function. -/
def both.L {α : Type} [NonDet α] (j : Nat) :
    Nat → Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α
  | 0 => fun s p x => both.G j (fun _ _ => NonDet.cut) 0 s p x
  | n + 1 => fun s p x => both.G j (fun s t => both.L j n s p t) (n + 1) s p x

/-- Every check's verdict on a level, and the outcome without the exception and with it. -/
def outcomes (G : Name) : MetaM (List (String × Bool) × List (Option String)) := do
  let fs ← findings G
  return (fs.map fun (c, r) => (c.text, r.isNone),
    [false, true].map fun granted => (outcome granted fs).map (·.1.text))

-- `List.filter`: G3 alone. `both`: with the exception granted, the other refusal is still the outcome.
/--
info: ([("G3", false), ("literal sites", true), ("the validator", true)], [some "G3", none])
-/
#guard_msgs in
#eval outcomes ``List.filter.G

/--
info: ([("G3", false), ("literal sites", false), ("the validator", false)], [some "G3", some "literal sites"])
-/
#guard_msgs in
#eval outcomes ``both.G

-- all the checks are printed
/--
info: Cleap.Bridge.V23Tests.both.G: G3 refuses, literal sites refuses, the validator refuses; the exception to G3 holds; it would be refused still, by literal sites; production's verdict stands
-/
#guard_msgs in
#eval show MetaM _ from do logInfo (← report ``both.G none)

/-- Two independent calls at one site, each the argument of an operation. -/
def sameSite.G {α : Type} [NonDet α] (k : Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α)
    (lvl : Nat) (s : Supply) (p : V20Filter.Pred α) : _root_.List.L α → _root_.List.L α
  | .nil => .nil
  | .cons _ t => V21Twin.glue (sameSite.G k lvl (Cleap.Supply.site 1 s) p t)
      (sameSite.G k lvl (Cleap.Supply.site 1 s) p t)
  | .choice i ars alts => NonDet.choice i ars fun m => sameSite.G k lvl s p (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (sameSite.G k lvl s p x)
  | .cut => NonDet.cut

/-- Its fuel function. -/
def sameSite.L {α : Type} [NonDet α] : Nat → Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α
  | 0 => fun s p x => sameSite.G (fun _ _ _ => NonDet.cut) 0 s p x
  | n + 1 => fun s p x => sameSite.G (fun s p t => sameSite.L n s p t) (n + 1) s p x

-- Production's check of the supplies finds a call's supply by the level's type (step V24.1), here behind a
-- type parameter, an instance, a continuation and the fuel. Before that step it read the third argument
-- and accepted this level.
/--
info: (true,
  [("G3", some "two recursive calls at site 1"), ("literal sites", none), ("the validator", some "no record (no key)")])
-/
#guard_msgs in
#eval show MetaM _ from do
  return ((← V20G3Class.productionRefusal ``sameSite.G).isSome,
    (← findings ``sameSite.G).map fun (c, r) => (c.text, r))

-- `findings` divides production's verdict, and doesn't change it: over the lifted units in scope,
-- production refuses where one of the first two checks does, and nowhere else.
/-- info: true -/
#guard_msgs in
#eval show MetaM Bool from do
  let mut same := true
  for (_, lf) in (Cleap.Meta.liftedFunExt.getState (← getEnv)).toList do
    let G := lf.lift.getPrefix ++ `G
    unless (← getEnv).contains G do continue
    let fs ← findings G
    let ours := fs.any fun (c, r) => c != .validator && r.isSome
    let theirs := (← V20G3Class.productionRefusal G).isSome
    if ours != theirs then
      logInfo m!"{G}: {ours}, {theirs}"
      same := false
  return same

/--
info: List.filter.G: G3 refuses, literal sites accepts, the validator accepts; the exception to G3 holds; nothing else refuses it; production's verdict stands
-/
#guard_msgs in
#occurrence_compare List.filter

/--
info: Cleap.Bridge.V23Lams.early.G: G3 accepts, literal sites accepts, the validator accepts; the exception to G3 holds; nothing else refuses it; production's verdict stands
-/
#guard_msgs in
#occurrence_compare Cleap.Bridge.V23Lams.early

/--
info: Cleap.Bridge.V23Lams.nested.G: G3 refuses, literal sites accepts, the validator accepts; no exception to G3: its arm can't be read: an operation in place of a Boolean: `Bool.L.true`.
From the source: bind (ask 0) (select (read 0) (call 1) (op1 0 (select (read 0) (op0 0) (call 2)))); it would be refused still, by G3; production's verdict stands
-/
#guard_msgs in
#occurrence_compare Cleap.Bridge.V23Lams.nested

end Cleap.Bridge.V23Tests
