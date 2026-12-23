import Cleap.Bridge.M4Tests
import Cleap.Bridge.M7Max
import Cleap.Bridge.V5Client

/-!
# Cleap.Bridge.P23Tests: the tests of step P23 (doc/TASK-P23.md)

A key proof for a program whose choice has a guard inside a side (`Cleap.choice2_keys_sides`).

* **T1.** `maxF`, `exchanged`, `max3` and `maxLo` have key proofs, and the claims that need them.
* **T2, T3.** The key proof of `maxF` doesn't check at a program with another guard, nor at `exchanged`,
  whose sides kept each other's guards; the refusal says at which guard the programs differ.
* **T4.** A shared choice read in both sides, with and without guards of its own; a guard above the
  choice and one inside it at the same variable; a choice of many guarded sides. A union of regions is
  split without cost to the search depth, and a hypothesis about the whole union still serves.
* **T5.** One key with two payloads: refused on one path, by the walk and in fact; accepted on two.
* **K1, K2.** The rule gives each side its own decision, so a choice read again inside its own side is
  known there.
* An injected failure and its retry.
-/

namespace Cleap.Bridge.P23Tests

open Lean Elab Command Meta Cleap.Meta
open Cleap.Std (N)
open KicsLean (Supply Valuation ID LinAtom KeyS KeyCons KeyShape Region choose)
open Cleap.Bridge.M7Max

/-! ## T1: the four programs, and what they gain -/

/-- info: Cleap.Bridge.M7Max.maxF: keys: Cleap.Bridge.M7Max.maxF.L.keys; key consistency: Cleap.Bridge.M7Max.maxF.keyCons -/
#guard_msgs in #logic_keys Cleap.Bridge.M7Max.maxF
/-- info: Cleap.Bridge.M7Max.exchanged: keys: Cleap.Bridge.M7Max.exchanged.L.keys; key consistency: Cleap.Bridge.M7Max.exchanged.keyCons -/
#guard_msgs in #logic_keys Cleap.Bridge.M7Max.exchanged
/-- info: Cleap.Bridge.M7Max.max3: keys: Cleap.Bridge.M7Max.max3.L.keys; key consistency: Cleap.Bridge.M7Max.max3.keyCons -/
#guard_msgs in #logic_keys Cleap.Bridge.M7Max.max3
/-- info: Cleap.Bridge.M4Tests.maxLo: keys: Cleap.Bridge.M4Tests.maxLo.L.keys; key consistency: Cleap.Bridge.M4Tests.maxLo.keyCons -/
#guard_msgs in #logic_keys Cleap.Bridge.M4Tests.maxLo

/-! ## T2, T3: a key proof is a proof about one program -/

/-- `maxF` with one guard changed: `a + 1 ≤ b` for `a ≤ b` in the second side. -/
@[logic] def changed : N :=
  let p : N := free; let q : N := free; let a : N := free; let b : N := free
  atom!(a ≤ p) &> atom!(b ≤ q) &> ((atom!(b ≤ a) &> a) <|> (atom!(a + 1 ≤ b) &> b))

/-- The guards of a lifted body in order, each with the sides of the choices around it (0 or 1,
outermost first). -/
def guardsOf (sides : List Nat) : Expr → List (List Nat × Expr)
  | .lam _ _ b _ => guardsOf sides b
  | .letE _ _ v b _ => guardsOf sides v ++ guardsOf sides b
  | .app f a =>
    if f.getAppFn.isConstOf ``KicsLean.linAtom then [(sides, .app f a)] else
    let inSide := f.isAppOf ``Cleap.choice2 && 3 ≤ f.getAppNumArgs
    guardsOf sides f ++ guardsOf (if inSide then sides ++ [f.getAppNumArgs - 3] else sides) a
  | _ => []

/-- The first guard at which two lifted bodies differ: the sides of the choices around it, and its
position among the guards of the body, from 1. -/
def firstDifference (e e' : Expr) : Option (List Nat × Nat) := Id.run do
  let (gs, gs') := (guardsOf [] e, guardsOf [] e')
  for ((sides, g), (sides', g')) in gs.zip gs', n in [1:gs.length + 1] do
    if g != g' || sides != sides' then return some (sides, n)
  return none

/-- `#keys_at p q`: whether the kernel accepts `p`'s key proof as the one of `q`, and if not, at which
guard the two programs differ. -/
elab "#keys_at " p:ident q:ident : command => do
  let lift (x : Ident) : CommandElabM Name :=
    liftCoreM (realizeGlobalConstNoOverload (mkIdentFrom x (x.getId ++ `L)))
  let (P, Q) := (← lift p, ← lift q)
  let type := (← getConstInfo (Q ++ `keys)).type
  let decl := Declaration.thmDecl {
    name := `P23.transferred, levelParams := [], type, value := mkConst (P ++ `keys) }
  match (← getEnv).addDeclCore 0 (USize.ofNat maxRecDepth.defValue) decl none with
  | .ok _ => logInfo m!"the key proof of {p} checks at {q}"
  | .error _ =>
    let some v := Cleap.Meta.valueOrProof? (← getConstInfo P) | throwError "{P} has no value"
    let some v' := Cleap.Meta.valueOrProof? (← getConstInfo Q) | throwError "{Q} has no value"
    match firstDifference v v' with
    | none => throwError "the key proof of {p} doesn't check at {q}, and no guard differs"
    | some (sides, n) =>
      let place := if sides.isEmpty then m!"outside every choice"
        else m!"in side {" of side ".intercalate (sides.reverse.map toString)} of the choice"
      logInfo m!"the key proof of {p} doesn't check at {q}: they differ at guard {n}, {place}"

/-- info: the key proof of maxF checks at maxF -/
#guard_msgs in #keys_at maxF maxF
/-- info: the key proof of maxF doesn't check at changed: they differ at guard 4, in side 1 of the choice -/
#guard_msgs in #keys_at maxF changed
/-- info: the key proof of maxF doesn't check at exchanged: they differ at guard 3, in side 0 of the choice -/
#guard_msgs in #keys_at maxF exchanged

/-! ## T4: sharing, and one variable in two guards -/

/-- A shared choice, read by the guard and by the result of both sides. -/
@[logic] def readTwice : N :=
  let p : N := free; let q : N := free; let c : N := p <|> N.succ q
  (atom!(c ≤ p) &> c) <|> (atom!(p ≤ c) &> N.succ c)

/-- The same, where the shared choice has a guard in each side, under a guard. -/
@[logic] def readTwiceGuarded : N :=
  let p : N := free; let q : N := free
  let c : N := (atom!(p ≤ q) &> p) <|> (atom!(q ≤ p) &> q)
  atom!(q ≤ p) &> ((atom!(c ≤ p) &> c) <|> (atom!(p ≤ c) &> c))

/-- The shared choice handed twice to a call in one side, and returned by the other. -/
@[logic] def handedOn : N :=
  let p : N := free; let q : N := free
  let c : N := (atom!(p ≤ q) &> p) <|> (atom!(q ≤ p) &> q)
  atom!(p ≤ q) &> ((atom!(p ≤ q) &> Cleap.Std.add c c) <|> (atom!(p ≤ q) &> c))

/-- The same guard above the choice and inside it: two posts, at two sites. -/
@[logic] def aboveAndInside : N :=
  let p : N := free; let a : N := free
  atom!(a ≤ p) &> ((atom!(a ≤ p) &> a) <|> (atom!(p ≤ a) &> N.succ a))

/-- Eight guarded sides, one choice inside the other. -/
@[logic] def eight : N :=
  let p : N := free; let a : N := free
  atom!(a ≤ p) &> ((atom!(p ≤ a) &> a) <|> ((atom!(p ≤ a) &> a) <|> ((atom!(p ≤ a) &> a) <|>
    ((atom!(p ≤ a) &> a) <|> ((atom!(p ≤ a) &> a) <|> ((atom!(p ≤ a) &> a) <|>
      ((atom!(p ≤ a) &> a) <|> (atom!(p ≤ a) &> a))))))))

run_cmd do
  for q in [`changed, `readTwice, `readTwiceGuarded, `handedOn, `aboveAndInside, `eight] do
    let q := `Cleap.Bridge.P23Tests ++ q
    unless (← getEnv).contains (q ++ `keyCons) do
      throwError "{q}: {(keysReasonOf (← getEnv) (q ++ `L)).map (·.cause)}"

/-! ### A union is split, unless a hypothesis is about the whole of it -/

/-- Closes the goal by the walk's search over `rules`, or fails. -/
elab "by_rules " rules:ident : tactic => do
  let rules ← if rules.getId == `sub then pure Cleap.Meta.MonoTac.subRules else pure Cleap.Meta.MonoTac.disjRules
  unless ← Cleap.Meta.MonoTac.ruleClose rules 10 (← Elab.Tactic.getMainGoal) do throwError "not closed"
  Elab.Tactic.setGoals []

example {A B C D : Region} (h : Region.Sub (.union A B) C) :
    Region.Sub (.union A B) (.union C D) := by by_rules sub
example {A B C : Region} (h : Region.Sub A C) (h' : Region.Sub B C) :
    Region.Sub (.union A B) C := by by_rules sub
example {A B : Region} {n : Nat} {s : Supply} (h : KicsLean.Disj (.union A B) (.under s)) :
    KicsLean.Disj (.union A B) (.under (n :: s)) := by by_rules disj

-- The walk calls the search from outside the goal's local context: a region that is a variable of the
-- goal alone is no fault.
run_meta do
  let g ← withLocalDeclD `U (mkConst ``KicsLean.Region) fun U => do
    let bot := mkConst ``KicsLean.Region.bot
    let goal ← mkFreshExprMVar (← mkAppM ``KicsLean.Disj #[U, ← mkAppM ``KicsLean.Region.union #[bot, bot]])
    return goal.mvarId!
  unless ← Cleap.Meta.MonoTac.ruleClose Cleap.Meta.MonoTac.disjRules 14 g do throwError "not closed"

/-! ## T5: one key, two payloads -/

section Clash

/-- The atom `x ≤ k`, posted at the key of the site `n`. -/
def post (n : Nat) (s : Supply) (k : Int) : KicsLean.Bool.L :=
  KicsLean.linAtom (Supply.site n s) .le [(1, (KicsLean.NonDet.hole (Supply.idAt 0 s) : N.L).toRef)] (-k)

/-- The guard above the choice and the one in its first side have the key of site 1, with different
payloads: on one path. -/
def onePath (n : Nat) (s : Supply) : N.L :=
  KicsLean.ensure.L n (post 1 s 5) (choice2 (Supply.idAt 2 s)
    (fun _ => KicsLean.ensure.L n (post 1 s 7) .zero) (fun _ => .zero))

/-- The guards of the two sides have the key of site 1, with different payloads: on two paths. -/
def twoPaths (n : Nat) (s : Supply) : N.L :=
  KicsLean.ensure.L n (post 3 s 5) (choice2 (Supply.idAt 2 s)
    (fun _ => KicsLean.ensure.L n (post 1 s 5) .zero) (fun _ => KicsLean.ensure.L n (post 1 s 7) .zero))

/-- The walk as the generator runs it, on a term written by hand. -/
elab "run_walk" : tactic => do
  let ls := keysLemmaIdents (← getEnv)
  Tactic.evalTactic (← `(tactic| cleap_keys_shared [$ls,*]))

variable (σ : Valuation) (K : ID → Option LinAtom) (n : Nat) (s : Supply)

example : KeyS σ K (.under s) (twoPaths n s) := by
  simp only [twoPaths, post]
  run_walk

example : True := by
  fail_if_success
    have : KeyS σ K (.under s) (onePath n s) := by
      simp only [onePath, post]
      run_walk
  trivial

/-- **The refused term is inconsistent**: where the first side is taken and the unknown is 0, both
payloads are posted. -/
theorem onePath_clash (U : Region) :
    ¬ ∀ σ : Valuation, KeyS σ (fun _ => none) U (onePath 1 .root) := by
  intro h
  have h' := (h fun _ => default).cons (Supply.site 1 .root).id ⟨[(Supply.idAt 0 .root, 1)], -5, .le⟩
    ⟨[(Supply.idAt 0 .root, 1)], -7, .le⟩ (by decide) (by decide)
  exact absurd h' (by decide)

/-! ## K1, K2: what is known inside a side -/

/-- A choice read again inside its own first side. The inner reading's second side is `onePath`, which
no proof could serve, and which is never taken there. -/
def readAgain (n : Nat) (s : Supply) : N.L :=
  choice2 (Supply.idAt 2 s)
    (fun _ => choice2 (Supply.idAt 2 s) (fun _ => KicsLean.ensure.L n (post 1 s 5) .zero)
      (fun _ => onePath n s))
    (fun _ => .zero)

example : KeyS σ K (.union (.union (.under (Supply.site 1 s)) .bot) .bot) (readAgain n s) :=
  choice2_keys_sides
    (fun _ h => choice2_keys_sides
      (fun _ _ => by simp only [post]; run_walk)
      -- The inner choice can't take its second side: the outer one took the first.
      (fun _ h' => absurd (h.symm.trans h') (by decide)))
    (fun _ _ => by run_walk)

end Clash

/-! ## The claims of T1

Without a key proof these commands reported missing evidence. -/

#guard_msgs (drop info) in
#logic_pairing Cleap.Bridge.M7Max.maxF
/--
info: #logic_derive_claims Cleap.Bridge.M7Max.maxF:
  certified: maxF.certified
  sound: maxF.sound
  covered: maxF.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: maxF.correct
-/
#guard_msgs in
#logic_derive_claims Cleap.Bridge.M7Max.maxF
#guard_msgs (drop info) in
#logic_graph_covers Cleap.Bridge.M7Max.maxF
#guard_msgs (drop info) in
#logic_graph_covers Cleap.Bridge.M7Max.exchanged
#guard_msgs (drop info) in
#logic_graph_covers Cleap.Bridge.M7Max.max3
#guard_msgs (drop info) in
#logic_graph_covers Cleap.Bridge.M4Tests.maxLo

/-- info: 'Cleap.Bridge.M7Max.max3.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.M7Max.max3.keyCons
/-- info: 'Cleap.Bridge.P23Tests.eight.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eight.keyCons
/-- info: 'Cleap.Bridge.M7Max.maxF.correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.M7Max.maxF.correct

/-! ## An injected failure, and the retry -/

-- A key proof that fails after its work is recorded as an injected fault and leaves no declaration; the
-- same command then succeeds under the same names. Everything is undone at the end.
run_cmd do
  let q := `Cleap.Bridge.P23Tests.retried
  let def_ ← (set_option hygiene false in `(command| @[logic] def retried : N :=
    let p : N := free; let a : N := free
    atom!(a ≤ p) &> ((atom!(a ≤ p) &> a) <|> (atom!(p ≤ a) &> p))))
  let s ← get
  withScope (fun sc => { sc with
      opts := Atomic.cleap.test.injectFailureAt.set sc.opts (q ++ `keys).toString }) <| elabCommand def_
  let env ← getEnv
  let some (.fault .injected _) := keysReasonOf env (q ++ `L)
    | throwError "the injected failure isn't recorded: {repr (keysReasonOf env (q ++ `L))}"
  if env.contains (q ++ `L ++ `keys) || env.contains (q ++ `keyCons) then
    throwError "the failed key proof left a declaration"
  set s
  elabCommand def_
  unless (← getEnv).contains (q ++ `keyCons) do throwError "the retry failed"
  set s

end Cleap.Bridge.P23Tests
