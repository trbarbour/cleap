import Cleap.Tests.AtomSurface

/-!
# Cleap.Bridge.P24Tests: keys for one guarded value read twice (step P24)

doc/TASK-P24.md T1, T2, T4. Test module.

A `let` binds one value. Where the value has a guard and is read twice, one atom is posted, once. The
walk shares every guarded value that a goal reads more than once (`Cleap.Meta.keysSidesWalk`); since this
step it is tried on a goal without a choice too.

* **T1.** `AtomSurface.sharedAtom`; a guarded value read three times; one with a guard inside a guard; one
  read by an atom and by the body it guards.
* **T2.** Two guards with the same text are two bindings: two posts, two keys, nothing shared. Two
  payloads at one key are refused, and are inconsistent in fact.
* **T4.** A fault in the last attempt is reported as a fault, and a retry succeeds.

T3 is `Cleap.Bridge.P23Tests`, which is unchanged.
-/

namespace Cleap.Bridge.P24Tests

open Lean Elab Command Meta Cleap.Meta
open Cleap.Std (N)
open Cleap Cleap.Tests
open KicsLean (Supply Valuation ID LinAtom KeyS Region)

/-! ## T1: one value, read again -/

/-- info: Cleap.Tests.AtomSurface.sharedAtom: keys: Cleap.Tests.AtomSurface.sharedAtom.L.keys; key consistency: Cleap.Tests.AtomSurface.sharedAtom.keyCons -/
#guard_msgs in #logic_keys Cleap.Tests.AtomSurface.sharedAtom

/-- Read three times. -/
@[logic] def three : N :=
  let x : N := free
  let c := atom!(x ≤ 1)
  c &> c &> c &> x

/-- The value read twice has a guard inside a guard. -/
@[logic] def inner : N :=
  let x : N := free; let y : N := free
  let c := atom!(x ≤ 1) &> atom!(y ≤ x)
  c &> c &> y

/-- A guarded number, read by an atom and by the body that the atom guards. -/
@[logic] def operand : N :=
  let x : N := free
  let y : N := atom!(x ≤ 3) &> x
  atom!(1 ≤ y) &> y

/-- The brief's example: a guarded value handed twice to a call. The walk of step P14 serves it. -/
@[logic] def handed : N :=
  let x : N := free
  let y : N := atom!(1 ≤ x) &> x
  Cleap.Std.add y y

/-! ## T2: two bindings with one text -/

/-- Two guards with the same text. -/
@[logic] def apart : N :=
  let x : N := free
  let c := atom!(x ≤ 1)
  let d := atom!(x ≤ 1)
  c &> d &> x

/-- The keys of the atoms that each answer of a run posted. -/
def posted (t : N.L) : List (List ID) := (AtomSurface.run t.toRef).1.map fun r => r.1.map (·.1)

-- One post for one value, however often it is read; two for two values.
theorem three_posts : (posted (three.L 3 .root)).map (·.length) = [1] := by decide +kernel
theorem apart_posts : (posted (apart.L 3 .root)).map (·.length) = [2] := by decide +kernel

/-- The terms that a proof shares: the values `a` of its uses of `KicsLean.KeyS.share`. -/
def sharedIn : Expr → List Expr
  | .app f a =>
    let rest := sharedIn f ++ sharedIn a
    if f.isAppOfArity ``KeyS.share 12 then a :: rest else rest
  | .lam _ t b _ | .forallE _ t b _ => sharedIn t ++ sharedIn b
  | .letE _ t v b _ => sharedIn t ++ sharedIn v ++ sharedIn b
  | .mdata _ e | .proj _ _ e => sharedIn e
  | _ => []

run_cmd do
  let env ← getEnv
  for (q, n) in [(`three, 1), (`inner, 1), (`operand, 1), (`handed, 1), (`apart, 0)] do
    let q := `Cleap.Bridge.P24Tests ++ q
    unless env.contains (q ++ `keyCons) do
      throwError "{q}: {(keysReasonOf env (q ++ `L)).map (·.cause)}"
    -- What is shared: the one value that is read again, and nothing where two values have one text.
    let shared := (sharedIn ((valueOrProof? (← getConstInfo (q ++ `L ++ `keys))).getD default)).eraseDups
    unless shared.length == n do throwError "{q} shares {shared.length} values: {shared}"

section Clash

/-- The atom `x ≤ k`, posted at the key of the site `n`, as the lifter writes a bound atom. -/
def post (n : Nat) (s : Supply) (k : Int) : _root_.Bool.L :=
  .ofRef (KicsLean.linAtom (Supply.site n s) .le [(1, (KicsLean.NonDet.hole (Supply.idAt 0 s) : N.L).toRef)] (-k))

/-- Two guards, the outer one read twice, at the sites `i` and `j` with the bounds 5 and 7. -/
def two (i j n : Nat) (s : Supply) : N.L :=
  KicsLean.ensure.L n (post i s 5).toRef (KicsLean.ensure.L n (post i s 5).toRef
    (KicsLean.ensure.L n (post j s 7).toRef .zero))

/-- The walk as the generator runs it, on a term written by hand. -/
elab "run_walk" : tactic => do
  let ls := keysLemmaIdents (← getEnv)
  Tactic.evalTactic (← `(tactic| cleap_keys_shared [$ls,*]))

variable (σ : Valuation) (K : ID → Option LinAtom) (n : Nat) (s : Supply)

example : KeyS σ K (.under s) (two 1 2 n s) := by
  simp only [two, post]
  run_walk

-- The mutant: both guards at one key, with two payloads.
example : True := by
  fail_if_success
    have : KeyS σ K (.under s) (two 1 1 n s) := by
      simp only [two, post]
      run_walk
  trivial

/-- **The mutant is inconsistent**: where the unknown is 0, both payloads are posted at one key. -/
theorem two_clash (U : Region) : ¬ ∀ σ : Valuation, KeyS σ (fun _ => none) U (two 1 1 1 .root) := by
  intro h
  have h' := (h fun _ => default).cons (Supply.site 1 .root).id ⟨[(Supply.idAt 0 .root, 1)], -5, .le⟩
    ⟨[(Supply.idAt 0 .root, 1)], -7, .le⟩ (by decide) (by decide)
  exact absurd h' (by decide)

end Clash

/-- info: 'Cleap.Bridge.P24Tests.inner.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inner.keyCons
/-- info: 'Cleap.Tests.AtomSurface.sharedAtom.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.AtomSurface.sharedAtom.keyCons

/-! ## T4: a fault in the last attempt, and the retry -/

run_cmd do
  let q := `Cleap.Bridge.P24Tests.retried
  let def_ ← (set_option hygiene false in `(command| @[logic] def retried : N :=
    let x : N := free
    let c := atom!(x ≤ 1)
    c &> c &> x))
  let s ← get
  withScope (fun sc => { sc with opts := Atomic.cleap.test.injectAt.set sc.opts "keysSides" }) <| elabCommand def_
  let env ← getEnv
  -- The first attempts fail for an ordinary reason; the fault is what is reported.
  let some r := keysReasonOf env (q ++ `L) | throwError "no reason is recorded"
  unless r.isFault do throwError "the fault in the last attempt is hidden: {r.message}"
  if env.contains (q ++ `L ++ `keys) || env.contains (q ++ `keyCons) then
    throwError "the failed key proof left a declaration"
  set s
  elabCommand def_
  unless (← getEnv).contains (q ++ `keyCons) do throwError "the retry failed"
  set s

end Cleap.Bridge.P24Tests
