import Cleap.Bridge.P24Tests

/-!
# Cleap.Bridge.V26Keys: two tests for step P24, on what a key proof shares and what an attempt leaves (step V26.3)

doc/TASK-V26.md T4, T5, after `doc/REVIEW-LEAN-THROUGH-373.md` section 4. Test module.

* **T4.** A guarded *call* bound twice, with one text, is two calls: two posts, two keys, and a proof that
  shares each with its own reads alone. Bound once and read twice, it is one. (`P24Tests` has the same for an
  atom written in place.)
* **T5.** An attempt at a key proof that fails leaves nothing for the next one.
-/

namespace Cleap.Bridge.V26Keys

open Lean Elab Meta Tactic Cleap.Meta
open Cleap.Std (N)
open Cleap Cleap.Tests
open KicsLean (Supply Valuation ID LinAtom KeyS)
open Cleap.Bridge.P24Tests (posted sharedIn two post)

/-! ## T4: sharing goes by binding -/

/-- A guarded number. -/
@[logic] def small : N :=
  let x : N := free
  atom!(x ≤ 1) &> x

/-- One call, read twice. -/
@[logic] def once : N :=
  let c := small
  Cleap.Std.add c c

/-- Two calls with one text, each read once. -/
@[logic] def apart : N :=
  let c := small
  let d := small
  Cleap.Std.add c d

/-- Two calls with one text, each read twice. -/
@[logic] def apartTwice : N :=
  let c := small
  let d := small
  Cleap.Std.add (Cleap.Std.add c c) (Cleap.Std.add d d)

/-- The sites of the calls in a term, without repetition. -/
def sitesOf (e : Expr) (l : List Nat := []) : List Nat := match e with
  | .app f a =>
    let l := if e.isAppOfArity ``Cleap.Supply.site 2 then (f.appArg!.nat?.getD 99) :: l else l
    (sitesOf f (sitesOf a l)).eraseDups
  | _ => l

-- The number of keys that an answer posts at, and the sites in each value that the key proof shares. Where the
-- calls are two, no shared value holds both.
/--
info: Cleap.Bridge.V26Keys.once: [1] keys, shared [[0]]
---
info: Cleap.Bridge.V26Keys.apart: [2] keys, shared [[0], [1]]
---
info: Cleap.Bridge.V26Keys.apartTwice: [2] keys, shared [[0], [1], [0], [1]]
-/
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  let keys (t : Nat → Supply → N.L) : List Nat := (posted (t 3 .root)).map (·.eraseDups.length)
  for (q, ks) in [(`once, keys once.L), (`apart, keys apart.L), (`apartTwice, keys apartTwice.L)] do
    let q := `Cleap.Bridge.V26Keys ++ q
    unless env.contains (q ++ `keyCons) do throwError "{q} has no key proof"
    let shared := (sharedIn ((valueOrProof? (← getConstInfo (q ++ `L ++ `keys))).getD default)).eraseDups
    logInfo m!"{q}: {ks.eraseDups} keys, shared {shared.map (sitesOf ·)}"

/-! ## T5: a failed attempt leaves nothing -/

/-- How many metavariables have a value. -/
def assigned (m : MetavarContext) : Nat := m.eAssignment.foldl (fun n _ _ => n + 1) 0

/-- The attempts at the main goal, as the generator runs them; then the last attempt alone. The first attempt
(`keysWalk`) has to fail, and to have assigned something by then: else there is nothing to test. -/
elab "after_a_failure" : tactic => do
  let ls := keysLemmaIdents (← getEnv)
  let stx ← `(tactic| cleap_keys_shared [$ls,*])
  let g ← getMainGoal
  let s ← saveState
  -- caught below the tactic framework, whose own `try` puts the state back
  let failed ← fun ctx st => do
    try keysWalk ls ctx st; pure false
    catch _ => pure true
  let left := assigned (← getMCtx)
  s.restore
  let before := assigned (← getMCtx)
  evalKeysShared stx
  let whole ← instantiateMVars (.mvar g)
  s.restore
  keysSidesWalk stx
  let alone ← instantiateMVars (.mvar g)
  unless failed && left > before do throwError "no failure that leaves an assignment: {failed}, {left}, {before}"
  logInfo m!"the same proof as the last attempt's alone: {whole == alone}; complete: {!whole.hasMVar}"

-- the variables are introduced by the attempt itself, as in the generator's goals: that is what it assigns
/-- info: the same proof as the last attempt's alone: true; complete: true -/
#guard_msgs in
example : ∀ (σ : Valuation) (K : ID → Option LinAtom) (n : Nat) (s : Supply),
    KeyS σ K (.under s) (two 1 2 n s) := by
  simp only [two, post]
  after_a_failure

end Cleap.Bridge.V26Keys
