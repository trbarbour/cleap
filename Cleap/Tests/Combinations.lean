import Cleap.Tests.Milestone
import Cleap.Tests.Rigid
import Cleap.Tests.Boundaries
import Cleap.Tests.Evidence
import Cleap.PreludeProofs
open Cleap.Std (N)

/-!
# Cleap.Tests.Combinations: supply IDs and feature combinations (TASK-3i T7, E1, E2, C1–C8)

Step 3y's tests covered the brief's shapes one at a time, and review then found defects in
their combinations (REPORT-3y). These tests combine free variables, sharing, aliases,
forwarding, closures, tier 2 calls, mutual recursion and guards, through the verified search
`KicsLean.searchAt` (and `Refining.search` where the generator proved the evidence).

* T7 (J4): the supply lemmas of `Cleap/PreludeProofs.lean`, axioms pinned.
* E1: the exact IDs of `sumTwo.L n []`: `x` and `y` distinct, `x` the same at both uses, and
  the site of `=:=` disjoint from both.
* E2: a variable used three times across a call boundary; one variable passed through the
  alias `aliasH` and the forwarding `forward` (B1, B3), and unified.
* C1: a free variable × an alias × `=:=`.
* C2: a shared choice × `=:=` × a guard.
* C3: `=:=` with a cut operand, in both orders: the flag says "cut", not "exhaustive".
* C4: a closure that captures a free variable, then unified.
* C5: tier 2 × a shared free variable × a guard.
* C6: a mutual pair under `=:=`.
* C7: a guard that fails at low fuel and succeeds at high fuel.
* C8: definitions without evidence: `R` doesn't exist, the reason is reported, `searchAt` works.
-/

namespace Cleap.Tests.Combinations

open Cleap.Tests

/-- Ground values of a search result (`none` for a non-ground answer). -/
abbrev values := Constraints.values

/-- The values and whether the search is exhaustive. -/
def run (P : KicsLean.Program N.L) (n : Nat) : List (Option N) × Bool :=
  let r := KicsLean.searchAt P n
  (values r, r.flags.exhaustive)

@[logic] def one : N := .succ .zero
@[logic] def two : N := .succ one
@[logic] def three : N := .succ two
@[logic] def four : N := .succ three

/-! ## T7 (J4): supply discipline

`idAt` is injective; IDs below two different sites of one supply never collide; an argument
hole is never a supply ID. Theorems, so they may use `propext`. -/

/-- info: 'Cleap.Supply.idAt_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Supply.idAt_inj
/-- info: 'Cleap.Supply.id_below_sites_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Supply.id_below_sites_ne
/-- info: 'Cleap.Supply.arg_ne_id' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Supply.arg_ne_id

/-! ## E1: the IDs of the milestone query -/

/-- `x` is `prog [0]` at both of its uses, `y` is `prog [1]`, and `=:=` gets site `[2]`. -/
theorem e1_ids (n : Nat) :
    (Milestone.sumTwo.L n []).toRef = KicsLean.ensure.L n
      (KicsLean.unify [2]
        (KicsLean.add.L n (.hole (.prog [0])) (.hole (.prog [1])))
        (.succ (.succ .zero)))
      (.hole (.prog [0])) :=
  Milestone.toRef_sumTwo n []

/-- `x` and `y` are distinct. -/
example : Cleap.Supply.idAt 0 [] ≠ Cleap.Supply.idAt 1 [] := fun h =>
  absurd (Cleap.Supply.idAt_inj h).1 (by decide)

/-- Every ID the unifier creates below its site `[2]` differs from `x` and `y`. -/
example {t : KicsLean.Supply} (ht : Cleap.Supply.Below t (Cleap.Supply.site 2 [])) (k : Nat)
    (hk : k < 2) : KicsLean.Supply.id t ≠ Cleap.Supply.idAt k [] :=
  Cleap.Supply.id_below_sites_ne (by omega) ht (Cleap.Supply.below_refl _)

/-! ## E2 and C1: call boundaries, aliases and forwarding -/

/-- `a` is used three times in the callee. -/
@[logic] def tri (a : N) : N := Constraints.add a (Constraints.add a a)

/-- E2: `x + x + x = 3` has the one solution `1`. -/
@[logic] def e2a : N := let x : N := free; (tri x =:= three) &> x
#guard run e2a.L 8 = ([some (n 1)], true)
#guard (e2a.R.search 8).flags.exhaustive

/-- E2: `x` through the alias and the forwarding function. Each use chooses its own coin `c`
(B1, B3), and `c₁ + x = 1`, `c₂ + x = 2` hold together only at `x = 1`. -/
@[logic] def e2b : N := let x : N := free
  (Boundaries.aliasH .zero x =:= one) &> (Boundaries.forward Sharing.h .zero x =:= two) &> x
#guard run e2b.L 8 = ([some (n 1)], true)
-- E1 test T1: the evidence is found under the default heartbeats (step E1.2's syntax-directed
-- `cleap_mono`; before it, `e2b` needed `maxHeartbeats 1000000`).
#guard (e2b.R.search 8).flags.exhaustive

-- The heartbeat pin: the same unit gets its evidence at half the default limit, so the
-- default leaves at least 2x headroom. (Before E1.2 it needed `maxHeartbeats 1000000`.)
set_option maxHeartbeats 100000 in
/-- The same as `e2b`, kept as the performance twin (doc/ADOPTION.md, E1). -/
@[logic] def e2c : N := let x : N := free
  (Boundaries.aliasH .zero x =:= one) &> (Boundaries.forward Sharing.h .zero x =:= two) &> x
#guard (e2c.R.search 8).flags.exhaustive

/-- A point-free alias of `add`. -/
@[logic] def addA : N → N → N := Constraints.add

/-- C1: a free variable used twice through the alias, then unified. -/
@[logic] def c1 : N := let x : N := free; (addA x x =:= two) &> x
#guard run c1.L 8 = ([some (n 1)], true)
#guard (c1.R.search 8).flags.exhaustive

/-! ## C2: a shared choice under `=:=` and a guard

Unshared, the returned `c` could be `0` while both operands of `add` are `1`. -/

@[logic] def c2 : N := let c := Sharing.coin; (Constraints.add c c =:= two) &> c
#guard run c2.L 8 = ([some (n 1)], true)

/-! ## C3: a cut operand, in both orders

At fuel 0, `add x x` is cut; `succ zero =:= succ (add x x)` is then a cut, whichever side it
is on, and the round is not exhaustive. At fuel 1 the search finishes. -/

@[logic] def c3a : Bool := let x : N := free; (.succ .zero : N) =:= .succ (Constraints.add x x)
@[logic] def c3b : Bool := let x : N := free; (.succ (Constraints.add x x) : N) =:= .succ .zero

#guard (KicsLean.searchAt c3a.L 0).flags.narrowingCut
#guard (KicsLean.searchAt c3b.L 0).flags.narrowingCut
#guard !(KicsLean.searchAt c3a.L 0).flags.exhaustive
#guard !(KicsLean.searchAt c3b.L 0).flags.exhaustive
#guard (KicsLean.searchAt c3a.L 1).flags.exhaustive
#guard (KicsLean.searchAt c3b.L 1).flags.exhaustive

/-! ## C4: a closure capturing a free variable -/

@[logic] def c4 : N := let x : N := free; let f := fun y => Constraints.add x y; (f one =:= two) &> x
#guard run c4.L 8 = ([some (n 1)], true)
#guard (c4.R.search 8).flags.exhaustive

/-! ## C5: tier 2 with a shared variable and a guard

`addR` is declared tier 2. On a shared coin the search is exhaustive; on a shared free
variable the rigid call narrows it at the given fuel only, so the answer is found but the
round reports a narrowing cut (K5, K7). -/

@[logic] def c5 : N := let x : N := Sharing.coin; (Rigid.addR x x =:= two) &> x
#guard run c5.L 8 = ([some (n 1)], true)
-- E1 test T2: a tier 2 call (`addR`) no longer blocks evidence (E1.1, `rigid2_mono'`).
#guard (c5.R.search 8).flags.exhaustive
example : (c5.R.search 8).flags.exhaustive = true := by decide +kernel

@[logic] def c5f : N := let x : N := free; (Rigid.addR x x =:= two) &> x
#guard run c5f.L 8 = ([some (n 1)], false)
#guard (KicsLean.searchAt c5f.L 8).flags.narrowingCut

/-! ## C6: a mutual pair under `=:=` -/

mutual
/-- `⌊n / 2⌋`, through its odd partner. -/
@[logic] def hE : N → N
  | .zero => .zero
  | .succ m => hO m
/-- `⌈n / 2⌉`. -/
@[logic] def hO : N → N
  | .zero => .zero
  | .succ m => .succ (hE m)
end

@[logic] def c6 : N := let x : N := free; (hE x =:= one) &> x
#guard run c6.L 8 = ([some (n 2), some (n 3)], true)
#guard (c6.R.search 8).flags.exhaustive

/-! ## C7: no negative conclusion from a low round

At fuel 1 the guard `x + x = 4` has no answer, but the round is cut, so nothing follows; at
fuel 8 the answer `2` is found and the search is exhaustive. -/

@[logic] def c7 : N := let x : N := free; (Constraints.add x x =:= four) &> x
#guard run c7.L 1 = ([], false)
#guard run c7.L 8 = ([some (n 2)], true)
#guard (c7.R.search 1).answers.isEmpty && !(c7.R.search 1).flags.exhaustive
#guard (c7.R.search 8).flags.exhaustive

/-! ## C8: evidence for every unit above

Before step E1, `e2b` (heartbeats) and `c5` (a tier 2 call) had no `R`. Both now have one
(T1, T2 above); `#logic_evidence` reports it. -/

/-- info: Cleap.Tests.Combinations.c5.L is monotone: Cleap.Tests.Combinations.c5.L.mono -/
#guard_msgs in #logic_evidence c5.L

end Cleap.Tests.Combinations
