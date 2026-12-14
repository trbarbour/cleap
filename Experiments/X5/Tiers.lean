import Experiments.X4.Core
import Experiments.X4.Skeletons

/-!
# X5: tier declarations (D20, Q11)

`attribute [logic] f` (tier 1) and `attribute [logic rigid] f` (tier 2) record the tier in an environment
extension; `#logic_tier f` prints it. `attribute [logic]` also lifts (X4); `attribute [logic rigid]` has no lift
behind it yet. A tier is never changed silently (D20).
-/

-- Tier 1, declared by the X4 modules.
/-- info: List.append: tier 1 (attribute [logic]) -/
#guard_msgs in #logic_tier List.append

-- Both members of a mutual group share the declaration.
/-- info: LogicSkel.X4.isOdd: tier 1 (attribute [logic]) -/
#guard_msgs in #logic_tier X4.isOdd

-- Tier 2: well-founded recursion, which tier 1 cannot lift.
attribute [logic rigid] Nat.gcd
/-- info: Nat.gcd: tier 2 (attribute [logic rigid]) -/
#guard_msgs in #logic_tier Nat.gcd

-- Repeating a declaration is harmless; changing it is an error.
attribute [logic rigid] Nat.gcd
/-- error: logic: `Nat.gcd` is already declared Exp.Meta.Tier.rigid; a tier is not changed silently (D20) -/
#guard_msgs in attribute [logic] Nat.gcd
/-- error: logic: `List.append` is already declared Exp.Meta.Tier.derive; a tier is not changed silently (D20) -/
#guard_msgs in attribute [logic rigid] List.append

-- No declaration yet.
/-- info: List.length: no tier declared -/
#guard_msgs in #logic_tier List.length

-- A failed lift records no tier (`List.length` failed in X4).

/-! ## What an automatic tier 1 default would meet (Q11) -/

-- Well-founded recursion: there is no structural pre-definition, only the compiled value.
def log2 (n : Nat) : Nat := if n < 2 then 0 else log2 (n / 2) + 1
/-- error: lift: `log2` uses well-founded recursion; tier 1 needs structural recursion (D20: use `attribute [logic rigid] log2`) -/
#guard_msgs in attribute [logic] log2

-- Arithmetic through instances: no lift for `HDiv.hDiv`.
/-- error: lift: no lift for `HDiv.hDiv` (use `attribute [logic] HDiv.hDiv`, or tier 2 when it exists) -/
#guard_msgs in attribute [logic] Nat.lcm

-- Neither failure records a tier.
/-- info: log2: no tier declared -/
#guard_msgs in #logic_tier log2
