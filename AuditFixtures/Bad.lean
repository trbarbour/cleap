/-
Fixtures for scripts/test-checks.sh: each declaration violates exactly the
audit rule named in its comment. Not part of the default build.
-/
namespace AuditFixtures.Bad

-- R7: sorryAx
theorem usesSorry : 1 = 2 := sorry

-- R7: Lean.ofReduceBool
theorem usesNativeDecide : 10 < 20 := by native_decide

-- R2/R3: partial def compiles to an opaque with implemented_by
partial def loops (n : Nat) : Nat := loops (n + 1)

-- R1
unsafe def unsafeDef : Nat := 0

-- R3
def implNat (n : Nat) : Nat := n
@[implemented_by implNat] def implemented (n : Nat) : Nat := n

-- R4
@[extern "kicslean_fixture_fn"] opaque externFn : Nat → Nat

-- R5 (and R7 for its users)
axiom myAxiom : False

-- R6: well-founded recursion
def wf (n : Nat) : Nat := if h : n = 0 then 0 else wf (n / 2)
termination_by n
decreasing_by omega

-- R6: partial_fixpoint
def pfix (n : Nat) : Option Nat := pfix (n + 1)
partial_fixpoint

end AuditFixtures.Bad
