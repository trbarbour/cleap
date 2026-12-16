import Cleap.Bridge.Paired
import Cleap.Meta.Capability

/-!
# Cleap.Bridge.Capability: the capability `source` (step E1, E1.0; K1, K2)

doc/TASK-E1.md. The fixed statement of source-level correspondence: the source term `e`
observes exactly the decoded answers of the program `P` (S2's V3). It lives in the bridge
because it mentions the source semantics, which the runtime does not import.

S2's paired theorems are registered as proofs of it, so `#logic_capabilities` reports them.
-/

namespace Cleap.Bridge

open Cleap.Source (Obs Val Ty Tm)

/-- **Capability `source`.** `e` observes exactly the decoded answers of `P`. -/
def SourceLevel {α β : Type} [KicsLean.Semantics α β] {a : Ty} (e : Tm [] a) (enc : β → Val a)
    (P : KicsLean.Program α) : Prop :=
  ∀ b, Obs e (enc b) ↔ KicsLean.answers P b

@[logic_capability e1b source]
theorem e1b_source : SourceLevel Source.Examples.e1b enc e1b.L := p1

@[logic_capability e1p source]
theorem e1p_source : SourceLevel SourceTrees.e1p enc e1p.L := p1p

@[logic_capability e2b source]
theorem e2b_source : SourceLevel Source.Examples.e2b enc e2b.L := p2

@[logic_capability e3 source]
theorem e3_source : SourceLevel Source.Examples.e3 enc (ofConst e3.L) := p3

@[logic_capability e5 source]
theorem e5_source : SourceLevel SourceTrees.e5m enc (ofConst e5.L) := p4

-- `iterates` is proved since E1.1 (T2): before it, a definition with nested match sites got
-- evidence for its innermost site only. `good` is generated since E1.3, so exactness follows,
-- with every capability of S2's sharing query proved.
/-- info: Cleap.Bridge.e1b: iterates proved, good proved, exact proved, source proved -/
#guard_msgs in #logic_outcomes e1b

-- T2: the bundle of S2's sharing query exists, and the search exhausts.
#guard (e1b.R.search 4).flags.exhaustive

-- `e1p` shares through a pair, and `Prod.L` is not connected to the runtime (sort-safe
-- products are R2's; their monotonicity is not in E1's scope), so its match site has no
-- evidence, and the reason now reaches the caller.
/-- info: Cleap.Bridge.e1p.L has no evidence: it calls `Cleap.Bridge.e1p.M1.L`, which has no evidence -/
#guard_msgs in #logic_evidence e1p.L
/-- info: Cleap.Bridge.e1p.M1.L has no evidence: type `Prod.L Cleap.Bridge.Bit.L Cleap.Bridge.Bit.L` is not connected to the runtime -/
#guard_msgs in #logic_evidence e1p.M1.L

/-- info: Cleap.Bridge.e3: iterates unsupported, good unsupported, exact unsupported, source proved -/
#guard_msgs in #logic_outcomes e3

end Cleap.Bridge
