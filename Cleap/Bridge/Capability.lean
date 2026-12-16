import Cleap.Bridge.Statement
import Cleap.Bridge.ExtractTests
import Cleap.Meta.Capability

/-!
# Cleap.Bridge.Capability: the capability `source` of step S2's queries (steps E1, S3)

doc/TASK-E1.md, E1.0 (K1, K2); doc/TASK-S3.md, S3.0 (G1, G2, G4). The statement
(`Cleap.Bridge.SourceLevel`) is in `Cleap.Bridge.Statement`. This module gives `Bit` its
faithful encoding (C1) and registers S2's paired theorems, restated about `source% q` (C4), so
`#logic_capabilities` reports them.
-/

namespace Cleap.Bridge

open Cleap.Source (Obs Val Ty Tm Total)

/-! ## `Bit` as `bit` (step S3, G2) -/


instance : Faithful Bit .bit where
  enc := enc
  injective := enc_injective
  onto h := let ⟨b, hb⟩ := total_enc h; ⟨b, hb.symm⟩
  total b := by cases b <;> constructor
  ctors := (Bit.zero, Bit.one)
  preserves := ⟨rfl, rfl⟩

/-- The registered encoding of `Bit` is S2's `enc`. -/
theorem faithful_bit_enc : (Faithful.enc : Bit → Val .bit) = enc := rfl

/-! ## G4: the queries of step S2 keep `source`

Each statement is the fixed one (G1): the term the reader extracts, `source% q`, and the
registered encoding. S2's paired theorems are about S1's hand-written trees; the extraction
equalities `x1_*` (`Cleap.Bridge.ExtractTests`) carry them over. -/

open ExtractTests in
@[logic_capability e1b source]
theorem e1b_source : SourceLevel (source% e1b) Faithful.enc e1b.L := x1_e1b ▸ p1

open ExtractTests in
@[logic_capability e1p source]
theorem e1p_source : SourceLevel (source% e1p) Faithful.enc e1p.L := x1_e1p ▸ p1p

open ExtractTests in
@[logic_capability e2b source]
theorem e2b_source : SourceLevel (source% e2b) Faithful.enc e2b.L := x1_e2b ▸ p2

open ExtractTests in
@[logic_capability e3 source]
theorem e3_source : SourceLevel (source% e3) Faithful.enc (ofConst e3.L) := x1_e3 ▸ p3

open ExtractTests in
@[logic_capability e5 source]
theorem e5_source : SourceLevel (source% e5) Faithful.enc (ofConst e5.L) := x1_e5 ▸ p4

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
