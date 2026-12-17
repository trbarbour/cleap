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

Each statement is the fixed one (G1): the generated context `q.ctx`, the term the reader
extracts, `source% q`, and the registered encoding. S2's paired theorems are about S1's
hand-written trees and raw answers; the extraction equalities `x1_*` (`Cleap.Bridge.ExtractTests`)
carry them over, and since these queries have no data roots (only choices), every valuation is
well-typed and the well-typed answers are the raw ones (`KicsLean.answers_iff_raw_of_noData`, step N2). -/

/-- A generated context (`X.ctx`, `X.ctxR`) has no data root. -/
macro "noData_tac" c:ident r:ident : tactic => `(tactic| (
  intro p s h
  simp only [$c:ident, $r:ident] at h
  repeat (first | (split at h) | cases h)))

theorem e1b_noData : ∀ p s, e1b.ctx p ≠ some (.data s) := by noData_tac e1b.ctx e1b.ctxR

open ExtractTests in
@[logic_capability e1b source]
theorem e1b_source : SourceLevel e1b.ctx (source% e1b) Faithful.enc e1b.L :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e1b_noData _) (x1_e1b ▸ p1)

theorem e1p_noData : ∀ p s, e1p.ctx p ≠ some (.data s) := by noData_tac e1p.ctx e1p.ctxR

/-- `e1p`'s well-typed pairing. True, but not registered as `source`: `e1p` matches on a pair, so it
has no typing evidence (D39; Tim's decision of 17 December demotes it to `sourceRaw`). -/
theorem e1p_source : SourceLevel e1p.ctx (source% e1p) Faithful.enc e1p.L :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e1p_noData _) (ExtractTests.x1_e1p ▸ p1p)

open ExtractTests in
/-- `e1p` holds the raw claim `sourceRaw`. -/
@[logic_capability e1p sourceRaw]
theorem e1p_sourceRaw : SourceLevelRaw (source% e1p) Faithful.enc e1p.L := x1_e1p ▸ p1p

theorem e2b_noData : ∀ p s, e2b.ctx p ≠ some (.data s) := by noData_tac e2b.ctx e2b.ctxR

open ExtractTests in
@[logic_capability e2b source]
theorem e2b_source : SourceLevel e2b.ctx (source% e2b) Faithful.enc e2b.L :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e2b_noData _) (x1_e2b ▸ p2)

theorem e3_noData : ∀ p s, e3.ctx p ≠ some (.data s) := by noData_tac e3.ctx e3.ctxR

open ExtractTests in
@[logic_capability e3 source]
theorem e3_source : SourceLevel e3.ctx (source% e3) Faithful.enc (ofConst e3.L) :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e3_noData _) (x1_e3 ▸ p3)

theorem e5_noData : ∀ p s, e5.ctx p ≠ some (.data s) := by noData_tac e5.ctx e5.ctxR

/-- `e5`'s well-typed pairing; not registered as `source`, as `e1p_source`. -/
theorem e5_source : SourceLevel e5.ctx (source% e5) Faithful.enc (ofConst e5.L) :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e5_noData _) (ExtractTests.x1_e5 ▸ p4)

open ExtractTests in
/-- `e5` holds the raw claim `sourceRaw`. -/
@[logic_capability e5 sourceRaw]
theorem e5_sourceRaw : SourceLevelRaw (source% e5) Faithful.enc (ofConst e5.L) := x1_e5 ▸ p4

-- D39: registering `source` without typing evidence is refused, naming the reason.
/--
error: logic: `Cleap.Bridge.e5` has no typing evidence `Cleap.Bridge.e5.typed` (D39: `source` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.e5`: it calls `M1.L`, which is not typed: typing: scrutinee type `Prod.L Cleap.Bridge.Bit.L Cleap.Bridge.Bit.L` has no typing lemmas); the raw claim is `sourceRaw`
-/
#guard_msgs in
attribute [logic_capability e5 source] e5_source

-- `iterates` is proved since E1.1 (T2): before it, a definition with nested match sites got
-- evidence for its innermost site only. `good` is generated since E1.3, so exactness follows,
-- with every capability of S2's sharing query proved.
/-- info: Cleap.Bridge.e1b: iterates proved, good proved, exact proved, source proved -/
#guard_msgs in #logic_outcomes e1b

-- T2: the bundle of S2's sharing query exists, and the search exhausts.
#guard (e1b.R.search 4).flags.exhaustive

-- `e1p` shares through a pair, and `Prod.L` is not connected to the runtime (type-safe
-- products are R2's; their monotonicity is not in E1's scope), so its match site has no
-- evidence, and the reason now reaches the caller.
/-- info: Cleap.Bridge.e1p.L has no evidence: it calls `Cleap.Bridge.e1p.M1.L`, which has no evidence -/
#guard_msgs in #logic_evidence e1p.L
/-- info: Cleap.Bridge.e1p.M1.L has no evidence: type `Prod.L Cleap.Bridge.Bit.L Cleap.Bridge.Bit.L` is not connected to the runtime -/
#guard_msgs in #logic_evidence e1p.M1.L

/-- info: Cleap.Bridge.e3: iterates unsupported, good unsupported, exact unsupported, source proved -/
#guard_msgs in #logic_outcomes e3


-- Typing (step N2d; D39): seven of the nine registered `source` queries have generated typing
-- evidence. `e1p` and `e5` match on a pair, and products have no typing (Q24), so they hold
-- `source` on no-data evidence only (doc/reports/REPORT-N2.md §9).
/-- info: e1b: typed: e1b.typed; conserving: e1b.wellTyped_iff_raw -/
#guard_msgs in #logic_typing e1b
/-- info: e2b: typed: e2b.typed; conserving: e2b.wellTyped_iff_raw -/
#guard_msgs in #logic_typing e2b
/-- info: e3: typed: e3.typed; conserving: e3.wellTyped_iff_raw -/
#guard_msgs in #logic_typing e3
/--
info: e1p: not typed: it calls `M1.L`, which is not typed: typing: scrutinee type `Prod.L Cleap.Bridge.Bit.L Cleap.Bridge.Bit.L` has no typing lemmas; not conserving: not typed
-/
#guard_msgs in #logic_typing e1p
/--
info: e5: not typed: it calls `M1.L`, which is not typed: typing: scrutinee type `Prod.L Cleap.Bridge.Bit.L Cleap.Bridge.Bit.L` has no typing lemmas; not conserving: not typed
-/
#guard_msgs in #logic_typing e5

end Cleap.Bridge
