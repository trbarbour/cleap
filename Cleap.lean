import Cleap.Meta.Surface
import Cleap.Meta.Audit
import Cleap.Meta.Capability
import Cleap.Meta.CountGate
import Cleap.Std.Prod
import Cleap.Std.ProdJoint
import Cleap.Std.ProdStep
import Cleap.Std.ProdModel

/-!
# Cleap: the generator, first version (doc/TASK-3y.md)

Logic programming for Lean 4 through the KiCS2 transformation (doc/DESIGN.md). Importing this
module gives the surface: `@[logic] def`, `attribute [logic_narrowing]` and
`attribute [logic_rigid]`, `#logic_tier`, and `deriving Lifted`.

Modules (the split REPORT-3x section 5 recommends):

* `Cleap.Prelude`, `Cleap.Placeholders`: what generated code and skeletons refer to;
* `Cleap.Meta.Ext`: environment extensions and the `logic` attribute syntax;
* `Cleap.Meta.Shape`: the one place that names the extra constructors;
* `Cleap.Meta.Types`: `deriving Lifted`;
* `Cleap.Meta.Connect`: connecting generated types to the verified runtime (TASK-3i J1);
* `Cleap.Meta.Evidence`, `Cleap.PreludeProofs`: generated monotonicity proofs and `Refining` bundles (TASK-3i J2, J7);
* `Cleap.Meta.CaseTree`, `Cleap.Meta.Plan`, `Cleap.Meta.Lift`: lifting functions;
* `Cleap.Meta.Names`: name resolution through stubs;
* `Cleap.Meta.Surface`: `@[logic] def`, the tiers;
* `Cleap.Meta.Audit`: generated code is structural and axiom-free;
* `Cleap.Meta.CountGate`: the count gate on the source (`count_gate`, `#count_gate`, step C2c);
* `Cleap.Std.Prod`: the one owner of the product lift `Prod.L` and its typing table (step P2.1),
  order and bound (step P3).
* `Cleap.Std.ProdJoint`: what an instance of a pair is, on hand-built products (step P3.4).
* `Cleap.Std.ProdStep`, `Cleap.Std.ProdModel`: a pair's obligations of `Completes`, as theorems
  beside the class: one step of simulation and the common model (step P4).
* `Cleap.Std.ProdInst` (step P5) is **not** imported here: the product owner's instances on the
  split interface (`Semantics`, `TermTyping`, `Simulates`, `Agrees`). With them in scope a
  pair-valued `@[logic] def` gets typing, and the generator's attempt at its conservation
  theorem, meant to fail quietly, escapes as an error because it elaborates asynchronously
  (`REPORT-P5.md` F5); until that is fixed, a client imports the module.

The tests are in `Cleap/Tests/`; `lake build` builds them through `CleapTests`.
-/
