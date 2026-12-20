-- BEGIN generated imports: `lake exe inventory --write` (integration step I4a)
-- END generated imports

/-!
# Cleap.Bridge.E5Fixtures: the registration fixtures, one module per generator (integration step I4a)

doc/CHECKS.md "Integration rules". A new registration fixture (step E5.1) goes in its own module
`Cleap/Bridge/E5Fixtures/<Generator>.lean`, not at the end of `Cleap/Bridge/E5Registration.lean`, so
two branches that each add a generator never edit the same file. This module imports them all; its
import block is generated (`lake exe inventory --write`), and `Cleap/Bridge/E9Tests.lean` imports it,
so `#registration_complete` sees every fixture. Each fixture module needs one sorted line in the
inventory (`Audit/Inventory.lean`). The fixtures written before I4a stay in `E5Registration.lean`
until they are split (step I4d).
-/
