import Cleap.Bridge.B6View

/-!
# Cleap.Bridge.B6ViewFacts: the converse and definedness, registered downstream (O5 of step B6)

doc/TASK-B6.md, O5. The two facts that `Cleap/Bridge/B6View.lean` proves and leaves unregistered
are registered here, in another module, so that `Cleap/Bridge/B6ViewAfter.lean` sees them only
through an import.
-/

namespace Cleap.Bridge.B6View

attribute [logic_view oneB6] oneB6_lossless oneB6_defined

end Cleap.Bridge.B6View
