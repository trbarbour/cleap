import Lean

/-!
# Cleap.Meta.Messages: the short and the long message mode (step U1.3)

doc/TASK-U1.md V3. The commands a user reads first (`#logic_pair_source`, `#logic_derive_claims`,
`#logic_graph`, `#logic_graph_sound`, `#logic_graph_covers`) report in a **short** mode by default:
the public binders with their types and order, the observation, the claims emitted with the schedule
assumptions each took, and the claims that are missing with the reason, without the names of internal
lemmas. `set_option cleap.messages.long true` restores the long report, which names every lemma, rule
and declaration as before step U1. A message is a report: no theorem mentions it.
-/

register_option cleap.messages.long : Bool := {
  defValue := false
  descr := "the CLeaP commands report in the long mode (internal lemma names, every declaration added)"
}

namespace Cleap.Meta.Messages

open Lean

/-- Whether the commands report in the long mode (`set_option cleap.messages.long true`). -/
def long {m : Type → Type} [Monad m] [MonadOptions m] : m Bool :=
  return cleap.messages.long.get (← getOptions)

end Cleap.Meta.Messages
