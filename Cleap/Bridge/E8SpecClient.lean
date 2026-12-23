import Cleap.Bridge.E8SpecProviders

/-!
# Step E8.5: the minimal client of the fixture specialisation (T5 of doc/TASK-E8.md)

Imports the providers' module and nothing else. Instance resolution, here, chooses the provider of
`clientRight` and `clientRightD`; `clientWrong` selects the other provider, as a client written
against the general instance would.
-/

namespace Cleap.Bridge.E8Spec

/-- Resolution's choice at the special head: `special`. -/
@[instance_reducible] def clientRight : E8C (List Nat) := inferInstance

/-- The other provider, selected. -/
@[instance_reducible] def clientWrong : E8C (List Nat) := general

/-- Resolution's choice at the special head of the agreeing pair: `specialD`. -/
@[instance_reducible] def clientRightD : E8D (List Nat) := inferInstance

end Cleap.Bridge.E8Spec
