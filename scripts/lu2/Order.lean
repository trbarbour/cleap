import Lean

/-! # The options of step LU2 (`PROTOCOL.md`) -/

register_option lu2.order : String := {
  defValue := "today"
  descr := "step LU2: `today`, `first` or `capped`"
}

/-- Writes who answered, and the microseconds of the finder's stages. -/
register_option lu2.stages : Bool := {
  defValue := false
  descr := "step LU2: write the stages"
}
