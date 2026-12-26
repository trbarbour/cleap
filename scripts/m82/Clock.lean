import Compare

/-! `#logic_neg_show` with step M47's clock, and nothing beside it (step M82). Private to this directory. -/

open Lean Elab Command

/-- A tree of cases, or else the message's words before the first colon. -/
def kind (text : String) : String :=
  if (text.splitOn "every case is refuted").length > 1 then "tree" else (text.splitOn ":").head!

/-- `m82_client REPEAT KEY ANSWER`: a line with the key, what came of it, microseconds for all, for reading, for what follows and in it for the kernel, the number of
checks, the message as a hash, and which kind of reply it is. -/
syntax "m82_client " num str term : command
@[command_elab commandM82_client___] unsafe def elabM82 : CommandElab := fun stx => do
  let (how, text, times) ← M47.runArm .today ⟨stx[3]⟩
  IO.println s!"RUN\t{stx[1].toNat}\t{M47.line (stx[2].isStrLit?).get! "today" how text times}\t{kind text}"
