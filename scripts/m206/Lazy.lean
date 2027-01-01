
/-!
# Step M206: a check that reads only the rows that a line asks for, against `#logic_neg_confirm`

`run.sh` puts this after step M203's `Pieces.lean` without its last two lines, so what is timed and compared is as there. `PROTOCOL.md` says what is measured. `M206_MODE` is `whole`, `wrong`, `parts`, `limits` or `depth`. `M206_WAYS` names the commands, separated by commas.
-/

namespace M206Runs

open M176Runs M203Runs

/-- `now` is the public command as it was from step M203A to step M206A, and `again` the same a second time: what differs from the first is scatter. `mixed` is the public command since step M206A. `before` is the command as it was until step M203A. -/
def commands : List (String × String) :=
  [("now", "#m203_one"), ("again", "#m203_one"), ("lazy", "#m206_lazy"), ("mixed", "#logic_neg_confirm"), ("before", "#m203_before")]

def checks : List (String × M159Confirm.Check) :=
  [("now", M19Confirm.treesChecked), ("lazy", M206Confirm.lazyCheck), ("mixed", M19Confirm.checked), ("before", M19Confirm.rowsChecked)]

/-- The least recursion depth at which the kernel accepts the check, by halving, up to 4,000. -/
def least (check : Name) (D : Expr) : MetaM Nat := do
  let e ← mkAppM check #[mkConst ``input, mkConst `asked.body, ← mkAppOptM ``Cleap.Source.Val.bot #[some (mkConst ``Ty.nat)], ← mkAppM ``M19Cert.Evidence.guards #[D]]
  let decl := .thmDecl { name := `M206Runs.at_, levelParams := [], type := ← mkEq e (mkConst ``Bool.true), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  let ok (n : Nat) : MetaM Bool := do return (← M132Fresh.checkHere (← getEnv) 0 n.toUSize decl none) matches .ok _
  let mut lo := 0
  let mut hi := 4000
  unless ← ok hi do throwError "deeper than {hi}"
  while hi - lo > 1 do
    let m := (hi + lo) / 2
    if ← ok m then hi := m else lo := m
  return hi

elab "#m206_measured" : command => do
  let mode := (← IO.getEnv "M206_MODE").getD "none"
  if mode == "none" then return
  let xs ← (← IO.FS.lines (← env "M206_FILE")).mapM fun s => ofExcept (Asked.read s)
  let runs := (← env "M206_RUNS").toNat!
  let h ← IO.FS.Handle.mk (← env "M206_OUT") .write
  let ways := ((← IO.getEnv "M206_WAYS").getD "now,again,lazy,before").splitOn ","
  let commands := commands.filter (ways.contains ·.1)
  let checks := checks.filter (ways.contains ·.1)
  let three := commands.filter (·.1 != "again")
  for x in xs do
    let s ← get
    withScope (fun s => { s with opts := unlimited s.opts }) do declare x
    let put := out h x
    let n := x.D.lines.length
    match mode with
    | "whole" => rounds put x "whole" x.D true runs commands
    | "wrong" =>
      for (what, i) in [("first", 0), ("middle", n / 2), ("last", n - 1)] do rounds put x s!"{what} line wrong" (raised i x.D) false runs commands
    | "parts" => parts put x runs checks
    | "limits" => for (way, cmd) in three do
        let (said, us) ← command cmd (← parse s!"{cmd} asked.ans by {withZeros x.D} as t")
        h.putStrLn s!"{x.name}\t{n}\t{way}\t{us}\t{answer said}"
    | "depth" => withScope (fun s => { s with opts := unlimited s.opts }) do
        elabCommand (← parse s!"noncomputable def asked.D : Cleap.Bridge.M23Round.Derivation := {derivation toString x.D}")
        for (way, how) in [("now", ``M203Fast.okFast), ("lazy", ``M206Every.okLazy), ("mixed", ``M206Lazy.okMixed), ("before", ``M166Rows.okRows)].filter (ways.contains ·.1) do
          put "depth" way 0 (← liftTermElabM (least how (mkConst `asked.D)))
    | _ => throwError "no such mode: {mode}"
    set s
    h.flush

end M206Runs

open M206Runs
#m206_measured
