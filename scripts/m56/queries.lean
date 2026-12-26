import Cleap.Bridge.M56Scale

/-! Step M56: the guards of every query of this tree that has a graph, as `name, rows, rows that a division changes`, one a line. The kernel works both numbers out, with 0 for
each public number, which only changes constants. A constant that isn't read is reported. `run.sh` uses it, after `lake build`. -/

open Lean

/-- A number in the kernel's normal form. -/
partial def number (env : Environment) (e : Expr) : Except Kernel.Exception (Option Nat) := do
  let e ← Kernel.whnf env {} e
  match e with
  | .lit (.natVal n) => return some n
  | _ =>
    if e.isConstOf ``Nat.zero then return some 0
    if e.isAppOfArity ``Nat.succ 1 then return (← number env e.appArg!).map (· + 1)
    return none

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Cleap.Bridge.AuditAllImports }, { module := `CleapTests }, { module := `Cleap.Bridge.M56Scale }] {}
  let mut out := #[]
  for (n, c) in env.constants.map₁.toList do
    let .str _ "body" := n | continue
    unless c.type.isAppOfArity ``Cleap.Source.Tm 2 do continue
    let zeros := .lam `i (.const ``Nat []) (mkApp (.const ``Int.ofNat []) (mkRawNatLit 0)) .default
    let s := mkAppN (.const ``Cleap.Bridge.LeastPoint.system []) (#[zeros, mkRawNatLit 0] ++ c.type.getAppArgs ++ #[.const n []])
    let con := .const ``Cleap.Bridge.LeastPoint.Con []
    let part (f : Name) := mkApp3 (.const f [.zero, .zero]) (.const ``Nat []) (.app (.const ``List [.zero]) con) s
    let rows := mkApp2 (.const ``List.length [.zero]) con (part ``Prod.snd)
    let changed := mkApp2 (.const ``Cleap.Bridge.M56Scale.changes []) (part ``Prod.fst) (part ``Prod.snd)
    let read (e : Expr) : String := match number env e with
      | .ok (some k) => toString k
      | _ => "-"
    out := out.push s!"{n}\t{read rows}\t{read changed}"
  IO.println ("\n".intercalate (out.qsort (· < ·)).toList)
