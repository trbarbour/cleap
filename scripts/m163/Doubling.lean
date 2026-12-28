import Shared

/-!
# Step M163: sums that are doubled again and again, put to both readers

`m163_doubling k`: `k` doublings and a guard on the last name. Each reader is asked as the command asks it (`read?`), and its rows are put to the kernel. One of Lean's limits is an outcome.
-/

namespace M163.Doubling

open Lean Meta Elab Command
open Cleap.Source (Ctx Ty Tm Var Rel)
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind
open M143 (asCommand line fresh orLimit)

/-- With the input `lo` and the unknown `a`: `lo ≤ a`, a name for `a + a`, one for twice that, …, `last ≤ 10 ^ 90`, and the result `last + 1`. A closed term without definitions, as `#logic_graph` would write it. -/
def term (k : Nat) : MetaM Expr := do
  let ty := mkConst ``Ty
  let nat := mkConst ``Ty.nat
  let cons (g : Expr) := mkApp3 (mkConst ``List.cons [0]) ty nat g
  -- `gs[i]` has `i + 1` variables.
  let gs := (Array.range (k + 1)).foldl (fun (gs : Array Expr) _ => gs.push (cons gs.back!)) #[cons (mkApp (mkConst ``List.nil [0]) ty)]
  let here (g : Expr) := mkApp2 (mkConst ``Var.here) g.appArg! nat
  let var (g : Expr) := mkApp3 (mkConst ``Tm.var) g nat (here g)
  let atMost (g : Expr) (c : Int) (xs : List (Int × Expr)) : MetaM Expr := do
    let vars := mkApp2 (mkConst ``Var) g nat
    let ts ← mkListLit (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Int) vars) (xs.map fun (c, x) => mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Int) vars (toExpr c) x)
    return mkApp4 (mkConst ``Tm.atom) g (mkConst ``Rel.le) ts (toExpr c)
  let last := gs[k + 1]!
  let mut e ← mkAppM ``Tm.guard #[← atMost last (-10 ^ 90) [(1, here last)], ← mkAppM ``Tm.succ #[var last]]
  for i in [0:k] do
    let g := gs[k - i]!
    e ← mkAppM ``Tm.let_ #[← mkAppM ``Tm.recNat #[var g, var g, ← mkAppM ``Tm.succ #[var (cons (cons g))]], e]
  let g := gs[1]!
  let lo := mkApp4 (mkConst ``Var.there) gs[0]! nat nat (here gs[0]!)
  mkAppM ``Tm.let_ #[mkApp2 (mkConst ``Tm.free) gs[0]! nat, ← mkAppM ``Tm.guard #[← atMost g 0 [(1, lo), (-1, here g)], e]]

/-- `x` with its time and kilo-heartbeats. -/
def clocked {α : Type} (x : MetaM α) : MetaM (α × List Nat) := do
  let (t, h) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let r ← x
  return (r, [((← IO.monoNanosNow) - t) / 1000, ((← IO.getNumHeartbeats) - h) / 1000])

elab "m163_doubling " k:num : command => asCommand do
  let e ← term k.getNat
  check e
  let ns := mkApp4 (mkConst ``M50Numbers.Nums.cons) (mkApp (mkConst ``List.nil [0]) (mkConst ``Ty)) (mkConst ``Ty.nat) (← mkAppM ``Option.some #[mkRawNatLit 3]) (mkConst ``M50Numbers.Nums.nil)
  let right : Nat × List Con := (1, [⟨1, [-1], 3⟩, ⟨2, [2 ^ k.getNat], -10 ^ 90⟩])
  -- Step M154's reader writes every sum out, so beyond a few doublings it would take all memory.
  let old := if k.getNat ≤ 16 then [("any", ``M154Any.anyRows)] else []
  for (way, reader) in old ++ [("plan", ``M163Any.anyRows)] do
    let rows ← mkAppM reader #[ns, e]
    let (got, read) ← clocked (orLimit (fresh 1 (read? (Option (Nat × List Con)) rows)))
    let read' := match got with
      | .ok r => if r = some (some right) then "right" else "wrong"
      | .error w => w
    let (got, kernel) ← clocked (orLimit (fresh 1 do confirms? { statement := ← mkEq (← mkDecide (← mkEq rows (toExpr (some right)))) (mkConst ``true), proof := ← mkEqRefl (mkConst ``true) }))
    let kernel' := match got with
      | .ok none => "accepted"
      | .ok (some w) => reprStr w
      | .error w => w
    line "DOUBLED" [("k", toJson k.getNat), ("way", way), ("read", read'), ("read cost", toJson read), ("kernel", kernel'), ("kernel cost", toJson kernel)]

end M163.Doubling
