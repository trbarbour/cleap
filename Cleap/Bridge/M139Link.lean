import Cleap.Bridge.M107Read

/-!
# Cleap.Bridge.M139Link: the kernel's proof of a reason, without counting a public number (steps M139, M139A)

doc/reports/REPORT-M139.md, REPORT-M139A.md. A reason for a refusal is read from `M107Read.refusalAt`, which is computed from the numbers. Here the kernel gets a proof that **the command's own refusal is that reason**: `rfl` for `refusalAt`, and a theorem
that links the two. `#logic_neg_confirm` asks for it when its check stopped at a limit, since then nothing else speaks against the evidence.
-/

open Cleap.Source
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M107Read (Reads About refusalAt)

namespace Cleap.Bridge.M139Link

/-! ## The link: the command's refusal, from the numbers -/

section
variable {Γ : Ctx} {t : Ty} {ρ : Env Γ} {ns : List Nat} {u : Val t} {n : Nat}

theorem reads_nil : Reads .nil [] := rfl

/-- A value that isn't written with `Val.ofNat`: the kernel computes its number. -/
theorem reads_cons (hn : u.num?.getD 0 = n) (h : Reads ρ ns) : Reads (.cons u ρ) (n :: ns) := ⟨hn, h⟩

variable {a : Ty} {e : Tm Γ a} {v : Val a} {m : Option Nat} {D : Derivation} {tbl : Table libXV.Root} {why : Refusal}

/-- **The command's own refusal, proved from the numbers**, for a request about every value. -/
theorem linkAny (h : Reads ρ ns) (hw : refusalAt tbl ns e D .guards = some why) : refusalAny? tbl ρ e (.guards D) = some why := (M107Read.refusalAny?_at h).trans hw

/-- The same about one value, with evidence about the guards. -/
theorem linkGuards (h : Reads ρ ns) (hw : refusalAt tbl ns e D .guards = some why) : refusal? tbl ρ e v (.guards D) = some why := (M107Read.refusal?_at h).trans hw

/-- The same with the value's equation. -/
theorem linkValue (h : Reads ρ ns) (hv : v.num? = m) (hw : refusalAt tbl ns e D (.value m) = some why) : refusal? tbl ρ e v (.value D) = some why :=
  (M107Read.refusal?_valueAt h hv).trans hw

end

open Lean Meta
open Cleap.Bridge.NegTableGen (readDepth)

/-! A reason as a term, for the statement that the kernel checks. -/

deriving instance ToExpr for AbsCases.RootX
deriving instance ToExpr for ValRule.ValRoot
/-- A rule of the command's library as a term. -/
instance : ToExpr libXV.Root where
  toExpr
    | .inl x => mkApp3 (mkConst ``Sum.inl [0, 0]) (mkConst ``AbsCases.RootX) (mkConst ``ValRule.ValRoot) (toExpr (α := AbsCases.RootX) x)
    | .inr x => mkApp3 (mkConst ``Sum.inr [0, 0]) (mkConst ``AbsCases.RootX) (mkConst ``ValRule.ValRoot) (toExpr (α := ValRule.ValRoot) x)
  toTypeExpr := mkApp2 (mkConst ``Sum [0, 0]) (mkConst ``AbsCases.RootX) (mkConst ``ValRule.ValRoot)
deriving instance ToExpr for M23Round.Why
deriving instance ToExpr for M23Round.Refused
deriving instance ToExpr for M15Sum.Refusal
deriving instance ToExpr for M19Cert.Refusal

/-- A proof of `Reads ρ ns`. A value written with `Val.ofNat` isn't counted. Nothing if the environment isn't built from its parts. -/
def readsProof : List Nat → Expr → MetaM (Option Expr)
  | [], ρ => do
    unless (← withTransparency .all (whnf ρ)).isAppOfArity ``Env.nil 0 do return none
    return some (mkConst ``reads_nil)
  | n :: ns, ρ => do
    let ρ ← withTransparency .all (whnf ρ)
    unless ρ.isAppOfArity ``Env.cons 4 do return none
    let some h ← readsProof ns ρ.appArg! | return none
    let args := ρ.getAppArgs
    if (← M107Read.numeral? readDepth args[2]!).isSome then
      return some (mkApp5 (mkConst ``M107Read.Reads.numeral) args[0]! args[3]! (toExpr ns) (mkNatLit n) h)
    let hn ← mkEqRefl (mkNatLit n)
    return some (mkAppN (mkConst ``reads_cons) #[args[0]!, args[1]!, args[3]!, toExpr ns, args[2]!, mkNatLit n, hn, h])

/-- **A proof of `whole = some why` that counts no public number**, for the kernel to check. `whole` is the command's own refusal at `w`. Nothing for evidence that isn't a derivation, and where a number can't be read. -/
def linkedProof (tbl ρ body : Expr) (v? : Option Expr) (w : Expr) (why : Refusal) : MetaM (Option Expr) := do
  let w ← withTransparency .all (whnf w)
  -- Which link there is comes first: without one the environment isn't read, since that can stop.
  let guards := w.isAppOfArity ``Evidence.guards 1
  unless guards || (v?.isSome && w.isAppOfArity ``Evidence.value 1) do return none
  let D := w.appArg!
  let some ns ← M107Read.readNums readDepth ρ | return none
  let some h ← readsProof ns ρ | return none
  let hw ← mkEqRefl (← mkAppM ``Option.some #[toExpr why])
  let whole (thm : Name) (value? : Option Expr) (extra : Array Expr) : MetaM Expr := do
    let args := (← whnf (← inferType ρ)).getAppArgs
    let ty ← whnf (← inferType body)
    return mkAppN (mkConst thm) (#[args[0]!, ρ, toExpr ns, ty.getAppArgs[1]!, body] ++ value?.toArray ++ extra)
  match v?, guards with
  | none, _ => return some (← whole ``linkAny none #[D, tbl, toExpr why, h, hw])
  | some v, true => return some (← whole ``linkGuards (some v) #[D, tbl, toExpr why, h, hw])
  | some v, false =>
    let some m ← M107Read.readNum v | return none
    let hv ← match ← M107Read.numeral? readDepth v, m with
      | some _, some n => pure (mkApp (mkConst ``PairSound.num?_ofNat) (mkNatLit n))
      | _, _ => mkEqRefl (toExpr m)
    return some (← whole ``linkValue (some v) #[toExpr m, D, tbl, toExpr why, h, hv, hw])

end Cleap.Bridge.M139Link
