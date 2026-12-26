import Cleap.Bridge.WitnessLaw

/-!
# Cleap.Bridge.M50Core: proposed numbers in binary (step M50A)

doc/reports/REPORT-M50.md, section 6; doc/trace/M50A.md. The part of step M50 that the finders of steps M6 and M7 use: the numbers of an environment, and a term's result
at proposed numbers, computed by the kernel in binary. `M6Member.reachBin_eq` and `M7Any.valueBin_eq` say that it is the check in successors.

* `Nums`: the numbers of a context, one for each variable. `Reads ρ ns`: they are what the environment holds. `read`: the numbers of any environment.
* `numberAt?`: the check of step M7 (`valueAt?`) over `Nums`.
-/

namespace Cleap.Bridge.M50Numbers

open Cleap.Source (Ctx Ty Tm Var Val Env linVal)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.SumFibre (afterLead sumView?)
open Cleap.Bridge.WitnessLaw (sumVal)

/-! ## Numbers in place of values -/

/-- The number of each variable, or none where its value isn't a number. -/
inductive Nums : Ctx → Type where
  | nil : Nums []
  | cons {Γ : Ctx} {a : Ty} : Option Nat → Nums Γ → Nums (a :: Γ)

def Nums.get : {Γ : Ctx} → {a : Ty} → Nums Γ → Var Γ a → Option Nat
  | _, _, .cons n _, .here => n
  | _, _, .cons _ ns, .there x => ns.get x

/-- **The numbers are those of the environment.** -/
def Reads {Γ : Ctx} (ρ : Env Γ) (ns : Nums Γ) : Prop := ∀ {a : Ty} (x : Var Γ a), (ρ.get x).num? = ns.get x

theorem Reads.nil : Reads .nil .nil := fun x => nomatch x

theorem Reads.cons {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} (h : Reads ρ ns) {a : Ty} {v : Val a} {n : Option Nat} (hv : v.num? = n) :
    Reads (.cons v ρ) (.cons n ns)
  | _, .here => hv
  | _, .there x => h x

/-- **An input that is given as a number needs no counting.** -/
theorem Reads.number {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} (h : Reads ρ ns) (u : Nat) : Reads (.cons (.ofNat u) ρ) (.cons (some u) ns) :=
  h.cons (PairSound.num?_ofNat u)

/-- The numbers of any environment. This counts its successors, once for each variable. -/
def read : {Γ : Ctx} → Env Γ → Nums Γ
  | _, .nil => .nil
  | _, .cons v ρ => .cons v.num? (read ρ)

theorem reads_read : {Γ : Ctx} → (ρ : Env Γ) → Reads ρ (read ρ)
  | _, .nil => Reads.nil
  | _, .cons _ ρ => Reads.cons (reads_read ρ) rfl

/-! ## The check -/

/-- The sum of an atom. -/
def linNum {Γ : Ctx} (ns : Nums Γ) : List (Int × Var Γ .nat) → Option Int
  | [] => some 0
  | (c, x) :: ts => match ns.get x, linNum ns ts with
    | some n, some s => some (c * n + s)
    | _, _ => none

def atomHolds {Γ : Ctx} (ns : Nums Γ) (g : Atom Γ) : Bool :=
  match linNum ns g.ts with
  | some s => g.rel.test (s + g.k)
  | none => false

/-- A sum's number. -/
def sumNum {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat) : Option Nat :=
  match sumView? e with
  | some d => (linNum ns d.ts).map fun s : Int => (s + d.k).toNat
  | none => none

/-- **The result at proposed numbers**, outermost binder first, as a number. The term is the original one. -/
def numberAt? : (us : List Nat) → {Γ : Ctx} → Nums Γ → Tm Γ .nat → Option Nat
  | [], _, ns, e => if (leadAtoms e).all (atomHolds ns) then sumNum ns (afterLead e) else none
  | u :: us, _, ns, .let_ (a := .nat) .free body => numberAt? us (.cons (some u) ns) body
  | _ :: _, _, _, _ => none

/-! ## What it reads is what the environment holds -/

section Same

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ}

theorem linVal_eq (h : Reads ρ ns) : ∀ ts, linVal ρ ts = linNum ns ts
  | [] => rfl
  | (c, x) :: ts => by
    unfold linVal linNum
    rw [h x, linVal_eq h ts]
    cases ns.get x <;> cases linNum ns ts <;> rfl

theorem sumVal_eq (h : Reads ρ ns) (e : Tm Γ .nat) : sumVal ρ e = (sumNum ns e).map Val.ofNat := by
  simp only [sumVal, sumNum]
  cases sumView? e with
  | none => rfl
  | some d =>
    simp only [linVal_eq h, Option.map_map]
    rfl

end Same

theorem ofNat_eq_iff {m : Nat} {v : Val .nat} : Val.ofNat m = v ↔ v.num? = some m :=
  ⟨fun h => h ▸ PairSound.num?_ofNat m, fun h => (PairSound.eq_ofNat_of_num? h).symm⟩

end Cleap.Bridge.M50Numbers
