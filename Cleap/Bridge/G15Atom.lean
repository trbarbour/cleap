import Cleap.Bridge.PairEnvAtomMixed
library_module bridge

/-!
# Cleap.Bridge.G15Atom: an atom over numbers, with no field of a pair in it (step G15.2)

doc/TASK-G15.md Y5, Y6. The joint route read an atom through the pair whose fields it projects. An atom on
number variables needs no pair: each operand is read in the environment of the bindings.

* `Operand`: what the program knows of a number variable: a numeral (`⟨none, k⟩`), or the unknown on an ID with
  `k` successors on it (`⟨some i, k⟩`). Constants, public inputs and private unknowns are the same case.
* `postedNums`: the terms the lifted program posts for the operands, in order, and what the constants add up to.
* `atom_reader_nums`: the source atom succeeds exactly when the posted atom is true. Its instance with no
  operand is a guard over no variable, which is evaluated.
-/

namespace Cleap.Bridge.G15Atom

open KicsLean
open Cleap.Source (Val Tm Derives Env Ctx Var Rel linVal)
open Cleap.Bridge.PairEnvAtom (relOf relHolds_relOf)

/-- What the program knows of a number variable: the ID of an unknown, if any, and the successors on it. -/
structure Operand where
  id : Option ID
  add : Nat

/-- The number an operand is, under a valuation. -/
def Operand.read (σ : Valuation) (o : Operand) : Option Nat :=
  match o.id with
  | none => some o.add
  | some i => (KicsLean.N.L.decode (σ i)).map (· + o.add)

/-- **The operands by position**: the one of the variable at de Bruijn position `i` is `l[i]`. A library
function, so a generated reader names a table (as `PairEnvAtomMixed.outerL`). -/
def operandL : {Γ : Ctx} → {a : Cleap.Source.Ty} → List (Option Operand) → Var Γ a → Option Operand
  | _, _, l, .here => l.headD none
  | _, _, l, .there v => operandL l.tail v

/-- **The key side**: the posted terms, in the operands' order, none merged or dropped, and the sum of the
operands' constants. -/
def postedNums {Γ : Ctx} (outer : Var Γ .nat → Option Operand) :
    List (Int × Var Γ .nat) → Option (List (ID × Int) × Int)
  | [] => some ([], 0)
  | (c, v) :: ops => match outer v, postedNums outer ops with
    | some ⟨none, k⟩, some (ts, s) => some (ts, c * k + s)
    | some ⟨some i, k⟩, some (ts, s) => some ((i, c) :: ts, c * k + s)
    | _, _ => none

/-- **The operand list**: the source sum is the runtime sum of the posted terms, and the constants. -/
theorem linVal_eq_postedNums {σ : Valuation} {Γ : Ctx} {outer : Var Γ .nat → Option Operand} {ρ : Env Γ}
    (ho : ∀ u o, outer u = some o → (ρ.get u).num? = o.read σ) :
    ∀ (ops : List (Int × Var Γ .nat)) {ts : List (ID × Int)} {s : Int},
      postedNums outer ops = some (ts, s) →
        linVal ρ ops = (LinAtom.sumRead (fun i => KicsLean.N.L.decode (σ i)) ts).map (· + s)
  | [], ts, s, h => by cases h; rfl
  | (c, v) :: ops, ts, s, h => by
    simp only [postedNums] at h
    split at h
    · rename_i k ts' s' hv ht
      cases h
      have hr := ho v _ hv
      simp only [linVal, hr, Operand.read, linVal_eq_postedNums ho ops ht]
      cases LinAtom.sumRead (fun i => KicsLean.N.L.decode (σ i)) ts with
      | none => rfl
      | some x => simp; omega
    · rename_i i k ts' s' hv ht
      cases h
      have hr := ho v _ hv
      simp only [linVal, LinAtom.sumRead, hr, Operand.read, linVal_eq_postedNums ho ops ht]
      cases KicsLean.N.L.decode (σ i) with
      | none => rfl
      | some y =>
        cases LinAtom.sumRead (fun i => KicsLean.N.L.decode (σ i)) ts' with
        | none => rfl
        | some x => simp [Int.mul_add]; omega
    · cases h

/-- **The reader of an atom over numbers** (Y5): the source atom succeeds exactly when the posted one is true,
whose terms are the unknown operands and whose constant takes in the known ones. No pair is mentioned: the
guard's truth does not depend on what else the query binds (Y6). -/
theorem atom_reader_nums {σ : Valuation} {Γ : Ctx} {outer : Var Γ .nat → Option Operand} {ρ : Env Γ}
    (ho : ∀ u o, outer u = some o → (ρ.get u).num? = o.read σ) (ops : List (Int × Var Γ .nat))
    {ts : List (ID × Int)} {s k d : Int} (hts : postedNums outer ops = some (ts, s)) (hk : k = s + d)
    (r : Rel) :
    (⟨ts, k, relOf r⟩ : LinAtom).truth σ = true ↔ Derives ρ (.atom r ops d) .one := by
  subst hk
  rw [Derives.atom_one_iff, linVal_eq_postedNums ho ops hts]
  simp only [LinAtom.truth, LinAtom.truthR]
  cases LinAtom.sumRead (fun i => KicsLean.N.L.decode (σ i)) ts with
  | none => simp
  | some x => simp [relHolds_relOf, Int.add_assoc]

/-- A number built by successors reads as the number below them, and that many more. -/
theorem num_succ {σ : Valuation} {i : Option ID} {k : Nat} {v : Val .nat}
    (h : v.num? = (⟨i, k⟩ : Operand).read σ) : (Val.succ v).num? = (⟨i, k + 1⟩ : Operand).read σ := by
  cases i with
  | none => simp only [Operand.read] at h ⊢; simp [Val.num?, h]
  | some i =>
    simp only [Operand.read] at h ⊢
    simp only [Val.num?, h]
    cases KicsLean.N.L.decode (σ i) <;> simp [Nat.add_assoc]

/-- An unknown on a root of type `nat` reads as the operand on that root. -/
theorem num_hole {S : TypingCtx} {σ : Valuation} (hσ : Cleap.Bridge.PairFrame.OK S σ) {r : List Nat}
    (hr : S r = some (.data .nat)) :
    (Cleap.Bridge.PairEnv.valOf (a := .nat) σ
      (Cleap.Bridge.PairEnvKit.HoleScalar.hole (α := Cleap.Std.N.L) (.prog r))).num? =
      (⟨some (.prog r), 0⟩ : Operand).read σ := by
  rw [Cleap.Bridge.PairEnvAtomMixed.scalar_read hσ hr]
  simp [Operand.read]

end Cleap.Bridge.G15Atom
