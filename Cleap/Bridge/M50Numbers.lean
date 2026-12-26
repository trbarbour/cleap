import Cleap.Bridge.M40Point

/-!
# Cleap.Bridge.M50Numbers: large numbers checked on the term, in binary (step M50, a study)

doc/TASK-LEAN-AFTER-654.md M50; doc/reports/REPORT-M50.md. Numbers that a search proposes are checked on the original term. That check binds each number
as a source value, `Val.ofNat u`, which is `u` nested successors, and every use of the unknown counts them again. Here the same check keeps the numbers
as numbers, and the kernel computes with them in binary. **It decides the same claim about the same term.**

* `Nums`: the numbers of a context, one for each variable. `Reads ρ ns`: they are what the environment holds.
* `numberAt?`: the check of step M7 (`valueAt?`) over `Nums`. `failsAt?`: the guard that refuses, over `Nums`.
* `valueAt?_eq`, `reachOk_eq`, `firstFail?_eq`: **each is the old check, on every term and for every list of numbers.** So nothing is accepted that
  was refused, and nothing refused that was accepted.
* `anyResult`, `valueResult`: what a client asks for. `recoverAny_given`: the reply of step M40 from the new check. No premise writes a number as successors.

**No rule, table or command reads this module.**
-/

namespace Cleap.Bridge.M50Numbers

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Rel linVal)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.SumFibre (afterLead sumView?)
open Cleap.Bridge.WitnessLaw (sumVal)
open Cleap.Bridge.ValueAnswer (atomTrue bodyOk reachOk reachOk_sound firstNot?)
open Cleap.Bridge.AnyWitness (valueAt? valueAt?_sound firstFail?)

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

/-- The first guard that the numbers don't satisfy, counted from 1. -/
def failsAt? : List Nat → {Γ : Ctx} → {c : Ty} → Nums Γ → Tm Γ c → Option Nat
  | [], _, _, ns, e => firstNot? (atomHolds ns) (leadAtoms e) 1
  | u :: us, _, _, ns, .let_ (a := .nat) .free body => failsAt? us (.cons (some u) ns) body
  | _ :: _, _, _, _, _ => none

/-! ## It is the old check -/

section Same

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ}

theorem linVal_eq (h : Reads ρ ns) : ∀ ts, linVal ρ ts = linNum ns ts
  | [] => rfl
  | (c, x) :: ts => by
    unfold linVal linNum
    rw [h x, linVal_eq h ts]
    cases ns.get x <;> cases linNum ns ts <;> rfl

theorem atomTrue_eq (h : Reads ρ ns) : atomTrue ρ = atomHolds ns :=
  funext fun g => by
    unfold atomTrue atomHolds
    rw [linVal_eq h]
    cases linNum ns g.ts <;> rfl

theorem sumVal_eq (h : Reads ρ ns) (e : Tm Γ .nat) : sumVal ρ e = (sumNum ns e).map Val.ofNat := by
  simp only [sumVal, sumNum]
  cases sumView? e with
  | none => rfl
  | some d =>
    simp only [linVal_eq h, Option.map_map]
    rfl

/-- **The same result, and the same refusals**, on every term and for every list of numbers. -/
theorem valueAt?_eq : ∀ {us : List Nat} {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat}, Reads ρ ns →
    valueAt? us ρ e = (numberAt? us ns e).map Val.ofNat := by
  intro us Γ ρ ns e h
  fun_induction numberAt? us ns e with
  | case1 _ _ hg => rw [valueAt?, atomTrue_eq h, ite_eq_left hg]; exact sumVal_eq h _
  | case2 _ _ hg => rw [valueAt?, atomTrue_eq h, ite_eq_right hg]; rfl
  | case3 u _ _ _ ih => rw [valueAt?]; exact ih (h.number u)
  | case4 _ _ _ _ hne =>
    rw [valueAt?]
    · rfl
    · exact hne

/-- **The same guard is named.** -/
theorem firstFail?_eq : ∀ {us : List Nat} {Γ : Ctx} {c : Ty} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ c}, Reads ρ ns →
    firstFail? us ρ e = failsAt? us ns e := by
  intro us Γ c ρ ns e h
  fun_induction failsAt? us ns e with
  | case1 => rw [firstFail?, atomTrue_eq h]
  | case2 u _ _ _ ih => rw [firstFail?]; exact ih (h.number u)
  | case3 => rw [firstFail?]; assumption

end Same

/-- The check of one value is the evaluation, compared with the value. -/
theorem reachOk_valueAt? : ∀ {us : List Nat} {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c},
    reachOk us ρ e v = decide (valueAt? us ρ e = some v) := by
  intro us Γ c ρ e v
  fun_induction reachOk us ρ e v with
  | case1 ρ v e =>
    rw [valueAt?]
    unfold bodyOk
    cases (leadAtoms e).all (atomTrue ρ) <;> simp only [Bool.true_and, Bool.false_and, ite_true, Bool.false_eq_true, ite_false, reduceCtorEq, decide_false]
  | case2 _ _ _ _ _ ih => rw [valueAt?]; exact ih
  | case3 _ _ _ _ _ hne =>
    rw [valueAt?]
    · rfl
    · exact hne

theorem ofNat_inj {m n : Nat} (h : Val.ofNat m = Val.ofNat n) : m = n :=
  Option.some.inj (by rw [← PairSound.num?_ofNat m, ← PairSound.num?_ofNat n, h])

section Claims

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {us : List Nat}

/-- **The check of one value compares two numbers.** -/
theorem reachOk_eq (h : Reads ρ ns) (v : Nat) : reachOk us ρ e (.ofNat v) = decide (numberAt? us ns e = some v) := by
  rw [reachOk_valueAt?, valueAt?_eq h]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, decide_eq_true_iff]
  cases numberAt? us ns e with
  | none => exact ⟨nofun, nofun⟩
  | some m => exact ⟨fun h => congrArg some (ofNat_inj (Option.some.inj h)), fun h => by cases h; rfl⟩

/-! ## What a client asks for -/

/-- **A result at these numbers**: the number that the check gives is derived by the term. -/
theorem numberResult (h : Reads ρ ns) {m : Nat} (hm : numberAt? us ns e = some m) : Cleap.Bridge.NegTable.Reaches us ρ e (.ofNat m) :=
  (valueAt?_sound (by rw [valueAt?_eq h, hm]; rfl)).2

/-- **Any result.** The premise is one evaluation, in binary. -/
theorem anyResult (h : Reads ρ ns) (hm : (numberAt? us ns e).isSome = true) : ∃ v, Total v ∧ Derives ρ e v :=
  let ⟨m, hm⟩ := Option.isSome_iff_exists.mp hm
  ⟨.ofNat m, .ofNat m, (numberResult h hm).derives⟩

/-- **One value**, which stays a number too. -/
theorem valueResult (h : Reads ρ ns) {v : Nat} (hm : numberAt? us ns e = some v) : Derives ρ e (.ofNat v) := (numberResult h hm).derives

/-- **The reply of step M40 is found exactly where the check in binary succeeds**: a client can keep that reply and its evidence. -/
theorem recoverAny_given (h : Reads ρ ns) (y : List Nat) :
    (M40Point.recoverAny (M40Point.given y) ρ e).isFound = (numberAt? y.reverse ns e).isSome := by
  unfold M40Point.recoverAny M40Point.given M40Point.outcome M26Answer.answer?
  dsimp only
  have he := valueAt?_eq (us := y.reverse) (e := e) h
  split
  · rename_i hx; split at hx
    · rename_i v hv; rw [he] at hv; cases hn : numberAt? y.reverse ns e with
      | none => rw [hn] at hv; cases hv
      | some _ => rfl
    · cases hx
  · rename_i hx; split at hx
    · cases hx
    · rename_i hv; rw [he] at hv; cases hn : numberAt? y.reverse ns e with
      | none => rfl
      | some _ => rw [hn] at hv; cases hv

end Claims

end Cleap.Bridge.M50Numbers
