import Cleap.Bridge.M50Numbers

/-!
# Cleap.Bridge.M74Inputs: public inputs that arrive as numbers (step M74, a trial)

doc/TASK-LEAN-AFTER-754.md, M74; doc/reports/REPORT-M74.md. Step M50 checks supplied private numbers in binary, but it still counts a public input's successors
(`M50Numbers.read`). A client writes that input as a number. `Supplied` keeps the number beside the environment, so nothing is counted.

* `Supplied`: an environment, its numbers, and the proof that they belong together. `nil` and `add` make one, and there is no other way that reads a value.
* `value`, `any`: a result for the source's own environment. `same_result`, `same_refusal`: it is accepted, and refused at the same first guard, exactly as by the check
  in successors, on every term.
* `same_read`: the numbers are those that `read` would count.

**No table and no command reads this module.**
-/

namespace Cleap.Bridge.M74Inputs

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.AnyWitness (firstFail? valueAt?)

/-- **An environment whose numbers are known.** The claim is about `env`; the check reads `nums`. -/
structure Supplied (Γ : Ctx) where
  env : Env Γ
  nums : Nums Γ
  reads : Reads env nums

/-- No public input. -/
def Supplied.nil : Supplied [] := ⟨.nil, .nil, Reads.nil⟩

/-- One more input, given as a number. The environment gets the source's value, which nobody has to compute. -/
def Supplied.add {Γ : Ctx} (s : Supplied Γ) (u : Nat) : Supplied (.nat :: Γ) := ⟨.cons (.ofNat u) s.env, .cons (some u) s.nums, Reads.number s.reads u⟩

variable {Γ : Ctx} (s : Supplied Γ)

/-- **One value.** The premise is one evaluation in binary, also of the inputs. -/
theorem Supplied.value {us : List Nat} {e : Tm Γ .nat} {v : Nat} (h : numberAt? us s.nums e = some v) : Derives s.env e (.ofNat v) :=
  valueResult s.reads h

theorem Supplied.any {us : List Nat} {e : Tm Γ .nat} (h : (numberAt? us s.nums e).isSome = true) : ∃ v, Total v ∧ Derives s.env e v :=
  anyResult s.reads h

/-- **The same acceptance** as in successors, with the same result. -/
theorem Supplied.same_result (us : List Nat) (e : Tm Γ .nat) : valueAt? us s.env e = (numberAt? us s.nums e).map Val.ofNat := valueAt?_eq s.reads

/-- **The same first refusal.** -/
theorem Supplied.same_refusal (us : List Nat) {c : Ty} (e : Tm Γ c) : firstFail? us s.env e = failsAt? us s.nums e := firstFail?_eq s.reads

/-- The numbers that counting would give. -/
theorem Supplied.same_read {a : Ty} (x : Var Γ a) : (read s.env).get x = s.nums.get x := (reads_read s.env x).symm.trans (s.reads x)

end Cleap.Bridge.M74Inputs
