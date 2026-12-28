import Cleap.Bridge.M163Plan

/-!
# Cleap.Bridge.M163Any: whether a query with named or nested sums has any result, in work that its names can't blow up (step M163)

doc/TASK-LEAN-AFTER-1258.md M163; doc/reports/REPORT-M163.md, doc/trace/M163A.md. The rows come from `M163Plan.plan` and a found result from `M163Plan.eval`, both on the query as it is written.

* `any_iff`: **the query has a result at the actual input exactly when some numbers satisfy the rows.**
* `Shown`, `Excluded`: what the two messages say. `shows_sound`, `excludes_sound`: that the kernel's tests are enough for them.
* `claim`: the statement for the kernel.

**`#logic_neg_find` reads "any result" in this way where the query isn't a plain list of guards** (`NegFind.problem`, step M163A).
-/

namespace Cleap.Bridge.M163Any

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.NegTable (EnvTotal Inp)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.NegFind (Reading Target Known)
open Cleap.Bridge.M154Named (At)
open Cleap.Bridge.M163Plan (Lin Plan Gives find at_ plan eval)

/-- The numbers of the inputs. -/
def inputs : {Γ : Ctx} → Nums Γ → List (Option Nat)
  | _, .nil => []
  | _, .cons n ns => n :: inputs ns

theorem find_inputs : ∀ {Γ : Ctx} (ns : Nums Γ) {a : Ty} (x : Var Γ a), find (inputs ns) x = ns.get x
  | _, .cons _ _, _, .here => rfl
  | _, .cons _ ns, _, .there x => find_inputs ns x

/-- An input is a constant of the plan. -/
def constants {Γ : Ctx} (ns : Nums Γ) : List (Option Lin) := (inputs ns).map (Option.map (⟨[], ·⟩))

theorem at_constants {Γ : Ctx} (ns : Nums Γ) (ys : List Nat) : at_ ys (constants ns) = inputs ns := by
  simp only [at_, constants, List.map_map]
  refine (List.map_congr_left fun d _ => ?_).trans (List.map_id _)
  cases d <;> simp [Lin.number, M163Plan.dotN]

section Rows

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {ρ : Env Γ} {e : Tm Γ a} {ns : Nums Γ}

theorem gives (h : Reads ρ ns) : Gives ρ (inputs ns) := fun x m hm => by rw [h x, ← find_inputs]; exact hm

/-- The number of private unknowns and the rows of the guards. -/
def anyRows (ns : Nums Γ) (e : Tm Γ a) : Option (Nat × List Con) := (plan 0 1 (constants ns) [] e).map fun p => (p.unknowns, p.rows)

/-- **The request and its rows, both ways**: the query has a result at the input exactly when some numbers satisfy the rows. -/
theorem any_iff (h : Reads ρ ns) {n : Nat} {gs : List Con} (hr : anyRows ns e = some (n, gs)) :
    (∃ v, Total v ∧ Derives ρ e v) ↔ ∃ y : List Nat, y.length = n ∧ Sol gs y := by
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp hr
  cases hs
  exact M163Plan.plan_iff hp (by rw [at_constants]; exact gives h)

/-! ## What the kernel checks -/

/-- **The message "has a result"**: at the private numbers `us`, in the query's own order, the result is `r`. -/
def Shown (input : Inp Γ) (e : Tm Γ a) (us : List Nat) (r : Nat) : Prop := ∃ v : Val a, v.num? = some r ∧ Total v ∧ At us (Inp.env input) e v

/-- "Has a result": at the private numbers `us`, in the query's own order, the result is `r`. -/
def shows (ns : Nums Γ) (e : Tm Γ a) (us : List Nat) (r : Nat) : Bool := decide (eval us (inputs ns) e = some r)

theorem shows_sound {us : List Nat} {r : Nat} (h : Reading input (.any : Ask a) ns none) (hs : shows ns e us r = true) : Shown input e us r := by
  obtain ⟨v, h1, h2⟩ := M163Plan.eval_at us _ e (gives h.inputs) (of_decide_eq_true hs)
  exact ⟨v, h1, M163Plan.total_of_num? h1, h2⟩

theorem Shown.yes {us : List Nat} {r : Nat} : Shown input e us r → Yes (Inp.env input) e .any := fun ⟨v, _, ht, hv⟩ => ⟨v, ht, hv.derives⟩

/-- "No result": the `n` unknowns and the rows `gs` are the query's, and it has none. -/
structure Excluded (input : Inp Γ) (e : Tm Γ a) (n : Nat) (gs : List Con) : Prop where
  rows : ∃ ns, Reads (Inp.env input) ns ∧ anyRows ns e = some (n, gs)
  no : ¬ Yes (Inp.env input) e .any

/-- The rows are the query's own, and the derivation is replayed on them. There must be no requested value `m`, as the message would speak of it. -/
def excludes (ns : Nums Γ) (e : Tm Γ a) (n : Nat) (gs : List Con) (m : Option Nat) (D : Derivation) : Bool :=
  m.isNone && (decide (anyRows ns e = some (n, gs)) && (M23Round.check n gs D).isNone)

theorem excludes_sound {n : Nat} {gs : List Con} {m : Option Nat} {D : Derivation} (h : Reading input (.any : Ask a) ns none) (hs : excludes ns e n gs m D = true) : Excluded input e n gs := by
  obtain ⟨hr, hd⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2
  have hr := of_decide_eq_true hr
  refine ⟨⟨ns, h.inputs, hr⟩, fun hy => ?_⟩
  obtain ⟨y, _, hy⟩ := (any_iff h.inputs hr).mp hy
  exact M23Round.check_sound (Option.isNone_iff_eq_none.mp hd) hy

end Rows

/-! ## For the command -/

/-- What `found` says, as a statement about the query's own term and input, with the proof that the kernel checks. -/
def claim (t : Target) (k : Known) (found : NegFind.Direct) : MetaM Claim := do
  let yes := mkConst ``true
  let claim (thm : Name) (test statement : Expr) : MetaM Claim :=
    return { statement, proof := ← mkAppM thm #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)] }
  match found with
  | .yes _ us r =>
    let args := #[toExpr us, mkRawNatLit r]
    claim ``shows_sound (← mkAppM ``shows (#[k.nums, t.body] ++ args)) (← mkAppM ``Shown (#[t.input, t.body] ++ args))
  | .no names gs m D =>
    let args := #[mkRawNatLit names.length, toExpr gs]
    claim ``excludes_sound (← mkAppM ``excludes (#[k.nums, t.body] ++ args ++ #[toExpr m, toExpr D])) (← mkAppM ``Excluded (#[t.input, t.body] ++ args))

/-- The result at the private numbers, the outermost first. -/
def numberOf {Γ : Ctx} {a : Ty} (us : List Nat) (ns : Nums Γ) (e : Tm Γ a) : Option Nat := eval us (inputs ns) e

end Cleap.Bridge.M163Any
