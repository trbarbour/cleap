import Cleap.Bridge.M154Any
import Cleap.Bridge.M163Plan

/-!
# Cleap.Bridge.M163Any: whether a query with named or nested sums has any result, in work that its names can't blow up (step M163, a private variant)

doc/TASK-LEAN-AFTER-1258.md M163; doc/reports/REPORT-M163.md. As step M154's `M154Any`, but the rows come from `M163Plan.plan` and a found result from `M163Plan.eval`, both on the query as it is written. The names
of the unknowns, the search and the messages are M154's and `NegFind`'s.

* `any_iff`: **the query has a result at the actual input exactly when some numbers satisfy the rows.**
* `shows_sound`, `excludes_sound`: what the kernel checks for the two messages.
* `problem`, `answer`, `respond`: this reading only where `NegFind.problem` gives up on "any result" because of the query's form.

**No command, rule or table reads this module.**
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
open Cleap.Bridge.NegFind (Reading Why Target Known Problem)
open Cleap.Bridge.M144Stops (Watch First Stage Reply within over look after)
open Cleap.Bridge.M154Any (Shown)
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

/-- "Has a result": at the private numbers `us`, in the query's own order, the result is `r`. -/
def shows (ns : Nums Γ) (e : Tm Γ a) (us : List Nat) (r : Nat) : Bool := decide (eval us (inputs ns) e = some r)

theorem shows_sound {us : List Nat} {r : Nat} (h : Reading input (.any : Ask a) ns none) (hs : shows ns e us r = true) : Shown input e us r := by
  obtain ⟨v, h1, h2⟩ := M163Plan.eval_at us _ e (gives h.inputs) (of_decide_eq_true hs)
  exact ⟨v, h1, M163Plan.total_of_num? h1, h2⟩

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

/-! ## The variant of the command's fast way -/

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

/-- The result at the private numbers, or `NegFind`'s own way where it reads the query. -/
def numberOf {Γ : Ctx} {a : Ty} (us : List Nat) (ns : Nums Γ) (e : Tm Γ a) : Option Nat := eval us (inputs ns) e

/-- **`NegFind.problem`, and one more reading where it gives up on "any result" because of the query's form.** With it, what computes a found result. -/
def problem (a : Asked) : MetaM (Except Why (Problem × NegFind.Meaning × Name)) := do
  match ← NegFind.problem a with
  | .error (.outside .form) =>
    if a.isValue then return .error (.outside .form)
    let t ← Target.of a
    let k ← t.known
    let some rows ← NegFind.read? (Option (Nat × List Con)) (← mkAppM ``anyRows #[k.nums, t.body]) | return .error (.unread "guards")
    let some (n, gs) := rows | return .error (.outside .form)
    return .ok (⟨k, t.body, ← M154Any.privateNames n a.type.getAppArgs, gs⟩, claim t k, ``numberOf)
  | .error w => return .error w
  | .ok (p, claim) => return .ok (p, claim, ``NegFind.numberOf)

/-- `NegFind.answer`, but with `problem` above and its way to compute a result. -/
def answer (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Direct := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List M135Miss.Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let (p, claim, number) ← match ← stage .request (problem a) with
    | .ok p => pure p
    | .error w => ended .request w
  let ((found, barriers), spent) ← stage .search do
    let r := look p.names.length p.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .stopped why => ended .search (.stopped why) barriers
    | .no D =>
      check (watch .check)
      let some m ← check (NegFind.read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (NegFind.Direct.no p.names p.rows m D)
    | .yes y =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do NegFind.read? (Option Nat) (← mkAppM number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (NegFind.Direct.yes p.names us r)
  match ← check do NegFind.confirms? (← claim found) with
  | none => return found
  | some w => ended .check w

/-- `NegFind.respond` with `answer` above. -/
def respond (a : Asked) (lim : M92Joint.Limits := NegFind.limits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Reply := do
  after watch a (← NegFind.withShare part (answer watch a lim).run)

end Cleap.Bridge.M163Any
