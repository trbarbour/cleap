import Cleap.Bridge.M143Sums
import Cleap.Bridge.M154Named

/-!
# Cleap.Bridge.M154Any: whether a query with named or nested sums has any result, asked in `#logic_neg_find`'s way (step M154, a private variant)

doc/TASK-LEAN-AFTER-1201.md M154; doc/reports/REPORT-M154.md. For "any result", `#logic_neg_find` needs a plain list of guards with a sum as its result. A total of three numbers isn't one, since the language names
its inner sum, and neither is a query that names a sum itself. Here the rows are read from the same query without names (`M154Named.plain`). The rest is `NegFind`'s own search and check.

* `any_iff`: **the query has a result at the actual input exactly when some numbers satisfy the rows.**
* `Shown`, `Excluded`: what the kernel checks for the two messages. Both are about the query as it was written.
* `direct`, `reply`: `NegFind`'s, and this way only where they give up on "any result" because of the query's form. So every other request is treated as before, by the same program.

**No command, rule or table reads this module.**
-/

namespace Cleap.Bridge.M154Any

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable (EnvTotal Inp)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.AbsRules (Atom)
open Cleap.Bridge.LeastPoint (Under nums Con Sol system system_sol)
open Cleap.Bridge.AnyWitness (sumBody valueAt?_of_sol)
open Cleap.Bridge.WitnessLaw (isSum)
open Cleap.Bridge.SumFibre (afterLead)
open Cleap.Bridge.M143Flat (Sum Meaning read)
open Cleap.Bridge.M154Named (plain guarded At plain_derives plain_at)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M91Read (ix numIx_eq)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.NegFind (Reading Why Target Known Reply)

/-! ## The query without names is one that the search reads -/

theorem sumBody_guarded {Γ : Ctx} {a : Ty} (c : Atom Γ) (e : Tm Γ a) : sumBody e = true → sumBody (guarded c e) = true := by
  fun_induction guarded c e with
  | case1 _ _ c body ih => exact ih
  | case2 _ _ c e hne =>
    intro h
    unfold sumBody at h
    split at h
    · exact (hne _ rfl).elim
    · exact h

theorem sumBody_plain {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ) : ∀ {e' : Tm Γ a}, plain e σ = some e' → sumBody e' = true := by
  fun_induction plain e σ with
  | case1 _ _ body σ ih =>
    intro e' h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih hb
  | case2 _ _ e body hne σ d hr ih => exact ih
  | case3 => intro _ h; cases h
  | case4 _ _ r ts k e σ ih =>
    intro e' h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sumBody_guarded _ b (ih hb)
  | case5 _ e =>
    intro e' h
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp h
    have h : isSum (afterLead d.term) = true := by rw [M143Flat.afterLead_term]; exact M143Flat.sumView?_term d
    match d, h with
    | ⟨[], 0⟩, h | ⟨[], _ + 1⟩, h | ⟨_ :: _, _⟩, h => exact h
  | case6 => intro _ h; cases h

section Rows

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {ρ : Env Γ} {e : Tm Γ a} {ns : Nums Γ}

/-- The number of private unknowns and the rows of the guards, once no sum has a name. -/
def anyRows (ns : Nums Γ) (e : Tm Γ a) : Option (Nat × List Con) := (plain e Sum.var).map (system (ix ns) 0)

/-- **The request and its rows, both ways**: the query has a result at the input exactly when some numbers satisfy the rows. -/
theorem any_iff (h : Reads ρ ns) (hρ : EnvTotal ρ) {n : Nat} {gs : List Con} (hr : anyRows ns e = some (n, gs)) :
    (∃ v, Total v ∧ Derives ρ e v) ↔ ∃ y : List Nat, y.length = n ∧ Sol gs y := by
  obtain ⟨e', he, hs⟩ := Option.map_eq_some_iff.mp hr
  rw [← numIx_eq h] at hs
  constructor
  · rintro ⟨v, hv, hd⟩
    have := system_sol (Under.zero ρ) hv ((plain_derives he hv).mpr hd)
    rwa [hs] at this
  · rintro ⟨y, hl, hy⟩
    have hn : y.reverse.reverse ++ nums 0 ρ = y := by rw [List.reverse_reverse, show nums 0 ρ = [] by cases ρ <;> rfl, List.append_nil]
    obtain ⟨v, hv, _⟩ := valueAt?_of_sol (us := y.reverse) (Under.zero ρ) hρ (sumBody_plain e _ he) (by rw [List.length_reverse, hs]; exact hl) (by rw [hn, hs]; exact hy)
    obtain ⟨ht, hv⟩ := AnyWitness.valueAt?_sound hv
    exact ⟨v, ht, (plain_derives he ht).mp hv.derives⟩

/-! ## What the kernel checks -/

/-- **The message "has a result"**: at the private numbers `us`, in the query's own order, the result is `r`. -/
def Shown (input : Inp Γ) (e : Tm Γ a) (us : List Nat) (r : Nat) : Prop := ∃ v : Val a, v.num? = some r ∧ Total v ∧ At us (Inp.env input) e v

/-- The result at private numbers, the outermost first. -/
def numberOf (us : List Nat) (ns : Nums Γ) (e : Tm Γ a) : Option Nat := (plain e Sum.var).bind (NegFind.numberOf us ns)

def shows (ns : Nums Γ) (e : Tm Γ a) (us : List Nat) (r : Nat) : Bool := (plain e Sum.var).any fun e' => NegFind.shows ns e' none us r

theorem shows_sound {us : List Nat} {r : Nat} (h : Reading input (.any : Ask a) ns none) (hs : shows ns e us r = true) : Shown input e us r := by
  obtain ⟨e', he, hs⟩ := (Option.any_eq_true ..).mp hs
  obtain ⟨v, hr, ht, hv, _⟩ := NegFind.shows_sound h hs
  exact ⟨v, hr, ht, plain_at he ht hv⟩

theorem Shown.yes {us : List Nat} {r : Nat} : Shown input e us r → Yes (Inp.env input) e .any := fun ⟨v, _, ht, hv⟩ => ⟨v, ht, hv.derives⟩

/-- **The message "no result"**: the `n` unknowns and the rows `gs` are the query's, and it has none. -/
structure Excluded (input : Inp Γ) (e : Tm Γ a) (n : Nat) (gs : List Con) : Prop where
  rows : ∃ e', plain e Sum.var = some e' ∧ system (SumFibre.numIx (Inp.env input)) 0 e' = (n, gs)
  no : ¬ Yes (Inp.env input) e .any

/-- The rows are the query's own, and the derivation is replayed on them. `m` is the requested value that the evidence names: there must be none, as the message would speak of it. -/
def excludes (ns : Nums Γ) (e : Tm Γ a) (n : Nat) (gs : List Con) (m : Option Nat) (D : Derivation) : Bool :=
  m.isNone && (decide (anyRows ns e = some (n, gs)) && (M23Round.check n gs D).isNone)

theorem excludes_sound {n : Nat} {gs : List Con} {m : Option Nat} {D : Derivation} (h : Reading input (.any : Ask a) ns none) (hs : excludes ns e n gs m D = true) : Excluded input e n gs := by
  obtain ⟨hr, hd⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2
  obtain ⟨e', he, hs⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true hr)
  rw [← numIx_eq h.inputs] at hs
  refine ⟨⟨e', he, hs⟩, fun ⟨v, hv, hy⟩ => ?_⟩
  obtain ⟨y, _, hy⟩ := system_sol (Under.zero _) hv ((plain_derives he hv).mpr hy)
  rw [hs] at hy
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

/-- The names of all the private unknowns that a definition binds before its result, outermost first. As `GraphGen.leadingUnknowns`, but named sums and guards may stand between them. -/
def unknowns : Expr → List Name
  | .letE x _ val body _ => if val.getAppFn.isConstOf ``Logic.free then x.eraseMacroScopes :: unknowns body else unknowns body
  | .mdata _ e => unknowns e
  | e@(.app _ body) => if e.isAppOf ``Logic.ensure then unknowns body else []
  | _ => []

/-- The same names, each different: the second `b` is `b#2`. -/
def apart (names : List Name) : List String :=
  names.zipIdx.map fun (x, i) => match (names.take i).count x with
    | 0 => toString x
    | k + 1 => s!"{x}#{k + 2}"

/-- **A name for each of the `n` private unknowns**, innermost first. `operandNames` knows the ones at the front of the query only, so here they are read from the whole definition. If their number isn't `n`,
the unknowns are numbered, so no name is given to the wrong one. -/
def privateNames (n : Nat) (args : Array Expr) : MetaM (List String) := do
  for x in args do
    let some (.str q "negQuery") := x.getAppFn.constName? | continue
    unless (← getEnv).contains (q ++ `pubs) do break
    let inputs := (← GraphGen.readPubs q).map (·.pos)
    let some body := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | break
    let names := (apart (unknowns body)).zipIdx.filterMap fun (x, j) => if j ∈ inputs then none else some x
    if names.length = n then return names.reverse
  return NegFind.privateNames n []

/-- **Any result of a query with names for sums.** `why` is why `NegFind` gave up, and it stays the reason if the query isn't of this form either. -/
def any (a : Asked) (why : Why) (lim : M92Joint.Limits := NegFind.limits) : MetaM (Except Why NegFind.Direct) := do
  let t ← Target.of a
  let k ← t.known
  let some rows ← NegFind.read? (Option (Nat × List Con)) (← mkAppM ``anyRows #[k.nums, t.body]) | return .error (.unread "guards")
  let some (n, gs) := rows | return .error why
  let names ← privateNames n a.type.getAppArgs
  let found ← match NegFind.search n gs lim with
    | .stopped why => return .error (.stopped why)
    | .no D => pure (NegFind.Direct.no names gs none D)
    | .yes y =>
      let us := y.reverse
      let some (some r) ← NegFind.read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, k.nums, t.body]) | return .error (.unread "result")
      pure (NegFind.Direct.yes names us r)
  match ← NegFind.confirms? (← claim t k found) with
  | none => return .ok found
  | some w => return .error w

/-- `NegFind.direct`, and `any` only where that gives up on "any result" because of the query's form. -/
def direct (a : Asked) (lim : M92Joint.Limits := NegFind.limits) : MetaM (Except Why NegFind.Direct) := do
  match ← NegFind.direct a lim with
  | .error (.outside .form) => if a.isValue then return .error (.outside .form) else any a (.outside .form) lim
  | r => return r

/-- `NegFind.reply` with `direct` above: the same share of the heartbeat limit, and the same way to the table with its cuts. -/
def reply (a : Asked) (lim : M92Joint.Limits := NegFind.limits) (part : Nat := 4) : MetaM Reply := do
  match ← NegFind.limited (NegFind.withShare part (direct a lim)) with
  | .ok d => return .direct d
  | .error w =>
    let settled ← tryCatchRuntimeEx (do if let some s ← a.settle? then return some s else M115Parts.mix? a) fun _ => return none
    return .table w (← NegTableGen.operandNames a.type.getAppArgs) (← a.record settled)

end Cleap.Bridge.M154Any
