import Cleap.Bridge.M19Cert
import Cleap.Bridge.M48Read
import Cleap.Bridge.PairSound

/-!
# Cleap.Bridge.M107Read: why a derivation is refused, also where a public number is large (steps M107, M107A)

doc/TASK-LEAN-AFTER-928.md M107; doc/reports/REPORT-M107.md. `#logic_neg_confirm` lets the kernel check the evidence, and reads the reason of a refusal by reduction in `Meta`. A public number is
a term `Val.ofNat 2001`, and the check first counts its 2,001 successors (`Val.num?`). The kernel does that. `Meta` reaches its depth limit there, before it sees a line. **So the check's answer
exists, and only its reading is lost.**

* `refusalAt`: the same refusal, computed from the numbers themselves. `refusal?_at`, `refusalAny?_at`: **it is equal to the command's own**, so the reason and the line are the same.
* `place`: only where the derivation goes wrong. `place_line`, `place_last`, `place_none`: what the number says.
* `confirm_at`, `confirmAny_at`: the same for acceptance. No repair of a message needs them.
* `flatten`, `readPlace`: the readers in `Meta`. What they return becomes a message and nothing else.

**`#logic_neg_confirm` reads a refusal through `flatten`** since step M107A. No table, rule or theorem of a command depends on this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total)

namespace Cleap.Bridge.M107Read

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round

/-! ## The public numbers, written as numbers -/

/-- The number at a position of a list, as `numIx` gives it for an environment. -/
def at_ (ns : List Nat) (i : Nat) : Int := (ns.getD i 0 : Nat)

/-- **The list holds the numbers of the environment**, with 0 for what isn't a number. -/
def Reads : {Γ : Ctx} → Env Γ → List Nat → Prop
  | _, .nil, ns => ns = []
  | _, .cons _ _, [] => False
  | _, .cons u ρ, n :: ns => u.num?.getD 0 = n ∧ Reads ρ ns

theorem Reads.numeral {Γ : Ctx} {ρ : Env Γ} {ns : List Nat} (n : Nat) (h : Reads ρ ns) : Reads (.cons (Val.ofNat n) ρ) (n :: ns) :=
  And.intro (congrArg (·.getD 0) (PairSound.num?_ofNat n)) h

theorem Reads.eq : ∀ {Γ : Ctx} {ρ : Env Γ} {ns : List Nat}, Reads ρ ns → numIx ρ = at_ ns
  | _, .nil, _, h => by cases h; rfl
  | _, .cons _ _, [], h => h.elim
  | _, .cons u ρ, n :: ns, h => by
    have ⟨h, t⟩ : u.num?.getD 0 = n ∧ Reads ρ ns := h
    funext i
    cases i with
    | zero => exact congrArg (fun k : Nat => (k : Int)) h
    | succ i => exact congrFun t.eq i

/-! ## The systems, from the numbers -/

/-- `valueCons`, from the numbers. -/
def consAt {Δ : Ctx} {c : Ty} (pub : Nat → Int) (e : Tm Δ c) (m : Option Nat) : List Con :=
  match equation pub 0 e, m with
  | some (cs, k), some m => if (Diff.edge? ⟨0, cs, k - m⟩).isSome then [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] else []
  | _, _ => []

/-- `checkGuards`, from the numbers. -/
def guardsAt {Δ : Ctx} {c : Ty} (pub : Nat → Int) (e : Tm Δ c) (D : Derivation) : Option Refused :=
  let s := system pub 0 e
  check s.1 s.2 D

/-- `checkValue`, from the numbers. -/
def valueAt {Δ : Ctx} {c : Ty} (pub : Nat → Int) (e : Tm Δ c) (m : Option Nat) (D : Derivation) : Option Refused :=
  let s := system pub 0 e
  check s.1 (s.2 ++ consAt pub e m) D

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {ns : List Nat} {e : Tm Γ a} {v : Val a} {m : Option Nat} {D : Derivation} {tbl : Table libXV.Root}

theorem guardsAt_eq (h : Reads ρ ns) : guardsAt (at_ ns) e D = checkGuards ρ e D := by rw [← h.eq]; rfl

theorem valueAt_eq (h : Reads ρ ns) (hv : v.num? = m) : valueAt (at_ ns) e m D = checkValue ρ e v D := by rw [← h.eq, ← hv]; rfl

/-! ## The refusal -/

/-- **The claim of a derivation**: which entry it needs. -/
inductive About where
  | guards
  /-- With the equation of the requested value, and the number that the value is. -/
  | value (m : Option Nat)

def About.root : About → libXV.Root
  | .guards => .inr .guardsClash
  | .value _ => .inr .valueClash

def About.check (pub : Nat → Int) (e : Tm Γ a) (D : Derivation) : About → Option Refused
  | .guards => guardsAt pub e D
  | .value m => valueAt pub e m D

/-- **The command's refusal of a derivation, from the numbers.** The table comes first, as in `refusal?`. -/
def refusalAt (tbl : Table libXV.Root) (ns : List Nat) (e : Tm Γ a) (D : Derivation) (b : About) : Option Refusal :=
  if b.root ∈ tbl.names then (b.check (at_ ns) e D).map .derivation else some (.notEnabled b.root)

/-- The two spellings of `refusal?`: whether there is a reason, and the reason. -/
theorem split (o : Option Refused) :
    (if o.isNone = true then none else some (match o with | some r => Refusal.derivation r | none => .fails)) = o.map .derivation := by cases o <;> rfl

/-- The same, below the table's answer. -/
theorem under {α : Type} {p : Prop} [Decidable p] {x y r : α} (h : x = y) : (if p then x else r) = if p then y else r := congrArg (fun x => if p then x else r) h

theorem refusal?_at (h : Reads ρ ns) : refusal? tbl ρ e v (.guards D) = refusalAt tbl ns e D .guards := by
  have hc : About.guards.check (at_ ns) e D = checkGuards ρ e D := guardsAt_eq h
  unfold refusal? refusalAt
  rw [hc]
  exact under (split (checkGuards ρ e D))

theorem refusal?_valueAt (h : Reads ρ ns) (hv : v.num? = m) : refusal? tbl ρ e v (.value D) = refusalAt tbl ns e D (.value m) := by
  have hc : (About.value m).check (at_ ns) e D = checkValue ρ e v D := valueAt_eq h hv
  unfold refusal? refusalAt
  rw [hc]
  exact under (split (checkValue ρ e v D))

/-- For a request about every value. (A derivation with a value's equation is refused there before anything is counted.) -/
theorem refusalAny?_at (h : Reads ρ ns) : refusalAny? tbl ρ e (.guards D) = refusalAt tbl ns e D .guards :=
  (ite_eq_left rfl).trans (refusal?_at h)

/-- **Acceptance from the numbers**: nothing is counted. The command doesn't do this. -/
theorem confirmAny_at (h : Reads ρ ns) (hc : refusalAt tbl ns e D .guards = none) : confirmAny tbl ρ e (.guards D) = true :=
  refusalAny?_none.mp ((refusalAny?_at h).trans hc)

theorem confirm_at (h : Reads ρ ns) (hv : v.num? = m) (hc : refusalAt tbl ns e D (.value m) = none) : confirm tbl ρ e v (.value D) = true :=
  refusal?_none.mp ((refusal?_valueAt h hv).trans hc)

/-! ## Only the place -/

/-- **Where a derivation goes wrong, as one number**: 0 nowhere, `i + 1` at line `i`, and one more than the number of lines at the end. The kernel can work out a number and nothing is left to read. -/
def place (lines : Nat) : Option Refused → Nat
  | none => 0
  | some (.line i _) => i + 1
  | some (.last _) => lines + 1

section Place

variable {n : Nat} {gs : List Con}

theorem place_none : place D.lines.length (check n gs D) = 0 ↔ check n gs D = none := by
  cases check n gs D with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some r => cases r <;> exact ⟨nofun, nofun⟩

/-- A line that is named is one of the derivation's. -/
theorem line_lt {i : Nat} {w : Why} (h : check n gs D = some (.line i w)) : i < D.lines.length := by
  obtain ⟨⟨l, hl, -⟩, -⟩ := M48Reason.check_line.mp h
  exact (List.getElem?_eq_some_iff.mp hl).1

/-- **`i + 1` names the first wrong line.** `M48Reason.check_line` says what that means. -/
theorem place_line {i : Nat} (hi : i < D.lines.length) : place D.lines.length (check n gs D) = i + 1 ↔ ∃ w, check n gs D = some (.line i w) := by
  cases h : check n gs D with
  | none => exact ⟨nofun, nofun⟩
  | some r =>
    cases r with
    | line j w => exact ⟨fun e => ⟨w, by cases Nat.succ.inj e; rfl⟩, fun ⟨_, e⟩ => by cases e; rfl⟩
    | last w => exact ⟨fun e => absurd (Nat.succ.inj e) (Nat.ne_of_gt hi), nofun⟩

/-- And one more than the number of lines names the end. -/
theorem place_last : place D.lines.length (check n gs D) = D.lines.length + 1 ↔ ∃ w, check n gs D = some (.last w) := by
  cases h : check n gs D with
  | none => exact ⟨nofun, nofun⟩
  | some r =>
    cases r with
    | line j w => exact ⟨fun e => absurd (Nat.succ.inj e) (Nat.ne_of_lt (line_lt h)), nofun⟩
    | last w => exact ⟨fun _ => ⟨w, rfl⟩, fun _ => rfl⟩

/-- The place in the command's refusal. Another refusal has none. -/
def placeIn (lines : Nat) : Option Refusal → Nat
  | some (.derivation r) => place lines (some r)
  | _ => 0

/-- Where the table has the entry, it is the check's place. -/
theorem placeIn_check (lines : Nat) (o : Option Refused) : placeIn lines (o.map .derivation) = place lines o := by cases o <;> rfl

end Place

/-- The place in words, without the reason. Nothing for 0. -/
def placeText (lines p : Nat) : Option String :=
  if p = 0 then none
  else if p ≤ lines then some s!"line {p - 1} is the first that doesn't follow. The reason can't be shown within the limits"
  else some "every line follows, and the end isn't a contradiction. The reason can't be shown within the limits"

/-! ## The readers -/

open Lean Meta
open Cleap.Bridge.NegTableGen (readNat readDepth depthExceeded)

/-- **The depth for the reading alone.** A larger one set by the client is kept. The request, the evidence and the kernel's check stay under the client's limit. -/
def deeper {α : Type} (x : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth Cleap.Bridge.NegTableGen.showDepth }) x

/-- The argument of `Val.ofNat`, where a value is written with it, perhaps under other names. Only heads are unfolded, so nothing is counted. `fuel` bounds the names. -/
def numeral? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => depthExceeded
  | fuel + 1, u => do
    let u ← whnfCore u
    if u.isAppOfArity ``Val.ofNat 1 then return some u.appArg!
    let some u ← withTransparency .all (unfoldDefinition? u) | return none
    numeral? fuel u

/-- `num? u` as a term with the number written out. -/
def readNum (u : Expr) : MetaM (Option (Option Nat)) := do
  if let some k ← numeral? readDepth u then return (← readNat k).map some
  let o ← withTransparency .all (whnf (← mkAppM ``Val.num? #[u]))
  if o.isAppOfArity ``Option.none 1 then return some none
  unless o.isAppOfArity ``Option.some 2 do return none
  return (← readNat o.appArg!).map some

/-- The numbers of an environment. `fuel` bounds its length. -/
def readNums : Nat → Expr → MetaM (Option (List Nat))
  | 0, _ => depthExceeded
  | fuel + 1, ρ => do
    let ρ ← withTransparency .all (whnf ρ)
    if ρ.isAppOfArity ``Env.nil 0 then return some []
    unless ρ.isAppOfArity ``Env.cons 4 do return none
    let some n ← readNum ρ.appFn!.appArg! | return none
    let some ns ← readNums fuel ρ.appArg! | return none
    return some (n.getD 0 :: ns)

/-- The claim of evidence that is a derivation, and the derivation. -/
def readDerivation (v? : Option Expr) (w : Expr) : MetaM (Option (Expr × Expr)) := do
  let w ← withTransparency .all (whnf w)
  if w.isAppOfArity ``Evidence.guards 1 then return some (mkConst ``About.guards, w.appArg!)
  unless w.isAppOfArity ``Evidence.value 1 do return none
  let some v := v? | return none
  let some m ← readNum v | return none
  return some (mkApp (mkConst ``About.value) (toExpr m), w.appArg!)

/-- **The refusal of a derivation as a term without public numerals to count**: `refusalAt` at the request. It is equal to the command's own (`refusal?_at`, `refusal?_valueAt`, `refusalAny?_at`).
Nothing for other evidence, nor for a request about every value with evidence about one. Nothing either where a number can't be read within the limits, as when it is itself a long computation: the command's own
term may still give a reason that needs no number, such as a rule that the table doesn't have. -/
def flatten (tbl ρ body : Expr) (v? : Option Expr) (w : Expr) : MetaM (Option Expr) :=
  tryCatchRuntimeEx (do
    let some (b, D) ← readDerivation v? w | return none
    let some ns ← readNums readDepth ρ | return none
    return some (← mkAppM ``refusalAt #[tbl, toExpr ns, body, D, b])) fun _ => return none

/-- **The place of the first error, by the kernel**, from the refusal as a term: the command's own or `flatten`'s. Nothing for evidence that isn't a derivation, nor for another refusal.
`Kernel.whnf` has no limit on its depth, so on the command's own term a large public number costs memory. On `flatten`'s no public number is counted, but a number in the evidence
can be a long computation too. So `#logic_neg_confirm` doesn't use this (step M107A). -/
def readPlace (w refusal : Expr) : MetaM (Option String) := do
  let w ← withTransparency .all (whnf w)
  unless w.isAppOfArity ``Evidence.guards 1 || w.isAppOfArity ``Evidence.value 1 do return none
  let lines ← mkAppM ``List.length #[← mkAppM ``Derivation.lines #[w.appArg!]]
  let run (e : Expr) : MetaM (Option Nat) := do
    match Kernel.whnf (← getEnv) (← getLCtx) e with
    | .ok (.lit (.natVal k)) => return some k
    | .ok x => return if x.isConstOf ``Nat.zero then some 0 else none
    | .error _ => return none
  let (some n, some p) := (← run lines, ← run (← mkAppM ``placeIn #[lines, refusal])) | return none
  return placeText n p

end Cleap.Bridge.M107Read
