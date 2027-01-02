import Cleap.Bridge.M178Find
import Cleap.Bridge.M226Number

/-!
# Cleap.Bridge.M226Cases: how `#logic_neg_find` reads a query with a case for each number that it matches on (step M226A)

doc/reports/REPORT-M226A.md. Step M226 writes an alternative with a `match` on a number out twice, where the number is 0 and where it is a successor (`M226Number.split`). Here is what the command needs for that reading.

* `same_cases`: **the query has the same results, where its inputs are total**, which is what the command has tested. `same_changed`: and so it has at every number of each input.
* `survey`: how each case came about, and which unknowns of the definition it has. It has no case more than the query has alternatives where there is nothing to split.
* `cased`: the request about the cases, or nothing where that reading can't help.
-/

namespace Cleap.Bridge.M226Cases

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.NegTable (EnvTotal)
open Cleap.Bridge.M115Parts (Parts)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M202Front (Same)
open Cleap.Bridge.M226Front (front)
open Cleap.Bridge.M226Number (Step inputs split same_split cases most name)

/-! ## The same results -/

theorem holds_of : ∀ {Γ : Ctx} {ρ : Env Γ}, EnvTotal ρ → (inputs Γ).Holds ρ
  | _, .nil, _ => fun _ x => by cases x
  | _, .cons _ _, h => fun
    | _, .here, _ => h.1
    | _, .there x, hx => holds_of h.2 _ x hx

theorem total_put : ∀ {Γ : Ctx} {ρ : Env Γ}, EnvTotal ρ → ∀ i m, EnvTotal (put ρ i m)
  | [], .nil, _, _, _ => trivial
  | .nat :: _, .cons _ _, h, 0, m => ⟨Total.ofNat m, h.2⟩
  | .bit :: _, .cons _ _, h, 0, _ => h
  | .pair _ _ :: _, .cons _ _, h, 0, _ => h
  | .nat :: _, .cons _ _, h, i + 1, m => ⟨h.1, total_put h.2 i m⟩
  | .bit :: _, .cons _ _, h, i + 1, m => ⟨h.1, total_put h.2 i m⟩
  | .pair _ _ :: _, .cons _ _, h, i + 1, m => ⟨h.1, total_put h.2 i m⟩

/-- **The query and its cases have the same total results** at the request's inputs. -/
theorem same_cases {Γ : Ctx} {a : Ty} {ρ : Env Γ} (ps : Parts ρ) (e : Tm Γ a) (h : ps.test = true) : Same ρ e (split e) := same_split (holds_of (ps.test_iff.mp h)) e

/-- **And at each number of each input.** -/
theorem same_changed {Γ : Ctx} {a : Ty} {ρ : Env Γ} (ps : Parts ρ) (e : Tm Γ a) (h : ps.test = true) : ∀ i m, Same (put ρ i m) e (split e) :=
  fun i m => same_split (holds_of (total_put (ps.test_iff.mp h) i m)) e

/-! ## Where the cases come from

The names of a definition aren't in its term. So each unknown gets a mark that stays with it: a guard `0·x ≤ i`, which always holds. The marks are read from the cases. **Nothing that is searched or checked has marks**, so a wrong one could give a wrong name at most. -/

/-- Each unknown that stands in front or in a name has its place in the definition beside it. The ones in the branch of a `match` get none. Gives the next place too. -/
def mark : {Γ : Ctx} → {a : Ty} → Nat → Tm Γ a → Nat × Tm Γ a
  | _, _, i, .let_ (a := .nat) .free body => let (j, b) := mark (i + 1) body; (j, .let_ .free (.guard (.atom .le [(0, .here)] (-i)) b))
  | _, _, i, .let_ e body => let (j, e') := mark i e; let (k, b) := mark j body; (k, .let_ e' b)
  | _, _, i, .guard c e => let (j, e') := mark i e; (j, .guard c e')
  | _, _, i, .choice l r => let (j, l') := mark i l; let (k, r') := mark j r; (k, .choice l' r')
  | _, _, i, e => (i, e)

/-- How many names stand between, 0 for the innermost. -/
def position : {Γ : Ctx} → Var Γ .nat → Nat
  | _, .here => 0
  | _, .there x => position x + 1

/-- The unknowns in front of a case, the outermost first, with 1 more than their places, or 0 for a new one. `at_` has the number of the unknown for each name in sight, and `got` what is found, the innermost first. -/
def marks : {Γ : Ctx} → {a : Ty} → List (Option Nat) → List Nat → Tm Γ a → List Nat
  | _, _, at_, got, .let_ .free body => marks (some got.length :: at_) (0 :: got) body
  | _, _, at_, got, .let_ _ body => marks (none :: at_) got body
  | _, _, at_, got, .guard (.atom .le [(0, x)] k) e => marks at_ (match (at_[position x]?).join with | some n => let j := got.length - 1 - n; if got[j]? = some 0 then got.set j (1 - k).toNat else got | none => got) e
  | _, _, at_, got, .guard _ e => marks at_ got e
  | _, _, _, got, _ => got.reverse

/-- As pairs of numbers, which the command reads back. -/
def code : Step → Nat × Nat
  | .way i n => (i, n)
  | .zero => (0, 0)
  | .succ => (1, 0)

def decode : Nat × Nat → Step
  | (0, 0) => .zero
  | (_, 0) => .succ
  | (i, n) => .way i n

theorem decode_code (s : Step) (h : ∀ i, s ≠ .way i 0) : decode (code s) = s := by
  cases s with
  | way i n => cases n with
    | zero => exact (h i rfl).elim
    | succ n => cases i <;> rfl
  | zero => rfl
  | succ => rfl

/-- The number of marks, and how each case came about, with its marks. -/
def survey {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Nat × List (List (Nat × Nat) × List Nat) :=
  let (n, m) := mark 0 e
  (n, (cases (inputs Γ) most [] (name m)).map fun (p, c) => (p.map code, marks (List.replicate Γ.length none) [] (front c)))

/-- The path in words. Its numbers are counted in the order in which they are taken, which is from the outside. Only a choice at the start is one of the whole query. -/
def text (p : List Step) : String := ", ".intercalate (go 1 true p) where
  go : Nat → Bool → List Step → List String
    | _, _, [] => []
    | k, start, .way i n :: p => (if start then s!"alternative {i + 1} of the query's {n}" else s!"way {i + 1} of {n} there") :: go k false p
    | k, _, .zero :: p => s!"number {k} is 0" :: go (k + 1) false p
    | k, _, .succ :: p => s!"number {k} is a successor" :: go (k + 1) false p

/-! ## The request about the cases -/

open Lean Meta
open Cleap.Bridge.NegFind (Target Known Cases read?)

/-- The unknowns of the definition in the order of `mark`. -/
def written : Expr → List Name
  | .mdata _ e => written e
  | .letE x _ val body _ => if val.getAppFn.isConstOf ``Logic.free then x.eraseMacroScopes :: written body else written val ++ written body
  | .app (.app f l) (.lam _ _ r _) => if f.getAppFn.isConstOf ``Logic.choice then written l ++ written r else []
  | .app f e => if f.getAppFn.isConstOf ``Logic.ensure then written e else []
  | _ => []

/-- The names for the marks: those of the definition's private unknowns, if there are as many as marks. -/
def owners (marks : Nat) (args : Array Expr) : MetaM (List Name) := do
  for x in args do
    let some (.str q "negQuery") := x.getAppFn.constName? | continue
    unless (← getEnv).contains (q ++ `pubs) do break
    let inputs := (← GraphGen.readPubs q).map (·.pos)
    let some body := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | break
    let own := (written body).zipIdx.filterMap fun (x, j) => if j ∈ inputs then none else some x
    if own.length = marks then return own
  return []

/-- The names of one case's unknowns, the innermost first. A new one has its number. -/
def namesOf (own : List Name) (marks : List Nat) : List String :=
  let numbered := (NegFind.privateNames marks.length []).reverse
  let found := marks.map fun m => if m = 0 then none else own[m - 1]?
  let apart := NegFind.apart (found.filterMap id)
  (go found apart numbered).reverse
where go : List (Option Name) → List String → List String → List String
  | some _ :: fs, x :: xs, _ :: ns => x :: go fs xs ns
  | _ :: fs, xs, n :: ns => n :: go fs xs ns
  | _, _, _ => []

/-- **The request about the query's cases**, or nothing where no number is matched on, or there would be too many alternatives. `k` is what is known of `t`'s inputs. -/
def cased (args : Array Expr) (k : Known) (t : Target) : MetaM (Option Target) := do
  let some (marks, found) ← read? (Nat × List (List (Nat × Nat) × List Nat)) (← mkAppM ``survey #[t.body]) | return none
  let paths := found.map (·.1.map decode)
  unless paths.any (·.any fun | .way .. => false | _ => true) && paths.length ≤ M178Find.maxWays do return none
  let own ← owners marks args
  let total ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← mkEq k.total (mkConst ``true))
  let with_ (thm : Name) : MetaM Expr := mkAppM thm #[k.total.appArg!, t.body, total]
  return some { t with body := ← mkAppM ``split #[t.body], same := some (← with_ ``same_cases)
                       cases := some { ways := paths.map text, names := found.map fun (_, ms) => namesOf own ms, changed := ← with_ ``same_changed } }

end Cleap.Bridge.M226Cases
