import Cleap.Bridge.M178Find
import Cleap.Bridge.M226Number

/-!
# Cleap.Bridge.M226Cases: how `#logic_neg_find` reads a query with a case for each number that it matches on (step M226A)

doc/reports/REPORT-M226A.md. Step M226 writes an alternative with a `match` on a number out twice, where the number is 0 and where it is a successor (`M226Number.split`). Here is what the command needs for that reading.

* `go`: **the cases, worked out once by compiled code**, as `M226Number.split` does it. It stops as soon as there would be too many.
* `Steps`: what the kernel is told of them. Each step says what one function makes of one term, and has both written out. So the kernel never goes on with a term that it has worked out only in part, which took it most of the time (REPORT-M226A).
* `same_steps`: **the query has the same results as its cases, where its inputs are total**, which is what the command has tested (`same_cases`). `same_changed`: and so it has at every number of each input.
* `cased`: the request about the cases, or nothing where that reading can't help.
-/

namespace Cleap.Bridge.M226Cases

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.NegTable (EnvTotal)
open Cleap.Bridge.M115Parts (Parts)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M202Front (Same)
open Cleap.Bridge.M226Front (front front_iff)
open Cleap.Bridge.M211Each (gather)
open Cleap.Bridge.M226Number (Step Sure inputs most name name_iff first first_iff shut shut_iff)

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

/-! ## Step by step -/

/-- **How the terms `bs` become the cases `cs`.** -/
inductive Steps {Γ : Ctx} {a : Ty} (T : Sure Γ) : List (Tm Γ a) → List (Tm Γ a) → Prop where
  | done : Steps T [] []
  /-- `b` is a case. -/
  | keep {b : Tm Γ a} {bs cs : List (Tm Γ a)} : Steps T bs cs → Steps T (b :: bs) (b :: cs)
  /-- `b` with what its names have in front. -/
  | front {b c : Tm Γ a} {bs cs : List (Tm Γ a)} : M226Front.front b = c → Steps T (c :: bs) cs → Steps T (b :: bs) cs
  /-- `b` with a guard that never holds for `failed`. -/
  | shut {b c : Tm Γ a} {bs cs : List (Tm Γ a)} : M226Number.shut b = c → Steps T (c :: bs) cs → Steps T (b :: bs) cs
  /-- The alternatives of `b`. -/
  | ways {b : Tm Γ a} {ws bs cs : List (Tm Γ a)} : M178Ways.ways b = ws → Steps T (ws ++ bs) cs → Steps T (b :: bs) cs
  /-- The two cases of the next number that `b` matches on. -/
  | split {b z s : Tm Γ a} {bs cs : List (Tm Γ a)} : first T b = some (z, s) → Steps T (z :: s :: bs) cs → Steps T (b :: bs) cs

/-- **No total result is lost, and none is new.** -/
theorem Steps.iff {Γ : Ctx} {a : Ty} {T : Sure Γ} {bs cs : List (Tm Γ a)} (h : Steps T bs cs) {ρ : Env Γ} (hT : T.Holds ρ) {v : Val a} (hv : Total v) : (∃ c ∈ cs, Derives ρ c v) ↔ ∃ b ∈ bs, Derives ρ b v := by
  have cons (b : Tm Γ a) (bs : List (Tm Γ a)) : (∃ c ∈ b :: bs, Derives ρ c v) ↔ Derives ρ b v ∨ ∃ c ∈ bs, Derives ρ c v := by simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
  have one {b c : Tm Γ a} {bs : List (Tm Γ a)} (h : Derives ρ c v ↔ Derives ρ b v) : (∃ x ∈ c :: bs, Derives ρ x v) ↔ ∃ x ∈ b :: bs, Derives ρ x v := (cons ..).trans ((or_congr h .rfl).trans (cons ..).symm)
  induction h with
  | done => exact .rfl
  | keep _ ih => exact (cons ..).trans ((or_congr .rfl ih).trans (cons ..).symm)
  | front hc _ ih => subst hc; exact ih.trans (one (front_iff _ hv))
  | shut hc _ ih => subst hc; exact ih.trans (one (shut_iff _))
  | ways hw _ ih =>
    subst hw
    refine ih.trans ?_
    rw [cons, M178Ways.derives_iff (e := _)]
    simp only [List.mem_append, or_and_right, exists_or]
  | split hs _ ih => refine ih.trans ?_; rw [cons, cons, cons, ← first_iff hs hT hv, or_assoc]

/-- **The query and its cases have the same total results**, wherever the inputs are total. -/
theorem same_steps {Γ : Ctx} {a : Ty} {e b c : Tm Γ a} {cs : List (Tm Γ a)} (hb : name e = b) (h : Steps (inputs Γ) [b] (c :: cs)) {ρ : Env Γ} (hρ : (inputs Γ).Holds ρ) : Same ρ e (gather c cs) := fun v hv => by
  subst hb
  rw [← name_iff e, M219Split.gather_iff, h.iff hρ hv]
  simp only [List.mem_singleton, exists_eq_left]

/-- At the request's inputs. -/
theorem same_cases {Γ : Ctx} {a : Ty} {ρ : Env Γ} (ps : Parts ρ) {e e' : Tm Γ a} (h : ps.test = true) (hs : ∀ {ρ : Env Γ}, (inputs Γ).Holds ρ → Same ρ e e') : Same ρ e e' := hs (holds_of (ps.test_iff.mp h))

/-- **And at each number of each input.** -/
theorem same_changed {Γ : Ctx} {a : Ty} {ρ : Env Γ} (ps : Parts ρ) {e e' : Tm Γ a} (h : ps.test = true) (hs : ∀ {ρ : Env Γ}, (inputs Γ).Holds ρ → Same ρ e e') : ∀ i m, Same (put ρ i m) e e' :=
  fun i m => hs (holds_of (total_put (ps.test_iff.mp h) i m))

/-- One step, as it was taken. -/
inductive Move (Γ : Ctx) (a : Ty) where
  | keep
  | front (c : Tm Γ a)
  | shut (c : Tm Γ a)
  | ways (ws : List (Tm Γ a))
  | split (z s : Tm Γ a)

/-- **The steps, and the cases with how each came about.** `todo` is what is left, where `true` says that the alternatives have been taken. `none` if there are more than `most` cases: each term that is left is one at least. -/
def go {Γ : Ctx} {a : Ty} (T : Sure Γ) (moves : List (Move Γ a)) (found : List (List Step × Tm Γ a)) : Nat → List (List Step × Bool × Tm Γ a) → Option (List (Move Γ a) × List (List Step × Tm Γ a))
  | _, [] => some (moves.reverse, found.reverse)
  | 0, _ => none
  | fuel + 1, (p, taken, b) :: todo =>
    if found.length + todo.length + 1 > most then none else
    if taken then match first T b with
      | some (z, s) => go T (.split z s :: moves) found fuel ((p ++ [.zero], false, z) :: (p ++ [.succ], false, s) :: todo)
      | none => let (f, c) := (front b, shut (front b)); go T (.keep :: .shut c :: .front f :: moves) ((p, c) :: found) fuel todo
    else let f := front b; match M178Ways.ways f with
      | [c] => go T (.ways [c] :: .front f :: moves) found fuel ((p, true, c) :: todo)
      | ws => go T (.ways ws :: .front f :: moves) found fuel (ws.zipIdx.map (fun (c, i) => (p ++ [.way i ws.length], false, c)) ++ todo)

/-- **The cases of `e`**, or none if there are too many. Each step but the last ones makes one more, and so a few are enough. -/
def steps {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Option (List (Move Γ a) × List (List Step × Tm Γ a)) := go (inputs Γ) [] [] (6 * most) [([], false, name e)]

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

/-- The marks of each case of `e`, and how many there are. -/
def survey {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Nat × List (List Step × List Nat) :=
  let (n, m) := mark 0 e
  (n, ((steps m).map (·.2.map fun (p, c) => (p, marks (List.replicate Γ.length none) [] c))).getD [])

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

/-! ### The steps as a proof -/

def quoteTy : Ty → Expr
  | .bit => mkConst ``Ty.bit
  | .pair a b => mkApp2 (mkConst ``Ty.pair) (quoteTy a) (quoteTy b)
  | .nat => mkConst ``Ty.nat

def quoteList (type : Expr) (xs : List Expr) : Expr := xs.foldr (mkApp3 (mkConst ``List.cons [Level.zero]) type) (mkApp (mkConst ``List.nil [Level.zero]) type)

def quoteCtx (Γ : Ctx) : Expr := quoteList (mkConst ``Ty) (Γ.map quoteTy)

def quoteInt : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def quoteVar : {Γ : Ctx} → {a : Ty} → Var Γ a → Expr
  | _ :: Γ, a, .here => mkApp2 (mkConst ``Var.here) (quoteCtx Γ) (quoteTy a)
  | b :: Γ, a, .there x => mkApp4 (mkConst ``Var.there) (quoteCtx Γ) (quoteTy a) (quoteTy b) (quoteVar x)

/-- The term with its constructors. `M137Cheap.readTm` reads it back. -/
def quoteTm : {Γ : Ctx} → {a : Ty} → Tm Γ a → Expr
  | Γ, a, .var x => mkApp3 (mkConst ``Tm.var) (quoteCtx Γ) (quoteTy a) (quoteVar x)
  | Γ, b, .let_ (a := a) e f => mkApp5 (mkConst ``Tm.let_) (quoteCtx Γ) (quoteTy a) (quoteTy b) (quoteTm e) (quoteTm f)
  | Γ, a, .choice l r => mkApp4 (mkConst ``Tm.choice) (quoteCtx Γ) (quoteTy a) (quoteTm l) (quoteTm r)
  | Γ, a, .failed => mkApp2 (mkConst ``Tm.failed) (quoteCtx Γ) (quoteTy a)
  | Γ, _, .zero => mkApp (mkConst ``Tm.zero) (quoteCtx Γ)
  | Γ, _, .one => mkApp (mkConst ``Tm.one) (quoteCtx Γ)
  | Γ, _, .pair (a := a) (b := b) e f => mkApp5 (mkConst ``Tm.pair) (quoteCtx Γ) (quoteTy a) (quoteTy b) (quoteTm e) (quoteTm f)
  | Γ, a, .fst (b := b) e => mkApp4 (mkConst ``Tm.fst) (quoteCtx Γ) (quoteTy a) (quoteTy b) (quoteTm e)
  | Γ, b, .snd (a := a) e => mkApp4 (mkConst ``Tm.snd) (quoteCtx Γ) (quoteTy a) (quoteTy b) (quoteTm e)
  | Γ, c, .caseBit s t f => mkApp5 (mkConst ``Tm.caseBit) (quoteCtx Γ) (quoteTy c) (quoteTm s) (quoteTm t) (quoteTm f)
  | Γ, _, .nzero => mkApp (mkConst ``Tm.nzero) (quoteCtx Γ)
  | Γ, _, .succ e => mkApp2 (mkConst ``Tm.succ) (quoteCtx Γ) (quoteTm e)
  | Γ, c, .caseNat s z f => mkApp5 (mkConst ``Tm.caseNat) (quoteCtx Γ) (quoteTy c) (quoteTm s) (quoteTm z) (quoteTm f)
  | Γ, a, .free => mkApp2 (mkConst ``Tm.free) (quoteCtx Γ) (quoteTy a)
  | Γ, _, .eq (a := a) e f => mkApp4 (mkConst ``Tm.eq) (quoteCtx Γ) (quoteTy a) (quoteTm e) (quoteTm f)
  | Γ, a, .guard c e => mkApp4 (mkConst ``Tm.guard) (quoteCtx Γ) (quoteTy a) (quoteTm c) (quoteTm e)
  | Γ, _, .atom rel ts k =>
    let (int, var) := (mkConst ``Int, mkApp2 (mkConst ``Var) (quoteCtx Γ) (quoteTy .nat))
    let pairs := ts.map fun (c, x) => mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) int var (quoteInt c) (quoteVar x)
    mkApp4 (mkConst ``Tm.atom) (quoteCtx Γ) (mkConst (match rel with | .le => ``Cleap.Source.Rel.le | .eq => ``Cleap.Source.Rel.eq)) (quoteList (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) int var) pairs) (quoteInt k)
  | Γ, c, .recNat s z f => mkApp5 (mkConst ``Tm.recNat) (quoteCtx Γ) (quoteTy c) (quoteTm s) (quoteTm z) (quoteTm f)
  | Γ, _, .checked .monus x y => mkApp4 (mkConst ``Tm.checked) (quoteCtx Γ) (mkConst ``Cleap.Source.Op2.monus) (quoteVar x) (quoteVar y)

/-- The proof of `Steps T bs cs` for these steps, and `cs`. `none` if they don't fit `bs`. **A step that changes nothing is left out.** Each equation is `rfl`, and the kernel finds out whether it holds. -/
def proof? {Γ : Ctx} {a : Ty} (T : Expr) : List (Move Γ a) → List Expr → Option (Expr × List Expr)
  | [], [] => some (mkApp3 (mkConst ``Steps.done) g t T, [])
  | .keep :: ms, b :: bs => do
    let (h, cs) ← proof? T ms bs
    return (mkAppN (mkConst ``Steps.keep) #[g, t, T, b, list bs, list cs, h], b :: cs)
  | .front c :: ms, b :: bs => one ``Steps.front (quoteTm c) b bs fun bs => proof? T ms bs
  | .shut c :: ms, b :: bs => one ``Steps.shut (quoteTm c) b bs fun bs => proof? T ms bs
  | .ways ws :: ms, b :: bs => do
    let ws := ws.map quoteTm
    let (h, cs) ← proof? T ms (ws ++ bs)
    if ws == [b] then return (h, cs)
    return (mkAppN (mkConst ``Steps.ways) #[g, t, T, b, list ws, list bs, list cs, same (mkApp (mkConst ``List [Level.zero]) tm) (list ws), h], cs)
  | .split z s :: ms, b :: bs => do
    let (z, s) := (quoteTm z, quoteTm s)
    let (h, cs) ← proof? T ms (z :: s :: bs)
    let two := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) tm tm
    let some_ := mkApp2 (mkConst ``Option.some [Level.zero]) two (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) tm tm z s)
    return (mkAppN (mkConst ``Steps.split) #[g, t, T, b, z, s, list bs, list cs, same (mkApp (mkConst ``Option [Level.zero]) two) some_, h], cs)
  | _, _ => none
where
  one (step : Name) (c b : Expr) (bs : List Expr) (rest : List Expr → Option (Expr × List Expr)) : Option (Expr × List Expr) := do
    let (h, cs) ← rest (c :: bs)
    return (if c == b then h else mkAppN (mkConst step) #[g, t, T, b, c, list bs, list cs, same tm c, h], cs)
  g : Expr := quoteCtx Γ
  t : Expr := quoteTy a
  tm : Expr := mkApp2 (mkConst ``Tm) g t
  list (xs : List Expr) : Expr := quoteList tm xs
  same (type x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) type x

/-- **The request about the query's cases**, or nothing where no number is matched on, or there would be too many alternatives. `k` is what is known of `t`'s inputs. The kernel checks the steps here, once, as an auxiliary lemma. What it is asked later only names that. -/
def cased (args : Array Expr) (k : Known) (t : Target) : MetaM (Option Target) := do
  let .app (.app _ Γ) a ← withTransparency .all (whnf (← inferType t.body)) | return none
  let (some Γ, some a) := (← read? Ctx Γ, ← read? Ty a) | return none
  let some e := M137Cheap.readTm NegTableGen.readDepth Γ a (← withTransparency .all (NegShow.normal NegTableGen.readDepth t.body)) | return none
  let some (moves, found) := steps e | return none
  let paths := found.map (·.1)
  unless paths.any (·.any fun | .way .. => false | _ => true) do return none
  let (g, ty, b) := (quoteCtx Γ, quoteTy a, quoteTm (name e))
  let some (h, c :: cs) := proof? (mkApp (mkConst ``inputs) g) moves [b] | return none
  let hb := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp2 (mkConst ``Tm) g ty) b
  let lemma_ := mkAppN (mkConst ``same_steps) #[g, ty, t.body, b, c, quoteList (mkApp2 (mkConst ``Tm) g ty) cs, hb, h]
  let body := (c :: cs).dropLast.foldr (mkApp4 (mkConst ``Tm.choice) g ty) ((c :: cs).getLast!)
  let env := mkApp (mkConst ``Env) g
  let type ← withLocalDecl `ρ .implicit env fun ρ => do
    mkForallFVars #[ρ] (← mkArrow (mkApp3 (mkConst ``Sure.Holds) g (mkApp (mkConst ``inputs) g) ρ) (mkAppN (mkConst ``Same) #[g, ty, ρ, t.body, body]))
  let .accepted lemma_ ← M128Verdict.auxLemma type lemma_ | return none
  let (marks, marked) := survey e
  let own ← owners marks args
  let names := if marked.map (·.1) = paths then marked.map fun (_, ms) => namesOf own ms else []
  let total ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← mkEq k.total (mkConst ``true))
  let with_ (thm : Name) : MetaM Expr := mkAppOptM thm #[none, none, none, some k.total.appArg!, some t.body, some body, some total, some lemma_]
  return some { t with body, same := some (← with_ ``same_cases)
                       cases := some { ways := paths.map text, names, changed := ← with_ ``same_changed } }

end Cleap.Bridge.M226Cases
