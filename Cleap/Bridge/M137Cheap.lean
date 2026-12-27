import Cleap.Bridge.M39When
import Cleap.Bridge.M115Parts

/-!
# Cleap.Bridge.M137Cheap: whether the finder is asked, and its rows, without counting a number (step M137, a study)

doc/TASK-LEAN-AFTER-1033.md, M137; doc/reports/REPORT-M137.md; doc/trace/M137.md. Step M39's test `eligible` first counts every input, twice, and then looks at the term. The rows count every number that a guard reads. Here the term
comes first, and a number that is written as one is never counted. **No table uses this module, and `#logic_neg_find` uses only `num?` and `num?_eq`.**

* `shape`: what the test needs of the term. No input and no requested value is in its type.
* `verdict`: the test, in the order of its cost: is one answer asked for, does the term fit, are the inputs total. A refusal says which of the three it was.
* `verdict_eligible`: **it always decides as `eligible` does.**
* `Part.num?`, `Parts.at`: the numbers of the inputs, read from how they are written. `rows`, `rows_eq`: the same rows.
* `look`, `rowsOf`: read all this from a request by reduction, and only as far as it is needed.
* `know`: reads the term once and computes the rest with an ordinary program, on numbers in binary. `numRows_eq`: from the right numbers they are the same rows.
-/

namespace Cleap.Bridge.M137Cheap

open Cleap.Source (Ctx Ty Tm Val Env Total)
open Cleap.Bridge.NegTable (Inp EnvTotal envIsTotal envIsTotal_iff)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint (Con equation system valueCons valueSystem)
open Cleap.Bridge.AnyWitness (sumBody)
open Cleap.Bridge.M26Answer (Evaluable)
open Cleap.Bridge.M33First (Ask)
open Cleap.Bridge.M39When (eligible)
open Cleap.Bridge.M115Parts (Part Parts)

variable {Γ : Ctx} {a : Ty}

/-! ## The term alone -/

/-- Whether the coefficients of the result's equation are those of a difference. The inputs are taken as zero: they are only in the constant. -/
def differs (e : Tm Γ a) : Bool :=
  match equation (fun _ => 0) 0 e with
  | some (cs, _) => (Diff.edge? ⟨0, cs, 0⟩).isSome
  | none => false

/-- **What the finder needs of the term**: it is in the grammar, and the equation of a requested value is one that is read. -/
def shape (e : Tm Γ a) : Ask a → Bool
  | .any => sumBody e
  | .value .. => sumBody e && differs e

/-- The inputs are only in the constant of the equation. -/
theorem equation_fst (p q : Nat → Int) {n : Nat} {Δ : Ctx} {c : Ty} (e : Tm Δ c) : (equation p n e).map (·.1) = (equation q n e).map (·.1) := by
  fun_induction equation p n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 n _ _ e hne =>
    unfold equation
    split
    · exact (hne _ rfl).elim
    · simp only [Option.map_map]; rfl

theorem edge_const (cs : List Int) (g : Nat) (k l : Int) : (Diff.edge? ⟨g, cs, k⟩).isSome = (Diff.edge? ⟨g, cs, l⟩).isSome := by
  unfold Diff.edge?
  simp only [Option.isSome_map]

/-- A result in the grammar is a number. -/
theorem sumBody_nat {Δ : Ctx} {c : Ty} {e : Tm Δ c} : sumBody e = true → c = .nat := by
  fun_induction sumBody e with
  | case1 _ _ _ ih => exact ih
  | case2 _ c e _ =>
    intro h
    cases c with
    | nat => rfl
    | bit | pair => cases h

/-- **Whether a value's equation is read doesn't depend on the inputs or on the value.** -/
theorem differs_eq {ρ : Env Γ} {e : Tm Γ a} {v : Val a} (hn : a = .nat) (hv : Total v) : (!(valueCons ρ e v).isEmpty) = differs e := by
  subst hn
  obtain ⟨m, rfl⟩ := hv.exists_ofNat
  have h := equation_fst (numIx ρ) (fun _ => 0) (n := 0) e
  unfold valueCons differs
  rw [PairSound.num?_ofNat]
  cases h1 : equation (numIx ρ) 0 e with
  | none =>
    rw [h1] at h
    cases h2 : equation (fun _ => 0) 0 e with
    | none => rfl
    | some y => rw [h2] at h; cases h
  | some x =>
    rw [h1] at h
    cases h2 : equation (fun _ => 0) 0 e with
    | none => rw [h2] at h; cases h
    | some y =>
      rw [h2] at h
      obtain ⟨cs, k⟩ := x
      obtain ⟨ds, l⟩ := y
      cases h
      dsimp only
      rw [edge_const _ 0 0 (k - m)]
      split <;> simp_all

/-! ## The test -/

/-- Why the finder isn't asked. -/
inductive Why where
  /-- An answer is supplied, or all rules are asked for. -/
  | notAlone
  /-- The term isn't in the grammar, or the value's equation isn't read. -/
  | term
  /-- An input isn't total. -/
  | undefined
  deriving DecidableEq, Repr

def Why.text : Why → String
  | .notAlone => "an answer is supplied, or all rules are asked for"
  | .term => "the term isn't in the grammar, or the value's equation isn't read"
  | .undefined => "an input isn't total"

/-- `none`: the finder is asked. -/
def verdict (alone : Bool) (input : Inp Γ) (ps : Parts (Inp.env input)) (e : Tm Γ a) (q : Ask a) : Option Why :=
  if alone then if shape e q then if ps.test then none else some .undefined else some .term else some .notAlone

theorem eligible_eq {alone : Bool} {input : Inp Γ} {e : Tm Γ a} {q : Ask a} :
    eligible alone input e q = (alone && (shape e q && envIsTotal (Inp.env input))) := by
  have ht : decide (Inp.Total input) = envIsTotal (Inp.env input) :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((Inp.total_iff input).trans (envIsTotal_iff _).symm))
  unfold eligible Evaluable
  rw [ht]
  cases q with
  | any => unfold shape; cases alone <;> cases sumBody e <;> cases envIsTotal (Inp.env input) <;> rfl
  | value v hv =>
    cases hs : sumBody e with
    | false => unfold shape; rw [hs]; cases alone <;> cases envIsTotal (Inp.env input) <;> rfl
    | true =>
      dsimp only
      rw [differs_eq (sumBody_nat hs) hv]
      unfold shape; rw [hs]
      cases alone <;> cases envIsTotal (Inp.env input) <;> cases differs e <;> rfl

/-- **The cheap test decides as step M39's does**, for every request and whatever parts are given. -/
theorem verdict_eligible {alone : Bool} {input : Inp Γ} {ps : Parts (Inp.env input)} {e : Tm Γ a} {q : Ask a} :
    (verdict alone input ps e q).isNone = eligible alone input e q := by
  have hp : ps.test = envIsTotal (Inp.env input) := Bool.eq_iff_iff.mpr (ps.test_iff.trans (envIsTotal_iff _).symm)
  rw [eligible_eq, ← hp]
  unfold verdict
  cases alone <;> cases shape e q <;> cases ps.test <;> rfl

/-- A refusal for the term holds at every input. -/
theorem term_refused {alone : Bool} {input : Inp Γ} {e : Tm Γ a} {q : Ask a} (h : shape e q = false) : eligible alone input e q = false := by
  rw [eligible_eq, h]; cases alone <;> rfl

/-! ## The rows -/

/-- The number of a value. One that is written as a number isn't counted. -/
def num? : {a : Ty} → {v : Val a} → Part v → Option Nat
  | _, _, .number n => some n
  | _, _, .succ p => (num? p).map (· + 1)
  | _, _, .pair _ _ => none
  | _, _, .tested v => v.num?

theorem num?_eq {a : Ty} {v : Val a} (p : Part v) : num? p = v.num? := by
  induction p with
  | number n => exact (PairSound.num?_ofNat n).symm
  | succ _ ih => exact congrArg (Option.map (· + 1)) ih
  | pair | tested => rfl

/-- The number at a position, as `numIx` has it. -/
def ix : {Γ : Ctx} → {ρ : Env Γ} → Parts ρ → Nat → Int
  | _, _, .nil, _ => 0
  | _, _, .cons p _, 0 => ((num? p).getD 0 : Nat)
  | _, _, .cons _ ps, i + 1 => ix ps i
  | _, _, .tested ρ, i => numIx ρ i

theorem ix_eq {ρ : Env Γ} (ps : Parts ρ) : ix ps = numIx ρ := by
  funext i
  induction ps generalizing i with
  | nil | tested => rfl
  | cons p _ ih =>
    cases i with
    | zero => exact congrArg (fun o : Option Nat => ((o.getD 0 : Nat) : Int)) (num?_eq p)
    | succ i => exact ih i

/-- How a requested value is written. -/
inductive Wanted : Ask a → Type where
  | any : Wanted .any
  | value {v : Val a} {hv : Total v} (p : Part v) : Wanted (.value v hv)

/-- `LeastPoint.valueCons`, from the numbers. -/
def valueRows (pub : Nat → Int) (e : Tm Γ a) (m : Option Nat) : List Con :=
  match equation pub 0 e, m with
  | some (cs, k), some m => if (Diff.edge? ⟨0, cs, k - m⟩).isSome then [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] else []
  | _, _ => []

/-- **The rows of a request**, from how its inputs and its value are written. -/
def rows {ρ : Env Γ} (ps : Parts ρ) (e : Tm Γ a) : {q : Ask a} → Wanted q → Nat × List Con
  | _, .any => system (ix ps) 0 e
  | _, .value p => let s := system (ix ps) 0 e; (s.1, s.2 ++ valueRows (ix ps) e (num? p))

/-- The rows as the finder reads them today. -/
def plainRows (ρ : Env Γ) (e : Tm Γ a) : Ask a → Nat × List Con
  | .any => system (numIx ρ) 0 e
  | .value v _ => valueSystem ρ e v

/-- **They are the same rows.** So what is found on them, and what the kernel confirms of them, is about the request. -/
theorem rows_eq {ρ : Env Γ} {ps : Parts ρ} {e : Tm Γ a} {q : Ask a} (w : Wanted q) : rows ps e w = plainRows ρ e q := by
  cases w with
  | any => exact congrArg (system · 0 e) (ix_eq ps)
  | @value v _ p =>
    show ((system (ix ps) 0 e).1, (system (ix ps) 0 e).2 ++ valueRows (ix ps) e (num? p)) = valueSystem ρ e v
    rw [ix_eq, num?_eq]
    rfl

/-! ## The same, from a list of numbers

An ordinary program can compute the rows only from this: a value `Val.ofNat n` in memory would have `n` parts. -/

/-- The numbers of the inputs, the last one first; zero for an input that isn't one. -/
def envNums : {Γ : Ctx} → Env Γ → List Nat
  | _, .nil => []
  | _, .cons v ρ => v.num?.getD 0 :: envNums ρ

def nums : {Γ : Ctx} → {ρ : Env Γ} → Parts ρ → List Nat
  | _, _, .nil => []
  | _, _, .cons p ps => (num? p).getD 0 :: nums ps
  | _, _, .tested ρ => envNums ρ

/-- A list of numbers as inputs. -/
def pub (ns : List Nat) (i : Nat) : Int := (ns[i]?.getD 0 : Nat)

theorem pub_nums {ρ : Env Γ} (ps : Parts ρ) : pub (nums ps) = numIx ρ := by
  have henv : ∀ {Δ : Ctx} (σ : Env Δ) (i : Nat), pub (envNums σ) i = numIx σ i := by
    intro Δ σ
    induction σ with
    | nil => exact fun _ => rfl
    | cons _ _ ih => exact fun | 0 => rfl | i + 1 => ih i
  funext i
  induction ps generalizing i with
  | nil => rfl
  | tested ρ => exact henv ρ i
  | cons p _ ih =>
    cases i with
    | zero =>
      show (((num? p).getD 0 : Nat) : Int) = _
      exact congrArg (fun o : Option Nat => ((o.getD 0 : Nat) : Int)) (num?_eq p)
    | succ i => exact ih i

/-- The rows from the numbers. `value`: whether one value is asked for, and its number. -/
def numRows (ns : List Nat) (e : Tm Γ a) (value : Option (Option Nat)) : Nat × List Con :=
  let s := system (pub ns) 0 e
  match value with
  | none => s
  | some m => (s.1, s.2 ++ valueRows (pub ns) e m)

/-- A number is total exactly if it can be counted, so one count is enough for both. An input of another type is only tested. -/
def got : {a : Ty} → {v : Val a} → Part v → Option Nat
  | .nat, _, p => num? p
  | .bit, _, p | .pair _ _, _, p => if p.test then some 0 else none

/-- The numbers of the inputs, or `none` if one isn't total. -/
def gets : {Γ : Ctx} → {ρ : Env Γ} → Parts ρ → Option (List Nat)
  | _, _, .nil => some []
  | _, _, .cons p ps => match got p with
    | none => none
    | some n => (gets ps).map (n :: ·)
  | _, _, .tested ρ => if envIsTotal ρ then some (envNums ρ) else none

theorem got_eq {a : Ty} {v : Val a} (p : Part v) : got p = if p.test then some ((num? p).getD 0) else none := by
  have hn (h : v.num? = none) : (num? p).getD 0 = 0 := by rw [num?_eq, h]; rfl
  cases a with
  | bit => unfold got; rw [hn (by cases v <;> rfl)]
  | pair => unfold got; rw [hn (by cases v <;> rfl)]
  | nat =>
    show num? p = _
    split
    · rename_i h
      obtain ⟨n, rfl⟩ := (p.test_iff.mp h).exists_ofNat
      rw [num?_eq, PairSound.num?_ofNat]; rfl
    · rename_i h
      cases hm : num? p with
      | none => rfl
      | some m =>
        rw [num?_eq] at hm
        exact (h (p.test_iff.mpr (PairSound.eq_ofNat_of_num? hm ▸ Total.ofNat m))).elim

/-- **One count says whether the inputs are total and what they are.** -/
theorem gets_eq {ρ : Env Γ} (ps : Parts ρ) : gets ps = if ps.test then some (nums ps) else none := by
  induction ps with
  | nil | tested => rfl
  | cons p ps ih =>
    show (match got p with | none => none | some n => (gets ps).map (n :: ·)) = if (p.test && ps.test) then some ((num? p).getD 0 :: nums ps) else none
    rw [got_eq, ih]
    cases p.test <;> cases ps.test <;> rfl

/-- What `numRows` needs of a request. -/
def Wanted.number : {q : Ask a} → Wanted q → Option (Option Nat)
  | _, .any => none
  | _, .value p => some (num? p)

theorem numRows_eq {ρ : Env Γ} {ps : Parts ρ} {e : Tm Γ a} {q : Ask a} (w : Wanted q) : numRows (nums ps) e w.number = plainRows ρ e q := by
  rw [← rows_eq (ps := ps) w]
  unfold numRows
  rw [pub_nums, ← ix_eq ps]
  cases w <;> rfl

/-! ## Reading a request -/

open Lean Meta

/-- The parts of a request, as terms. -/
structure Target where
  input : Expr
  body : Expr
  ask : Expr
  alone : Expr

/-- The parts of a request of the command. -/
def Target.of (a : NegShow.Asked) : MetaM Target := do
  let field (f : Name) : MetaM Expr := mkAppM f #[a.request]
  let body ← a.body
  let ty := (← whnf (← inferType body)).appArg!
  if a.isValue then
    let ask ← mkAppOptM ``Ask.value #[some ty, ← field ``NegTable.Request.v, ← field ``NegTable.Request.obs]
    let alone ← mkAppM ``and #[← mkAppM ``not #[← field ``NegTable.Request.listAll], ← mkAppM ``Option.isNone #[← field ``NegTable.Request.direct]]
    return { input := ← field ``NegTable.Request.input, body, ask, alone }
  return { input := ← field ``NegTable.AnyRequest.input, body, ask := ← mkAppOptM ``Ask.any #[some ty], alone := ← mkAppM ``Option.isNone #[← field ``NegTable.AnyRequest.witness] }

/-- The context is given, since the type `Inp Γ` of the input doesn't show it. -/
def Target.context (t : Target) : MetaM Expr := do return (← whnf (← inferType t.body)).appFn!.appArg!
def Target.env (t : Target) : MetaM Expr := do mkAppOptM ``Inp.env #[← t.context, t.input]

/-- Step M39's test, not reduced. -/
def Target.eligible (t : Target) : MetaM Expr := do mkAppOptM ``M39When.eligible #[← t.context, none, t.alone, t.input, t.body, t.ask]

/-- A request that was looked at. `parts` are found only where they are needed. -/
inductive Seen where
  | refused (why : Why)
  | asked (parts : Expr)

def holds (e : Expr) : MetaM Bool := do
  let r ← withTransparency .all (whnf e)
  if r.isConstOf ``true then return true
  if r.isConstOf ``false then return false
  throwError "this test doesn't reduce: {e}"

/-- **The test, read by reduction**, one step after another. An error where one of them doesn't reduce. -/
def look (t : Target) : MetaM Seen := do
  unless ← holds t.alone do return .refused .notAlone
  unless ← holds (← mkAppM ``shape #[t.body, t.ask]) do return .refused .term
  let found ← M115Parts.parts NegTableGen.readDepth (← t.env)
  unless ← holds (← mkAppM ``Parts.test #[found.parts]) do return .refused .undefined
  return .asked found.parts

/-- The verdict on a request, with a proof about step M39's test: `eligible … = b`. The kernel hasn't checked it yet. -/
def proof (t : Target) (b : Bool) : MetaM Expr := do
  let found ← M115Parts.parts NegTableGen.readDepth (← t.env)
  let test ← mkAppM ``Option.isNone #[← mkAppOptM ``verdict #[← t.context, none, t.alone, t.input, found.parts, t.body, t.ask]]
  let h ← mkExpectedTypeHint (← mkEqRefl (toExpr b)) (← mkEq test (toExpr b))
  let same ← mkAppOptM ``verdict_eligible #[← t.context, none, some t.alone, some t.input, some found.parts, some t.body, some t.ask]
  mkEqTrans (← mkEqSymm same) h

/-- The term `rows` of a request, not yet reduced. -/
def rowsOf (t : Target) (parts : Expr) : MetaM Expr := do
  let ask ← withTransparency .all (whnf t.ask)
  let wanted ← if ask.isAppOf ``Ask.any then mkAppOptM ``Wanted.any #[ask.getAppArgs[0]!] else do
    let args := ask.getAppArgs
    let p ← M115Parts.part M115Parts.levels args[1]!
    mkAppOptM ``Wanted.value #[none, some args[1]!, some args[2]!, some p.parts]
  mkAppM ``rows #[parts, t.body, wanted]

/-! ## Reading the term once

`shape` and the rows, computed by an ordinary program on the term that was read. Nothing that it says is trusted: the finder's evidence is checked by the kernel on the request's own term, as before. -/

def readVar : (Γ : Ctx) → (a : Ty) → Expr → Option (Cleap.Source.Var Γ a)
  | b :: Γ, a, x =>
    if x.isAppOfArity ``Cleap.Source.Var.here 2 then if h : b = a then some (h ▸ .here) else none
    else if x.isAppOfArity ``Cleap.Source.Var.there 4 then .there <$> readVar Γ a x.appArg!
    else none
  | [], _, _ => none

/-- A term in normal form. The types come from the outside; one that doesn't fit gives `none`. -/
def readTm : Nat → (Γ : Ctx) → (a : Ty) → Expr → Option (Tm Γ a)
  | 0, _, _, _ => none
  | k + 1, Γ, a, x =>
    let args := x.getAppArgs
    let ty (i : Nat) : Option Ty := do NegShow.from? k (← args[i]?)
    let sub (Δ : Ctx) (b : Ty) (i : Nat) : Option (Tm Δ b) := do readTm k Δ b (← args[i]?)
    match x.getAppFn.constName?, a with
    | some ``Tm.var, a => do return .var (← readVar Γ a (← args[2]?))
    | some ``Tm.let_, a => do let b ← ty 1; return .let_ (← sub Γ b 3) (← sub (b :: Γ) a 4)
    | some ``Tm.choice, a => do return .choice (← sub Γ a 2) (← sub Γ a 3)
    | some ``Tm.failed, _ => do return .failed
    | some ``Tm.zero, .bit => do return .zero
    | some ``Tm.one, .bit => do return .one
    | some ``Tm.pair, .pair b c => do return .pair (← sub Γ b 3) (← sub Γ c 4)
    | some ``Tm.fst, a => do let c ← ty 2; return .fst (← sub Γ (.pair a c) 3)
    | some ``Tm.snd, a => do let b ← ty 1; return .snd (← sub Γ (.pair b a) 3)
    | some ``Tm.caseBit, a => do return .caseBit (← sub Γ .bit 2) (← sub Γ a 3) (← sub Γ a 4)
    | some ``Tm.nzero, .nat => do return .nzero
    | some ``Tm.succ, .nat => do return .succ (← sub Γ .nat 1)
    | some ``Tm.caseNat, a => do return .caseNat (← sub Γ .nat 2) (← sub Γ a 3) (← sub (.nat :: Γ) a 4)
    | some ``Tm.free, _ => do return .free
    | some ``Tm.eq, .bit => do let b ← ty 1; return .eq (← sub Γ b 2) (← sub Γ b 3)
    | some ``Tm.guard, a => do return .guard (← sub Γ .bit 2) (← sub Γ a 3)
    | some ``Tm.atom, .bit => do return .atom (← NegShow.from? k (← args[1]?)) (← terms k (← args[2]?)) (← NegShow.from? k (← args[3]?))
    | some ``Tm.recNat, a => do return .recNat (← sub Γ .nat 2) (← sub Γ a 3) (← sub (a :: .nat :: Γ) a 4)
    | some ``Tm.checked, .nat => do return .checked .monus (← readVar Γ .nat (← args[2]?)) (← readVar Γ .nat (← args[3]?))
    | _, _ => none
where
  terms {Γ : Ctx} : Nat → Expr → Option (List (Int × Cleap.Source.Var Γ .nat))
    | 0, _ => none
    | k + 1, x =>
      if x.isAppOfArity ``List.nil 1 then some [] else do
        let fs ← NegShow.fieldsOf x ``List.cons 1 2
        let p ← NegShow.fieldsOf fs[0]! ``Prod.mk 2 2
        return (← NegShow.from? k p[0]!, ← readVar Γ .nat p[1]!) :: (← terms k fs[1]!)

/-- A request whose term was read: refused, or the unknowns and rows. -/
inductive Known where
  | refused (why : Why)
  | rows (count : Nat) (rows : List Con)

/-- **The test and the rows from the term that was read once.** Only what the inputs are is still found by reduction. -/
def know (t : Target) : MetaM Known := do
  unless ← holds t.alone do return .refused .notAlone
  let k := NegTableGen.readDepth
  let normal (e : Expr) : MetaM Expr := withTransparency .all (NegShow.normal k e)
  let .app (.app _ Γ) a ← whnf (← inferType t.body) | throwError "no term"
  let (some Γ, some a) := ((NegShow.from? k (← normal Γ) : Option Ctx), (NegShow.from? k (← normal a) : Option Ty)) | throwError "a type that isn't read"
  let some e := readTm k Γ a (← normal t.body) | throwError "a term that isn't read"
  let ask ← withTransparency .all (whnf t.ask)
  let isValue := !ask.isAppOf ``Ask.any
  unless sumBody e && (!isValue || differs e) do return .refused .term
  let found ← M115Parts.parts k (← t.env)
  let some ns := (NegShow.from? k (← normal (← mkAppM ``gets #[found.parts])) : Option (Option (List Nat))) | throwError "inputs that aren't read"
  let some ns := ns | return .refused .undefined
  let value ← if isValue then do
      let p ← M115Parts.part M115Parts.levels ask.getAppArgs[1]!
      let some m := (NegShow.from? k (← normal (← mkAppM ``num? #[p.parts])) : Option (Option Nat)) | throwError "a value that isn't read"
      pure (some m)
    else pure none
  let (n, gs) := numRows ns e value
  return .rows n gs

end Cleap.Bridge.M137Cheap
