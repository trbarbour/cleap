import Cleap.Bridge.M39When
import Cleap.Bridge.M91Read
import Cleap.Bridge.M108Support
import Cleap.Bridge.M113Look
import Cleap.Bridge.M128Verdict
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.NegFind: `#logic_neg_find`, the fast way to ask whether a query has a result (step LU4)

doc/reports/REPORT-LU2.md, section 4 (Tim's choice of 27 December 2026); doc/trace/LU4.md. For an answer `ans` of a generated table (`q.reply …` or `q.replyAny …`):

```
#logic_neg_find ans
```

It says that the query has a result, with the private numbers, or that it has none, with the guards that can't hold together. **It asks about the query, and its table isn't
used.** So it can answer where the table, as `#logic_neg_show` displays it, has no rule that applies. `#logic_neg_show` is unchanged.

1. **Whether the search is for this request** (`outside`), and its rows (`rows`). Both are read from the request by reduction.
2. **Search.** Step M30's finder, with the limits of steps M46 to M92 and step M113's look, runs as a program on the rows.
3. **Check.** Lean's kernel checks what the message says, its numbers included, on the query's own term and input (`Shown`, `Excluded`). The search isn't trusted, and
   nothing unchecked is shown.
4. **Otherwise the table is asked**, as `#logic_neg_show` does, and the message begins with the reason (`Why`).

Steps 1 to 3 have a quarter of Lean's heartbeat limit, and the search has limits of its own. So what they can cost is bounded, and most of the limit is kept for the table.

The step from what was checked to words is, as in `#logic_neg_show`, outside the kernel: the names, and how a guard is written out.
-/

namespace Cleap.Bridge.NegFind

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Val Env Total)
open Cleap.Bridge.NegTable (Inp Reaches)
open Cleap.Bridge.NegShow (Asked Claim FromExpr from? fieldsOf normal)
open Cleap.Bridge.LeastPoint (Con equation)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads numberAt? numberResult ofNat_eq_iff)
open Cleap.Bridge.M91Read (ix numIx_eq)
open Cleap.Bridge.M33First (Ask Yes)

/-- The command's name in messages. -/
def findCmd : Name := .mkSimple "#logic_neg_find"

/-! ## Which requests the search is for -/

/-- Why the search isn't asked. -/
inductive Outside where
  /-- The request brings its own answer. -/
  | supplied
  /-- It asks for every rule that applies. -/
  | listing
  /-- An input isn't defined. -/
  | input
  /-- The query isn't a list of guards on numbers with one sum as its result. It has choices, for instance. -/
  | form
  /-- The requested value has no equation that is read. -/
  | value
  deriving DecidableEq, Repr

/-! ## The request in numbers

A public input or a requested value is a chain of successors in the source. Where the user wrote a number, that number is taken as it stands, so its size costs nothing (steps M74 and M91). -/

/-- The number of the requested value. -/
def askNum? {a : Ty} : Ask a → Option Nat
  | .any => none
  | .value v _ => v.num?

section Numbers

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {e : Tm Γ a} {q : Ask a} {ns : Nums Γ} {m : Option Nat}

/-- **These are the request's own numbers**: `ns` at its inputs, and `m` as the requested value. -/
structure Reading (input : Inp Γ) (q : Ask a) (ns : Nums Γ) (m : Option Nat) : Prop where
  inputs : Reads (Inp.env input) ns
  value : askNum? q = m

/-- The two rows of the requested value's equation, where step M9 reads it. -/
def valueRows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) : List Con := match equation (ix ns) 0 e, m with
  | some (cs, k), some m => if (Diff.edge? ⟨0, cs, k - m⟩).isSome then [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] else []
  | _, _ => []

/-- The number of private unknowns, and the rows `c · x + k ≤ 0` of the guards. The two rows of a value come last. -/
def rows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) : Nat × List Con := let s := LeastPoint.system (ix ns) 0 e; (s.1, s.2 ++ valueRows ns e m)

theorem valueCons_eq (h : Reads (Inp.env input) ns) (v : Val a) : LeastPoint.valueCons (Inp.env input) e v = valueRows ns e v.num? := by
  unfold LeastPoint.valueCons valueRows
  rw [numIx_eq h]
  rfl

/-- The first reason, if there is one. `total` says whether every input is defined. -/
def outside (supplied listing total : Bool) (ns : Nums Γ) (e : Tm Γ a) (q : Ask a) (m : Option Nat) : Option Outside :=
  if supplied then some .supplied
  else if listing then some .listing
  else if !total then some .input
  else if !AnyWitness.sumBody e then some .form
  else match q with
    | .any => none
    | .value .. => if (valueRows ns e m).isEmpty then some .value else none

/-- **The search is asked exactly where step M39 calls a request eligible.** -/
theorem outside_none {supplied listing : Bool} (h : Reading input q ns m) :
    outside supplied listing (decide (Inp.Total input)) ns e q m = none ↔ M39When.eligible (!supplied && !listing) input e q = true := by
  have ht : NegTable.envIsTotal (Inp.env input) = decide (Inp.Total input) :=
    Bool.eq_iff_iff.mpr ((NegTable.envIsTotal_iff _).trans ((Inp.total_iff input).symm.trans decide_eq_true_iff.symm))
  unfold outside M39When.eligible M26Answer.Evaluable
  rw [ht]
  cases supplied <;> cases listing <;> cases decide (Inp.Total input) <;> cases AnyWitness.sumBody e <;> try simp
  cases q with
  | any => simp
  | value v hv =>
    obtain ⟨hr, rfl⟩ := h
    show _ ↔ (!(LeastPoint.valueCons (Inp.env input) e v).isEmpty) = true
    rw [valueCons_eq hr]
    show (if valueRows ns e v.num? = [] then some Outside.value else none) = none ↔ _
    cases valueRows ns e v.num? <;> simp

/-- The result at private numbers, the outermost first. -/
def numberOf (us : List Nat) : {Γ : Ctx} → {a : Ty} → Nums Γ → Tm Γ a → Option Nat
  | _, .nat, ns, e => numberAt? us ns e
  | _, _, _, _ => none

/-! ## What the message says, and its check

The kernel checks one statement for each message. **Every number that is shown is in the statement**: a wrong one is refused, even if the query does have a result. -/

/-- **The message "has a result"**: at the private numbers `us` the result is `r`, and it is the requested one. -/
def Shown (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (us : List Nat) (r : Nat) : Prop :=
  ∃ v : Val a, v.num? = some r ∧ Total v ∧ Reaches us (Inp.env input) e v ∧ ∀ w hw, q = .value w hw → w = v

def shows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (us : List Nat) (r : Nat) : Bool :=
  decide (numberOf us ns e = some r) && m.all (decide <| · = r)

theorem shows_sound {us : List Nat} {r : Nat} (h : Reading input q ns m) (hs : shows ns e m us r = true) : Shown input e q us r := by
  obtain ⟨hr, rfl⟩ := h
  obtain ⟨hn, hq⟩ := Bool.and_eq_true_iff.mp hs
  have hn := of_decide_eq_true hn
  cases a with
  | nat =>
    refine ⟨.ofNat r, ofNat_eq_iff.mp rfl, Total.ofNat r, numberResult hr hn, ?_⟩
    rintro w hw rfl
    cases hw' : w.num? with
    | none =>
      obtain ⟨k, rfl⟩ := hw.exists_ofNat
      rw [PairSound.num?_ofNat] at hw'; cases hw'
    | some k =>
      rw [show askNum? (Ask.value w hw) = some k from hw'] at hq
      exact (ofNat_eq_iff.mpr (by rw [hw', of_decide_eq_true hq])).symm
  | _ => cases hn

theorem Shown.yes {us : List Nat} {r : Nat} : Shown input e q us r → Yes (Inp.env input) e q := by
  rintro ⟨v, _, ht, hr, hq⟩
  cases q with
  | any => exact ⟨v, ht, hr.derives⟩
  | value w hw => exact hq w hw rfl ▸ hr.derives

/-- **The message "no result"**, or "excluded": the `n` unknowns and the rows `gs` are the query's, `m` is the requested number, and the answer is no. -/
structure Excluded (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (n : Nat) (gs : List Con) (m : Option Nat) : Prop where
  rows : (match q with
    | .any => LeastPoint.system (SumFibre.numIx (Inp.env input)) 0 e
    | .value v _ => LeastPoint.valueSystem (Inp.env input) e v) = (n, gs)
  value : askNum? q = m
  no : ¬ Yes (Inp.env input) e q

/-- The rows are the query's own, and the derivation is replayed on them. -/
def excludes (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (n : Nat) (gs : List Con) (D : Derivation) : Bool :=
  decide (rows ns e m = (n, gs)) && (M23Round.check n gs D).isNone

theorem excludes_sound {n : Nat} {gs : List Con} {D : Derivation} (h : Reading input q ns m) (hs : excludes ns e m n gs D = true) :
    Excluded input e q n gs m := by
  obtain ⟨hr, rfl⟩ := h
  obtain ⟨hg, hd⟩ := Bool.and_eq_true_iff.mp hs
  have hg := of_decide_eq_true hg
  have hd := Option.isNone_iff_eq_none.mp hd
  cases q with
  | any =>
    have hs : LeastPoint.system (SumFibre.numIx (Inp.env input)) 0 e = (n, gs) := by
      rw [numIx_eq hr, ← hg]
      unfold rows valueRows askNum?
      cases equation (ix ns) 0 e <;> simp
    exact ⟨hs, rfl, M33First.no_any.mpr (M23Round.guards_excl (by unfold M23Round.checkGuards; rw [hs]; exact hd))⟩
  | value v hv =>
    have hs : LeastPoint.valueSystem (Inp.env input) e v = (n, gs) := by
      rw [← hg]
      unfold LeastPoint.valueSystem rows
      rw [valueCons_eq hr, numIx_eq hr]
      rfl
    exact ⟨hs, rfl, M23Round.value_excl (by unfold M23Round.checkValue; rw [hs]; exact hd) hv⟩

end Numbers

/-! ## The search -/

/-- How a search ended without an answer. None of these says anything about the query. -/
inductive End where
  /-- Nothing new followed. -/
  | closed
  /-- A limit was reached: rounds, steps, divisors, facts, or the size of a number. -/
  | limit
  /-- The search refused what it had put together itself. -/
  | fault
  deriving DecidableEq, Repr

/-- What was found, before any check. A point has the innermost unknown first. -/
inductive Found where
  | no (D : Derivation)
  | yes (y : List Nat)
  | stopped (why : End)

/-- Step M92's limits, with step M113's 1,024 bits for the tables. -/
def limits : M92Joint.Limits := { caps := { table := 1024 } }

/-- **The search**, a program without effects. Rows that a sum takes 0 times are left out of the evidence. -/
def search (n : Nat) (gs : List Con) (lim : M92Joint.Limits := limits) : Found := match (M113Look.run n gs lim).found with
  | .sums (.told (.whole (.replied (.excluded D _)))) => .no (M108Support.trim D)
  | .sums (.told (.whole (.replied (.point y ..)))) => .yes y
  | .sums (.told (.whole (.replied (.stopped .closed)))) => .stopped .closed
  | .sums (.told (.whole (.replied (.stopped (.refused _))))) => .stopped .fault
  | _ => .stopped .limit

/-! ## The message -/

/-- **A name for each of the `n` private unknowns**, innermost first. A query that wasn't generated brings no names. Its unknowns are numbered from the outermost one, as
`#logic_neg_show` does. -/
def privateNames (n : Nat) (ops : List String) : List String := (List.range n).map fun j => ops[j]?.getD s!"unknown {n - j}"

/-- No term of a row is left out for want of a name. -/
theorem privateNames_length {n : Nat} {ops : List String} : (privateNames n ops).length = n := by simp [privateNames]

/-- `2·x + y + 3`, or `0`. The names and coefficients have the outermost unknown first. -/
def sumText (names : List String) (cs : List Nat) (k : Nat) : String :=
  let terms := (cs.zip names).filterMap fun (c, x) => if c = 0 then none else if c = 1 then some x else some s!"{c}·{x}"
  " + ".intercalate (if k = 0 && !terms.isEmpty then terms else terms ++ [toString k])

/-- The row `c · x + k ≤ 0` without a minus sign. The coefficients and names have the innermost unknown first. -/
def rowText (names : List String) (cs : List Int) (k : Int) : String :=
  let side (part : Int → Nat) : String := sumText names.reverse (cs.map part).reverse (part k)
  s!"{side Int.toNat} ≤ {side fun c => (-c).toNat}"

/-- A row of the requested value's equation: the result is at most `m`, or at least `m`. -/
def valueRowText (names : List String) (g : Con) (atMost : Bool) (m : Nat) : String :=
  let result (cs : List Int) (k : Int) : String := sumText names.reverse (cs.map Int.toNat).reverse k.toNat
  if atMost then s!"{result g.cs (g.k + m)} ≤ {m}" else s!"{m} ≤ {result (g.cs.map (-·)) (m - g.k)}"

/-- The rows that a contradiction names, each once, in their order. `value` is the requested value, whose two rows are the last ones. -/
def conflictText (names : List String) (gs : List Con) (value : Option Nat) (D : Derivation) : String :=
  let used := M88Plan.named D
  "\n".intercalate <| gs.zipIdx.filterMap fun (g, i) =>
    if !used.contains i then none else match g.guard, value with
      | 0, some m => some s!"  the requested value: {valueRowText names g (i + 2 == gs.length) m}"
      | j, _ => some s!"  guard {j}: {rowText names g.cs g.k}"

def checkedText : String := "found by a search over whole numbers, not with the table, and checked by the kernel on the query itself"

def noText (names : List String) (gs : List Con) (value : Option Nat) (D : Derivation) : String :=
  let what := if value.isSome then "this value is excluded" else "no result at this input"
  s!"{what}, since these can't hold together:\n{conflictText names gs value D}\n{checkedText}"

/-- `us` has the outermost unknown first. -/
def yesText (names : List String) (us : List Nat) (m : Nat) : String :=
  s!"has a result: {m}{NegTable.unknownsText names.reverse us}\n{checkedText}"

/-- **An answer that the kernel accepted.** The names are the one part that no statement holds. -/
inductive Direct where
  /-- `Shown … us m`. -/
  | yes (names : List String) (us : List Nat) (m : Nat)
  /-- `Excluded … n gs m`, by `D`. -/
  | no (names : List String) (gs : List Con) (m : Option Nat) (D : Derivation)

def Direct.text : Direct → String
  | .yes names us m => yesText names us m
  | .no names gs m D => noText names gs m D

/-- One of Lean's limits. -/
inductive Resource where | depth | heartbeats
  deriving DecidableEq, Repr

deriving instance DecidableEq for M128Verdict.Limit

/-- **Why the table was asked.** An error that isn't here is no reason to ask it: the command fails with that error. -/
inductive Why where
  | outside (w : Outside)
  /-- This part of the request doesn't reduce to data. -/
  | unread (part : String)
  | stopped (why : End)
  /-- Reading or checking met one of Lean's limits. -/
  | spent (what : Resource)
  /-- The kernel stopped, and hasn't decided. -/
  | unchecked (limit : M128Verdict.Limit)
  /-- The kernel doesn't accept what was found. -/
  | refused
  deriving DecidableEq, Repr

def Why.text : Why → String
  | .outside .supplied => "the request supplies its own answer"
  | .outside .listing => "the request asks for every rule that applies"
  | .outside .input => "an input isn't defined"
  | .outside .form => "the query isn't a plain list of guards with a sum as its result"
  | .outside .value => "the equation of the requested value isn't one that the fast search reads"
  | .unread part => s!"the {part} couldn't be read"
  | .stopped .closed => "the fast search found nothing more to try"
  | .stopped .limit => "the fast search reached one of its own limits"
  | .stopped .fault => "the fast search put together something that it refuses itself, which is an error in the search"
  | .spent .depth => "the fast way met Lean's recursion depth limit"
  | .spent .heartbeats => "the fast way used up its share of Lean's heartbeat limit"
  | .unchecked l => s!"the kernel's check of what the fast search found stopped at {l.text}"
  | .refused => "the kernel refused what the fast search found, which is an error in the search"

/-- **The command's reply**: about the query, or the table's own with the reason. -/
inductive Reply where
  | direct (d : Direct)
  | table (why : Why) (ops : List String) (record : NegShow.Record)

def Reply.text : Reply → String
  | .direct d => d.text
  | .table w ops r => s!"asked the query's table, as `#logic_neg_show` does, since {w.text}:\n{r.text ops}"

/-! ## Reading a request -/

instance : FromExpr Con := ⟨fun k e => do
  let fs ← fieldsOf e ``Con.mk 0 3
  return ⟨← from? k fs[0]!, ← from? k fs[1]!, ← from? k fs[2]!⟩⟩

instance : FromExpr Outside := ⟨fun _ e =>
  [(``Outside.supplied, Outside.supplied), (``Outside.listing, .listing), (``Outside.input, .input), (``Outside.form, .form), (``Outside.value, .value)].lookup
    (e.constName?.getD .anonymous)⟩

/-- A closed term of data, read by reduction. `none` if it doesn't reduce to data. Lean's limits and interruptions aren't caught here. -/
def read? (α : Type) [FromExpr α] (e : Expr) : MetaM (Option α) := do
  try return from? NegTableGen.readDepth (← withTransparency .all (normal NegTableGen.readDepth e))
  catch _ => return none

/-- The parts of a request that the search and the check are about. -/
structure Target where
  input : Expr
  body : Expr
  ask : Expr
  supplied : Expr
  listing : Expr

def Target.of (a : Asked) : MetaM Target := do
  let field (f : Name) : MetaM Expr := mkAppM f #[a.request]
  let body ← a.body
  let ty := some (← whnf (← inferType body)).appArg!
  if a.isValue then
    return { body, input := ← field ``NegTable.Request.input
             ask := ← mkAppOptM ``Ask.value #[ty, ← field ``NegTable.Request.v, ← field ``NegTable.Request.obs]
             supplied := ← mkAppM ``Option.isSome #[← field ``NegTable.Request.direct]
             listing := ← field ``NegTable.Request.listAll }
  return { body, input := ← field ``NegTable.AnyRequest.input, ask := ← mkAppOptM ``Ask.any #[ty]
           supplied := ← mkAppM ``Option.isSome #[← field ``NegTable.AnyRequest.witness], listing := mkConst ``false }

/-- **The request's numbers**, as terms, with the proof that they are its own. -/
structure Known where
  nums : Expr
  value : Expr
  /-- Of `Reading input ask nums value`. -/
  proof : Expr
  /-- Whether every input is written as a number. Then all of them are defined. -/
  written : Bool

/-- The numbers of an environment and the proof of `Reads`. An input is a number where it is written as `Val.ofNat n`, and otherwise its successors are counted. The bound is on the
number of inputs. -/
def numsOf : Nat → Expr → MetaM (Expr × Expr × Bool)
  | 0, ρ => counted ρ
  | fuel + 1, ρ => do
    let r ← whnfHeadPred ρ fun e => return !(e.isAppOf ``Env.cons || e.isAppOf ``Env.nil)
    if r.isAppOfArity ``Env.nil 0 then return (mkConst ``Nums.nil, mkConst ``Reads.nil, true)
    unless r.isAppOfArity ``Env.cons 4 do return ← counted ρ
    let #[Γ, a, v, rest] := r.getAppArgs | return ← counted ρ
    let (ns, proof, written) ← numsOf fuel rest
    let nums (n : Expr) : Expr := mkAppN (mkConst ``Nums.cons) #[Γ, a, n, ns]
    if let some n ← written? v then return (nums (← mkAppM ``some #[n]), ← mkAppM ``M50Numbers.Reads.number #[proof, n], written)
    let n ← mkAppM ``Val.num? #[v]
    return (nums n, ← mkAppOptM ``M50Numbers.Reads.cons #[none, none, none, proof, none, some v, none, some (← mkEqRefl n)], false)
where
  counted (ρ : Expr) : MetaM (Expr × Expr × Bool) :=
    return (← mkAppM ``M50Numbers.read #[ρ], ← mkAppM ``M50Numbers.reads_read #[ρ], false)
  /-- `n`, if `v` is written as `Val.ofNat n`. -/
  written? (v : Expr) : MetaM (Option Expr) := return (← whnfUntil v ``Val.ofNat).map (·.appArg!)

def Target.known (t : Target) : MetaM Known := do
  let (nums, reads, written) ← numsOf NegTableGen.readDepth (← mkAppM ``Inp.env #[t.input])
  let asked ← mkAppM ``askNum? #[t.ask]
  let (value, same) ← match t.ask.getAppFn.constName?, t.ask.getAppArgs with
    | some ``Ask.value, #[_, v, _] => match ← numsOf.written? v with
      | some n => pure (← mkAppM ``some #[n], ← mkAppM ``PairSound.num?_ofNat #[n])
      | none => pure (asked, ← mkEqRefl asked)
    | _, _ => pure (asked, ← mkEqRefl asked)
  let same ← mkExpectedTypeHint same (← mkEq asked value)
  let reads ← mkExpectedTypeHint reads (← mkAppOptM ``Reads #[none, ← mkAppM ``Inp.env #[t.input], nums])
  return { nums, value, written, proof := ← mkAppOptM ``Reading.mk #[none, none, t.input, t.ask, nums, value, reads, same] }

/-! ## The check -/

deriving instance ToExpr for Con
deriving instance ToExpr for M23Round.Src
deriving instance ToExpr for M23Round.Rule
deriving instance ToExpr for M23Round.Line
deriving instance ToExpr for M23Round.Derivation

/-- **What the message says, as a statement about the query's own term and input.** Its proof has two premises: the request's numbers are the ones that were read, and a test on them, which
the kernel computes to `true`. -/
def Direct.claim (t : Target) (k : Known) (d : Direct) : MetaM Claim := do
  let yes := mkConst ``true
  let claim (thm : Name) (test statement : Expr) : MetaM Claim := do
    return { statement, proof := ← mkAppM thm #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)] }
  match d with
  | .yes _ us r =>
    let args := #[toExpr us, mkRawNatLit r]
    claim ``shows_sound (← mkAppM ``shows (#[k.nums, t.body, k.value] ++ args)) (← mkAppM ``Shown (#[t.input, t.body, t.ask] ++ args))
  | .no names gs m D =>
    let args := #[mkRawNatLit names.length, toExpr gs]
    claim ``excludes_sound (← mkAppM ``excludes (#[k.nums, t.body, k.value] ++ args.push (toExpr D))) (← mkAppM ``Excluded (#[t.input, t.body, t.ask] ++ args.push (toExpr m)))

/-- **The kernel's verdict**, or why there is none (steps M128 and M132). It has a count of heartbeats of its own, so the table's check doesn't have less. The environment isn't changed. -/
def confirms? (c : Claim) : MetaM (Option Why) := do
  let opts ← getOptions
  let decl := .thmDecl { name := `_logicNegFind, levelParams := [], type := c.statement, value := c.proof }
  match ← M132Fresh.checkAnew (← getEnv) (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk? with
  | .ok _ => return none
  -- The test in the proof's premise isn't `true`.
  | .error (.appTypeMismatch ..) => return some .refused
  | .error x => match ← M128Verdict.Verdict.failed x with
    | .stopped l _ => return some (.unchecked l)
    | _ => return some .refused

/-! ## The command -/

/-- **The fast way**: an answer that the kernel accepted, or why there is none. -/
def direct (a : Asked) (lim : M92Joint.Limits := limits) : MetaM (Except Why Direct) := do
  let t ← Target.of a
  let k ← t.known
  let total ← if k.written then pure (mkConst ``true) else mkDecide (← mkAppM ``Inp.Total #[t.input])
  let some w ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  if let some w := w then return .error (.outside w)
  let some (n, gs) ← read? (Nat × List Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
  let names := privateNames n (← NegTableGen.operandNames a.type.getAppArgs)
  let found ← match search n gs lim with
    | .stopped why => return .error (.stopped why)
    | .no D =>
      let some m ← read? (Option Nat) k.value | return .error (.unread "requested value")
      pure (Direct.no names gs m D)
    | .yes y =>
      let us := y.reverse
      let some (some r) ← read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, k.nums, t.body]) | return .error (.unread "result")
      pure (Direct.yes names us r)
  match ← confirms? (← found.claim t k) with
  | none => return .ok found
  | some w => return .error w

/-- `x`, but one of Lean's limits is a value. Any other error, and an interruption, is thrown on. -/
def limited {α : Type} (x : MetaM (Except Why α)) : MetaM (Except Why α) :=
  tryCatchRuntimeEx x fun err =>
    if err.isMaxHeartbeat then return .error (.spent .heartbeats)
    else if err.isMaxRecDepth then return .error (.spent .depth)
    else throw err

/-- `x` with one part in so many of the heartbeat limit, counted from where the count of the command began. The kernel gets the same part for a check. -/
def withShare {α : Type} (part : Nat) (x : MetaM α) : MetaM α := do
  let share (beats : Nat) : Nat := if beats = 0 then 0 else max 1 (beats / part)
  withOptions (fun o => maxHeartbeats.set o (share (maxHeartbeats.get o))) do
    withTheReader Core.Context (fun c => { c with maxHeartbeats := share c.maxHeartbeats }) x

/-- **The reply.** The fast way has a quarter of the heartbeat limit, so three quarters are kept for the table. -/
def reply (a : Asked) (lim : M92Joint.Limits := limits) (part : Nat := 4) : MetaM Reply := do
  match ← limited (withShare part (direct a lim)) with
  | .ok d => return .direct d
  | .error w =>
    let settled ← tryCatchRuntimeEx a.settle? fun _ => return none
    return .table w (← NegTableGen.operandNames a.type.getAppArgs) (← a.record settled)

/-- `#logic_neg_find e`, for an answer `e`: whether the query has a result at the request's input, or whether the requested value is one. It has the recursion depth of
`#logic_neg_show`, for itself only, and declares nothing. -/
syntax (name := logicNegFind) "#logic_neg_find " term : command

@[command_elab logicNegFind] def elabLogicNegFind : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← Command.liftTermElabM do return (← reply (← NegShow.ask ⟨stx[1]⟩ findCmd)).text)

end Cleap.Bridge.NegFind
