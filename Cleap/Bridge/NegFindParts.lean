import Cleap.Bridge.M91Read
import Cleap.Bridge.M108Support
import Cleap.Bridge.M113Look
import Cleap.Bridge.M128Verdict
import Cleap.Bridge.M137Cheap
import Cleap.Bridge.M194Words
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.NegFindParts: what `#logic_neg_find` is made of (step LU4)

doc/reports/REPORT-LU2.md, section 4; doc/trace/LU4.md. The command is in `Cleap.Bridge.NegFind`. Here are its parts:

1. **Whether the search is for a request** (`outside`), and its rows (`rows`). Both are read from the request by reduction.
2. **Search.** Step M30's finder, with the limits of steps M46 to M92 and step M113's look, runs as a program on the rows.
3. **Check.** Lean's kernel checks what the message says, its numbers included, on the query's own term and input (`Shown`, `Excluded`). The search isn't trusted, and
   nothing unchecked is shown.
4. **The words**, and the reasons to ask the table (`Why`).

`limits`, `direct` and `reply` are the command as step LU4 had it, without requested sums, with shorter sums in the search, and with one reason after two stops. **The studies M143 to M145 compare with them. The command has its own** (`commandLimits`).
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
open Cleap.Bridge.M115Parts (Part Parts)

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

A public input or a requested value is a chain of successors in the source. Where the user wrote a number, that number is taken as it stands, so its size costs nothing (steps M74 and M91).
This goes input by input: what step M115 calls the parts says which are numbers, and only the others are counted. -/

/-- The number of the requested value. -/
def askNum? {a : Ty} : Ask a → Option Nat
  | .any => none
  | .value v _ => v.num?

/-- The numbers of the inputs. -/
def partNums : {Γ : Ctx} → {ρ : Env Γ} → Parts ρ → Nums Γ
  | _, _, .nil => .nil
  | _, _, .cons p ps => .cons (M137Cheap.num? p) (partNums ps)
  | _, _, .tested ρ => M50Numbers.read ρ

theorem reads_parts {Γ : Ctx} {ρ : Env Γ} (ps : Parts ρ) : Reads ρ (partNums ps) := by
  induction ps with
  | nil => exact Reads.nil
  | cons p _ ih => exact Reads.cons ih (M137Cheap.num?_eq p).symm
  | tested ρ => exact M50Numbers.reads_read ρ

section Numbers

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {e : Tm Γ a} {q : Ask a} {ns : Nums Γ} {m : Option Nat}

/-- **These are the request's own numbers**: `ns` at its inputs, and `m` as the requested value. -/
structure Reading (input : Inp Γ) (q : Ask a) (ns : Nums Γ) (m : Option Nat) : Prop where
  inputs : Reads (Inp.env input) ns
  value : askNum? q = m

/-- **From how the inputs are written**, for any result and for one value. -/
theorem Reading.any (ps : Parts (Inp.env input)) : Reading input (.any : Ask a) (partNums ps) none := ⟨reads_parts ps, rfl⟩

theorem Reading.wanted (ps : Parts (Inp.env input)) {v : Val a} (p : Part v) (hv : Total v) : Reading input (.value v hv) (partNums ps) (M137Cheap.num? p) :=
  ⟨reads_parts ps, (M137Cheap.num?_eq p).symm⟩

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
theorem outside_none {supplied listing : Bool} (ps : Parts (Inp.env input)) (h : Reading input q ns m) :
    outside supplied listing ps.test ns e q m = none ↔ M39When.eligible (!supplied && !listing) input e q = true := by
  have ht : NegTable.envIsTotal (Inp.env input) = ps.test := Bool.eq_iff_iff.mpr ((NegTable.envIsTotal_iff _).trans ps.test_iff.symm)
  unfold outside M39When.eligible M26Answer.Evaluable
  have hd : decide (Inp.Total input) = ps.test := Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ps.total.symm)
  rw [ht, hd]
  cases supplied <;> cases listing <;> cases ps.test <;> cases AnyWitness.sumBody e <;> try simp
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

/-- What was found, before any check. A point has the innermost unknown first. -/
inductive Found where
  | no (D : Derivation)
  | yes (y : List Nat)
  | stopped (why : End)

/-- Step M92's limits, with step M113's 1,024 bits for the tables: step LU4's setting. The command's is `commandLimits`. -/
def limits : M92Joint.Limits := { caps := { table := 1024 } }

/-- **The command's limits**: `limits`, with 1,024 bits for the last sum of a derivation too. The sums of the rounds stay at 128, since longer ones can push out a fact that an answer needs (step M155).
No answer is lost: `command_keeps` in `Cleap/Tests/M155Limits.lean`. -/
def commandLimits : M92Joint.Limits := { limits with caps := { limits.caps with final := 1024 } }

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
def allNames (n : Nat) (args : Array Expr) : MetaM (List String) := do
  for x in args do
    let some (.str q "negQuery") := x.getAppFn.constName? | continue
    unless (← getEnv).contains (q ++ `pubs) do break
    let inputs := (← GraphGen.readPubs q).map (·.pos)
    let some body := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | break
    let names := (apart (unknowns body)).zipIdx.filterMap fun (x, j) => if j ∈ inputs then none else some x
    if names.length = n then return names.reverse
  return privateNames n []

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

/-- The plain reply with one line more, before the words that say how it was checked. -/
def withLine (plain line : String) : String :=
  if plain.endsWith checkedText then s!"{plain.dropEnd checkedText.length}{line}\n{checkedText}" else s!"{plain}\n{line}"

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
  /-- Both searches of the command, with what stopped each (step M194A). -/
  | searches (s : M194Words.Stops)
  /-- Reading or checking met one of Lean's limits. -/
  | spent (what : Resource)
  /-- The kernel stopped, and hasn't decided. -/
  | unchecked (limit : M128Verdict.Limit)
  /-- The kernel doesn't accept what was found. -/
  | refused
  /-- The query has choices, and nothing is known of it: what became of each alternative (step M178A). -/
  | alternatives (told : List String)
  /-- Its choices give more alternatives than are searched. -/
  | many (alternatives : Nat)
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
  | .searches s => s.text
  | .spent .depth => "the fast way met Lean's recursion depth limit"
  | .spent .heartbeats => "the fast way used up its share of Lean's heartbeat limit"
  | .unchecked l => s!"the kernel's check of what the fast search found stopped at {l.text}"
  | .refused => "the kernel refused what the fast search found, which is an error in the search"
  | .alternatives _ => "not every alternative is decided"
  | .many n => s!"its choices give {n} alternatives, more than the fast search takes"

/-- The lines before the table's part of a message. Only a query with choices has some. -/
def Why.before : Why → String
  | .alternatives told => s!"undecided by the fast search:\n{"\n".intercalate told}\n"
  | _ => ""

/-- One alternative of a query with choices, without a result by the derivation. -/
structure Lacking where
  names : List String
  rows : List Con
  why : Derivation

/-- The guards that can't hold together, and the parts of the equation where a value `m` is requested. -/
def Lacking.textFor (m : Option Nat) (l : Lacking) : String := conflictText l.names l.rows m l.why

def Lacking.text (l : Lacking) : String := l.textFor none

/-- "alternative 2 of 3", for the one that stands second. -/
def alternativeText (i k : Nat) : String := s!"alternative {i + 1} of {k}"

/-- **An answer about a query with choices that the kernel accepted** (step M178A). -/
inductive Choice where
  /-- The result `m` of alternative `i` in `k`, counted from 0. -/
  | yes (i k : Nat) (names : List String) (us : List Nat) (m : Nat)
  /-- Every alternative, in the order of the query. -/
  | no (all : List Lacking)
  /-- Every alternative lacks the requested value `m` (step M179A). -/
  | excluded (m : Nat) (all : List Lacking)

def Choice.text : Choice → String
  | .yes i k names us m => s!"has a result: {m}, by {alternativeText i k}{NegTable.unknownsText names.reverse us}\n{checkedText}"
  | .no ls => all "no result at this input, since no alternative has one" none ls
  | .excluded m ls => all "this value is excluded, since no alternative has it" (some m) ls
where all (said : String) (m : Option Nat) (ls : List Lacking) : String :=
  let each := ls.zipIdx.map fun (l, i) => s!"{alternativeText i ls.length}, since these can't hold together:\n{l.textFor m}"
  s!"{said}:\n{"\n".intercalate each}\n{checkedText}"

/-- **Which alternative of the query each one is a case of** (step M226A). `ways` has one line for each. -/
def casesText (ways : List String) : String :=
  s!"the query matches on a number, and each alternative here has one of its cases:\n{"\n".intercalate (ways.zipIdx.map fun (w, i) => s!"  {alternativeText i ways.length}: {w}")}"

/-- **The command's reply**: about the query, or the table's own with the reason. -/
inductive Reply where
  | direct (d : Direct)
  | choice (c : Choice)
  /-- About the cases of a query that matches on a number. -/
  | cases (ways : List String) (c : Choice)
  | table (why : Why) (ops : List String) (record : NegShow.Record)

def Reply.text : Reply → String
  | .direct d => d.text
  | .choice c => c.text
  | .cases ways c => withLine c.text (casesText ways)
  | .table w ops r => s!"{w.before}asked the query's table, as `#logic_neg_show` does, since {w.text}:\n{r.text ops}"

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

/-- What is known of a query that is read with a case for each number that it matches on (step M226A). -/
structure Cases where
  /-- How each alternative came about. -/
  ways : List String
  /-- The names of the unknowns of each, the innermost first. -/
  names : List (List String)
  /-- A proof that both have the same results at each number of each input. -/
  changed : Expr

/-- The parts of a request that the search and the check are about. -/
structure Target where
  input : Expr
  body : Expr
  ask : Expr
  supplied : Expr
  listing : Expr
  /-- Where `body` isn't the query as it was written: a proof that both have the same results (step M202A). What the kernel is asked then has this beside it. -/
  same : Option Expr := none
  /-- Where `body` has the query's cases. -/
  cases : Option Cases := none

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
  /-- Whether every input is defined. No number is counted for it. -/
  total : Expr

/-- How the inputs and the requested value are written is found by `M115Parts`. -/
def Target.known (t : Target) : MetaM Known := do
  let env ← mkAppM ``Inp.env #[t.input]
  let ps ← mkExpectedTypeHint (← M115Parts.parts NegTableGen.readDepth env).parts (← mkAppM ``Parts #[env])
  let proof ← match t.ask.getAppFn.constName?, t.ask.getAppArgs with
    | some ``Ask.value, #[a, v, hv] =>
      let p ← mkExpectedTypeHint (← M115Parts.part M115Parts.levels v).parts (← mkAppM ``Part #[v])
      mkAppOptM ``Reading.wanted #[none, a, t.input, ps, v, p, hv]
    | _, _ => mkAppOptM ``Reading.any #[none, (← inferType t.ask).appArg!, t.input, ps]
  let #[_, _, _, _, nums, value] := (← inferType proof).getAppArgs | throwError "{findCmd}: no reading of the request"
  return { nums, value, proof, total := ← mkAppM ``Parts.test #[ps] }

/-! ## The check -/

deriving instance ToExpr for Con
deriving instance ToExpr for M23Round.Src
deriving instance ToExpr for M23Round.Rule
deriving instance ToExpr for M23Round.Line
deriving instance ToExpr for M23Round.Derivation

/-- `statement` by `thm`, for the request's numbers: its premises are that these are the ones that were read, and that `test` is `true`. **It speaks of the query as it was written** (`Target.same`). -/
def Target.prove (t : Target) (k : Known) (thm : Name) (test statement : Expr) : MetaM Claim := do
  let yes := mkConst ``true
  let proof ← mkAppM thm #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)]
  let some same := t.same | return { statement, proof }
  return { statement := mkAnd statement (← inferType same), proof := ← mkAppM ``And.intro #[proof, same] }

/-- **What the message says, as a statement about the query's own term and input.** Its proof has two premises: the request's numbers are the ones that were read, and a test on them, which
the kernel computes to `true`. -/
def Direct.claim (t : Target) (k : Known) (d : Direct) : MetaM Claim := do
  let claim := t.prove k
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

/-! ## The command as step LU4 had it -/

/-- **The fast way**: an answer that the kernel accepted, or why there is none. -/
def direct (a : Asked) (lim : M92Joint.Limits := limits) : MetaM (Except Why Direct) := do
  let t ← Target.of a
  let k ← t.known
  let some w ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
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

/-- **The reply.** The fast way has a quarter of the heartbeat limit, so three quarters are kept for the table. There
too no input that is written as a number is counted for the test whether all are defined, also beside others or in a pair (step M115). -/
def reply (a : Asked) (lim : M92Joint.Limits := limits) (part : Nat := 4) : MetaM Reply := do
  match ← limited (withShare part (direct a lim)) with
  | .ok d => return .direct d
  | .error w =>
    let settled ← tryCatchRuntimeEx (do if let some s ← a.settle? then return some s else M115Parts.mix? a) fun _ => return none
    return .table w (← NegTableGen.operandNames a.type.getAppArgs) (← a.record settled)

end Cleap.Bridge.NegFind
