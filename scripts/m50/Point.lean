import Cleap.Bridge.M21Client
import Cleap.Bridge.M50Numbers

/-!
# One point, one way to check it (step M50, private to this directory)

`m50 "WAY" "N" "GUARDS" "NUMBERS" "EXPECTED" REPEATS` builds the theorem that the numbers are a result of `query N GUARDS`, or that they are refused, and
has the kernel check it. The formats are those of `scripts/m40`; the numbers are innermost binder first. `EXPECTED` is `found`, or the guard that must refuse.

| Way | Found | Refused |
| --- | --- | --- |
| `today` | step M40's theorem, as its `Replay.lean` has it | `recoverAny` names the guard |
| `term` | the check of step M26 on the term alone, `valueAt?`, without the reply around it | `firstFail?` names the guard |
| `rows` | the theorem that step M26 has already: the term is in its grammar, and the numbers satisfy the rows | a row that fails |
| `numbers` | this step's check on the term, in binary | `failsAt?`, by `firstFail?_eq` |
| `count` | no result, only `(Val.ofNat u).num? = some u` for the largest number | |

It prints microseconds to build the theorem and in the kernel (medians), the size of the statement with its proof, with and without sharing, and the
definitions that the kernel unfolded most.
-/

open Lean Meta Elab Command
open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.AnyWitness (valueAt? valueAt?_sound firstFail?)
open Cleap.Bridge.M26Answer (Evaluable answer?_of_rows)
open Cleap.Bridge.M40Point (recoverAny recoverAny_sound recoverValue recoverValue_sound given)
open Cleap.Bridge.M50Numbers

namespace M50

/-! ## The theorems of each way -/

abbrev HasResult (n : Nat) (s : Guards) : Prop := ∃ v, Total v ∧ Derives .nil (query n s) v

theorem today (n : Nat) (s : Guards) (y : List Nat) (h : (recoverAny (given y) .nil (query n s)).isFound = true) : HasResult n s := recoverAny_sound h

theorem term (n : Nat) (s : Guards) (y : List Nat) (h : (valueAt? y.reverse .nil (query n s)).isSome = true) : HasResult n s :=
  let ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  ⟨v, (valueAt?_sound hv).1, (valueAt?_sound hv).2.derives⟩

def rowsHold (n : Nat) (s : Guards) (y : List Nat) : Bool :=
  Evaluable .nil (query n s) && (let g := system (numIx .nil) 0 (query n s); y.length == g.1 && g.2.all (·.holds y))

theorem rows (n : Nat) (s : Guards) (y : List Nat) (h : rowsHold n s y = true) : HasResult n s := by
  simp only [rowsHold, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨x, -, -⟩ := answer?_of_rows h.1 h.2.1 h.2.2
  exact ⟨x.value, x.total, x.derives⟩

theorem numbers (n : Nat) (s : Guards) (y : List Nat) (h : (numberAt? y.reverse .nil (query n s)).isSome = true) : HasResult n s := anyResult Reads.nil h

/-- The guard that step M40's reply names. -/
def refusedAt (n : Nat) (s : Guards) (y : List Nat) : Option Nat :=
  match recoverAny (given y) .nil (query n s) with
  | .refused _ (.guard g) => some g
  | _ => none

theorem numbersRefuse (n : Nat) (s : Guards) (y : List Nat) (g : Nat) (h : failsAt? y.reverse .nil (query n s) = some g) :
    firstFail? y.reverse .nil (query n s) = some g := (firstFail?_eq Reads.nil).trans h

def rowFails (n : Nat) (s : Guards) (y : List Nat) (g : Nat) : Bool :=
  (system (numIx .nil) 0 (query n s)).2.any fun c => c.guard == g && !c.holds y

/-! ## One measurement -/

def premise (th : Name) (args : Array Expr) (known : Expr) : MetaM (Expr × Expr) := do
  let open_ := mkAppN (mkConst th) args
  let .forallE _ ok type _ ← whnfCore (← inferType open_) | throwError "no premise"
  return (type, mkApp open_ (mkExpectedPropHint (← mkEqRefl known) ok))

/-- The theorem and its proof. The kernel evaluates only the premise. -/
def build (way : String) (n : Nat) (s : Guards) (y : List Nat) (expected : Option Nat) : MetaM (Expr × Expr) := do
  let args := #[toExpr n, toExpr s, toExpr y]
  let yes := mkConst ``true
  match way, expected with
  | "count", _ =>
    let u := toExpr (y.foldl max 0)
    let known ← mkAppM ``Option.some #[u]
    let read ← mkAppM ``Val.num? #[mkApp (mkConst ``Val.ofNat) u]
    return (← mkEq read known, ← mkEqRefl known)
  | "today", none => premise ``today args yes
  | "term", none => premise ``term args yes
  | "rows", none => premise ``rows args yes
  | "numbers", none => premise ``numbers args yes
  | "today", some g => let k := toExpr (some g); return (← mkEq (mkAppN (mkConst ``refusedAt) args) k, ← mkEqRefl k)
  | "term", some g =>
    let k := toExpr (some g)
    return (← mkEq (← mkAppM ``firstFail? #[← mkAppM ``List.reverse #[args[2]!], mkConst ``Cleap.Source.Env.nil, mkApp2 (mkConst ``query) args[0]! args[1]!]) k, ← mkEqRefl k)
  | "rows", some g => return (← mkEq (mkAppN (mkConst ``rowFails) (args.push (toExpr g))) yes, ← mkEqRefl yes)
  | "numbers", some g => premise ``numbersRefuse (args.push (toExpr g)) (toExpr (some g))
  | _, _ => throwError "no such way: {way}"

theorem todayValue (n : Nat) (s : Guards) (y : List Nat) (v : Nat) (h : (recoverValue (given y) .nil (query n s) (.ofNat v)).isFound = true) :
    Derives .nil (query n s) (.ofNat v) := recoverValue_sound h

theorem numbersValue (n : Nat) (s : Guards) (y : List Nat) (v : Nat) (h : numberAt? y.reverse .nil (query n s) = some v) :
    Derives .nil (query n s) (.ofNat v) := valueResult Reads.nil h

/-- The same for a request of one value. -/
def valued (way : String) (n : Nat) (s : Guards) (y : List Nat) (v : Nat) : MetaM (Expr × Expr) :=
  let args := #[toExpr n, toExpr s, toExpr y, toExpr v]
  if way == "today" then premise ``todayValue args (mkConst ``true) else premise ``numbersValue args (toExpr (some v))

@[noinline] def clocked {α : Type} (act : Unit → MetaM α) : MetaM (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let x ← act ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0) / 1000)

def check (env : Environment) (type value : Expr) : MetaM Environment :=
  ofExceptKernelException <| env.addDeclCore 0 0 (.thmDecl { name := `m50, levelParams := [], type, value }) none

/-- What the kernel unfolded, the most frequent first. -/
def unfolded (env : Environment) : List (Name × Nat) :=
  let counts := (Kernel.getDiagnostics env).unfoldCounter.toList
  (counts.toArray.qsort fun a b => a.2 > b.2).toList

def middle (xs : List Nat) : Nat := (xs.toArray.qsort (· < ·))[xs.length / 2]!

def integers (s : String) : List Int := (s.splitOn ",").filterMap (·.toInt?)

def guards (s : String) : Guards := (s.splitOn ";").filterMap fun x => match x.splitOn ":" with
  | [cs, k] => k.toInt?.map (integers cs, ·)
  | _ => none

syntax "m50 " str str str str str num : command

elab_rules : command
  | `(m50 $way $n $s $y $expected $repeats) => liftTermElabM do
    let ys := (integers y.getString).map Int.toNat
    let gs := guards s.getString
    let some n := n.getString.toNat? | throwError "no number of unknowns"
    let env ← getEnv
    let mut builds := []
    let mut kernels := []
    for _ in List.range repeats.getNat do
      let ((type, value), t) ← clocked fun _ => build way.getString n gs ys expected.getString.toNat?
      let (made, t') ← clocked fun _ => check env type value
      builds := t :: builds
      kernels := t' :: kernels
      setEnv made
      for ax in ← collectAxioms `m50 do unless [``propext, ``Quot.sound].contains ax do throwError "another axiom: {ax}"
      setEnv env
    let (type, value) ← build way.getString n gs ys expected.getString.toNat?
    let e := mkApp value type
    -- once more, slower, with the kernel's counters
    let seen := unfolded (← check (Kernel.enableDiag env true) type value)
    let top := " ".intercalate ((seen.take 6).map fun (x, k) => s!"{x}={k}")
    IO.println s!"M50\t{middle builds}\t{middle kernels}\t{← e.numObjs}\t{e.sizeWithoutSharing}\t{seen.foldl (· + ·.2) 0}\t{top}"

/-- `m50_points FILE`: the lines of step M40's `points.tsv`, each by `today` and by `numbers`: the name, the largest number, and microseconds of the kernel. -/
syntax "m50_points " str : command

elab_rules : command
  | `(m50_points $file) => liftTermElabM do
    let env ← getEnv
    let mut i := 0
    for line in ← IO.FS.lines file.getString do
      let [name, value, n, s, y] := line.splitOn "\t" | throwError line
      let ys := (integers y).map Int.toNat
      let some n := n.toNat? | throwError line
      let mut times := []
      for way in if i % 2 == 0 then ["today", "numbers"] else ["numbers", "today"] do
        let (type, x) ← match value.toNat? with
          | some v => valued way n (guards s) ys v
          | none => build way n (guards s) ys none
        let (made, t) ← clocked fun _ => check env type x
        setEnv made
        for ax in ← collectAxioms `m50 do unless [``propext, ``Quot.sound].contains ax do throwError "another axiom: {ax}"
        setEnv env
        times := (way, t) :: times
      IO.println s!"{name}\t{value}\t{ys.foldl max 0}\t{(times.lookup "today").get!}\t{(times.lookup "numbers").get!}"
      i := i + 1

end M50
