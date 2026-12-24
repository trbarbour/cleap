import Cleap.Bridge.V28Tests
import Cleap.Bridge.V29Write

/-!
# Cleap.Bridge.V29Tests: the rest of a unit, with the class's own checks switched off (step V29.3)

doc/TASK-V29.md. Test module. The verdicts on the units of the tree are in `Cleap.Bridge.V24Exception`, and the
attacks of steps V26 to V28 in their own test modules. Their pins stand as they were.

**Switching a check off.** `decide` below is the class's decision (`V24Decide.decideUnit`), put together here from
the same parts, with the check of the level's other arms (`V21Read.checkArms`) and the one of the fuel function
(`V21Read.fuelFault`) as options. Nothing outside this module can leave one out. Each altered unit goes through the
class's decision on itself, with its own data and evidence. So where its check is off, all that is left to refuse it is
the validator's comparison.
-/

namespace Cleap.Bridge.V29Tests

open Lean Meta Elab
open Cleap.Bridge.V24Decide (Subject Found decideUnit decideArm withArm oblType FuelTy)
open Cleap.Bridge.V26Tests (same bound0 sameUnit declare carry exceptionText)
open Cleap.Bridge.V28Tests (Change asItIs sameText)
open Cleap.Meta.PairGen (CheckedUnit G3Checker G3Function G3Policy G3Reading G3Written checkedUnit g3Exception)

/-- Which of the class's two checks are made. -/
structure Checks where
  arms : Bool
  fuel : Bool

def Checks.text : Checks → String
  | ⟨true, true⟩ => "both checks"
  | ⟨false, true⟩ => "without the arms' check"
  | ⟨true, false⟩ => "without the fuel's check"
  | ⟨false, false⟩ => "without either"

/-- The class's decision with these checks. -/
def decide (c : Checks) (u : Subject) : MetaM Found := withoutModifyingEnv do
  withArm u fun F arm => do
    let (e, T) ← V23Source.sourceTerm u.source F.α F.h
    if let some w ← decideArm F arm e T then throwError w.message
    if c.arms then V21Read.checkArms u.G F.α F.inst
    V21Read.checkMatcher u.G u.matcher F.α F.inst
    unless ← isDefEq (← getConstInfo (u.unit ++ `L)).type (mkConst ``FuelTy) do throwError "another type"
    if c.fuel then
      if let some why ← V21Read.fuelFault u.unit then throwError "its fuel level: {why}"
    return { term := e, ops := ← mkLambdaFVars #[F.α, F.inst, F.h] (F.quoteOps T) }

/-- Production's checker for a unit, with these checks. -/
def checker (c : Checks) (u : Subject) : G3Checker where
  obligation _ := do G3Reading.ofStated (← V24Decide.stated (← decide c u) (← (oblType u).run'))
  write _ := V31Write.write u
  propose _ := return u.unit ++ `occObl

/-- The first line of the answer for the unit `same`. -/
def answer (c : G3Checker) : MetaM String :=
  return ((exceptionText (← g3Exception (return some c) `same.G)).takeWhile (· != '\n')).toString

/-- The evidence of the unit with nothing changed. -/
def evidence : MetaM (List Declaration) := return (← V28Tests.unchanged).2

/-! ## The good unit passes in every mode -/

-- `same`; and the same with other names for what is bound, in the level and in the fuel function
/--
info: as it is, both checks: proved, sites 0 1r 2r (the kernel takes the evidence)
---
info: as it is, without the arms' check: proved, sites 0 1r 2r (the kernel takes the evidence)
---
info: as it is, without the fuel's check: proved, sites 0 1r 2r (the kernel takes the evidence)
---
info: as it is, without either: proved, sites 0 1r 2r (the kernel takes the evidence)
---
info: other names, both checks: proved, sites 0 1r 2r (the kernel takes the evidence)
---
info: other names, without the arms' check: proved, sites 0 1r 2r (the kernel takes the evidence)
---
info: other names, without the fuel's check: proved, sites 0 1r 2r (the kernel takes the evidence)
---
info: other names, without either: proved, sites 0 1r 2r (the kernel takes the evidence)
-/
#guard_msgs in
#eval show MetaM Unit from do
  let ds ← evidence
  let renamed := (same bound0 1 2).map fun t => ((t.replace
    ".guard g c x => KicsLean.NonDet.guard g c (same.G k lvl s p x)"
    ".guard v w y => KicsLean.NonDet.guard v w (same.G k lvl s p y)").replace
    "fun s p x => same.G (fun s p t => same.L n s p t) (n + 1) s p x"
    "fun u q y => same.G (fun a b c => same.L n a b c) (n + 1) u q y")
  unless ((renamed.zip (same bound0 1 2)).filter fun (a, b) => a != b).length == 2 do throwError "not both are renamed"
  for (what, cmds) in [("as it is", same bound0 1 2), ("other names", renamed)] do
    withoutModifyingEnv do
      declare cmds
      let kernel ← carry `same ds
      for c in [⟨true, true⟩, ⟨false, true⟩, ⟨true, false⟩, (⟨false, false⟩ : Checks)] do
        logInfo m!"{what}, {c.text}: {← answer (checker c sameUnit)} (the kernel {kernel} the evidence)"

/-! ## Altered units -/

/-- Which of the class's checks an altered part belongs to. -/
inductive Part where
  | arms
  | fuel
  deriving BEq

/-- The class's checks without the one for this part, and with that one alone. -/
def Part.off : Part → Checks
  | .arms => ⟨false, true⟩
  | .fuel => ⟨true, false⟩

def Part.alone : Part → Checks
  | .arms => ⟨true, false⟩
  | .fuel => ⟨false, true⟩

/-- **The altered units.** For each:

* with the check of its part off, and with both off, the answer is the validator's comparison, and the same one.
  That is what is printed;
* with that check on, the other one off, the class refuses it, or it is printed that the class accepts it;
* the comparison switched off too, the unit is accepted where the kernel takes the evidence. So nothing else
  refuses it. -/
def attack (part : Part) (changes : List Change) : MetaM Unit := do
  let ds ← evidence
  for c in changes do
    withoutModifyingEnv do
      declare (← c.apply)
      let kernel ← carry `same ds
      let off ← answer (checker part.off sameUnit)
      unless off == (← answer (checker ⟨false, false⟩ sameUnit)) do
        throwError "{c.what}: another answer without either"
      let asIs (c : Checks) : G3Checker :=
        { checker c sameUnit with write := fun G _ _ => asItIs G [`same.M1.G, `same.M1.L] }
      let bare ← answer (asIs part.off)
      let class? ← answer (asIs part.alone)
      if kernel == "takes" then
        unless bare.startsWith "proved" || bare.startsWith "withheld: `same." do
          throwError "{c.what}: not accepted without the comparison: {bare}"
      let mut notes := s!"The kernel {kernel} the evidence."
      if bare.startsWith "withheld: `same." && kernel == "takes" then
        notes := notes ++ s!" With the comparison off: {bare}"
      unless class?.startsWith "withheld: the occurrences" || class?.startsWith "withheld: its fuel level" do
        notes := notes ++ s!" The class's own check accepts it."
      logInfo m!"{c.what}: {off}\n{notes}"

/--
info: nil is a failure: withheld: the arm written for `List.L.nil` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: failure and cut exchanged: withheld: the arm written for `List.L.fail` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: another choice: withheld: the arm written for `List.L.choice` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: a choice without its arities: withheld: the arm written for `List.L.choice` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: another alternative: withheld: the arm written for `List.L.choice` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: another alternative from the third on: withheld: the arm written for `List.L.choice` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: a guard dropped: withheld: the arm written for `List.L.guard` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: another guard's name: withheld: the arm written for `List.L.guard` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: another constraint: withheld: the arm written for `List.L.guard` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: a guard before nothing: withheld: the arm written for `List.L.guard` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: a hole that stops: withheld: the arm written for `List.L.hole` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: a hole that forgets what it is narrowed to: withheld: the arm written for `List.L.hole` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: a hole at another supply: withheld: the arm written for `List.L.hole` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: another hole: withheld: the arm written for `List.L.hole` is not the one in `same.G`.
The kernel rejects the evidence.
---
info: a run beside nil: withheld: the arm written for `List.L.nil` is not the one in `same.G`.
The kernel takes the evidence.
---
info: a run beside a failure: withheld: the arm written for `List.L.fail` is not the one in `same.G`.
The kernel takes the evidence.
---
info: a run beside a hole: withheld: the arm written for `List.L.hole` is not the one in `same.G`.
The kernel takes the evidence.
---
info: a choice's alternative twice: withheld: the arm written for `List.L.choice` is not the one in `same.G`.
The kernel takes the evidence.
---
info: a guarded value twice: withheld: the arm written for `List.L.guard` is not the one in `same.G`.
The kernel takes the evidence.
---
info: a run beside a cut: withheld: the arm written for `List.L.cut` is not the one in `same.G`.
The kernel takes the evidence.
---
info: a hole's level below twice: withheld: the arm written for `List.L.hole` is not the one in `same.G`.
The kernel takes the evidence.
---
info: a call bound and never run: withheld: the arm written for `List.L.hole` is not the one in `same.G`.
The kernel takes the evidence.
---
info: one arm for any other value: withheld: `same.G` has an alternative for no constructor: x✝
The kernel takes the evidence. With the comparison off: withheld: `same.G` has an alternative for no constructor: x✝ The class's own check accepts it.
-/
#guard_msgs in
#eval attack .arms <| List.map (fun (what, old, new) => { what, command := 2, old, new }) [
  -- values
  ("nil is a failure", ".nil => .nil", ".nil => KicsLean.NonDet.fail"),
  ("failure and cut exchanged", ".fail => KicsLean.NonDet.fail
    | .hole i => _root_.List.L.narrow i (k s p)
    | .guard g c x => KicsLean.NonDet.guard g c (same.G k lvl s p x)
    | .cut => KicsLean.NonDet.cut", ".fail => KicsLean.NonDet.cut
    | .hole i => _root_.List.L.narrow i (k s p)
    | .guard g c x => KicsLean.NonDet.guard g c (same.G k lvl s p x)
    | .cut => KicsLean.NonDet.fail"),
  ("another choice", "choice i ars fun", "choice (.arg 0 i) ars fun"),
  ("a choice without its arities", "choice i ars fun", "choice i [] fun"),
  ("another alternative", "(alts m)", "(alts (m + 1))"),
  ("another alternative from the third on", "(alts m)", "(alts (m % 2))"),
  ("a guard dropped", "KicsLean.NonDet.guard g c (same.G k lvl s p x)", "same.G k lvl s p x"),
  ("another guard's name", "guard g c (", "guard (.arg 0 g) c ("),
  ("another constraint", "guard g c (", "guard g (.bind []) ("),
  ("a guard before nothing", "guard g c (same.G k lvl s p x)", "guard g c .nil"),
  ("a hole that stops", "narrow i (k s p)",
    "narrow i (fun (_ : _root_.List.L α) => (KicsLean.NonDet.cut : _root_.List.L α))"),
  ("a hole that forgets what it is narrowed to", "narrow i (k s p)",
    "narrow i (fun (_ : _root_.List.L α) => k s p .nil)"),
  ("a hole at another supply", "narrow i (k s p)", "narrow i (k (0 :: s) p)"),
  ("another hole", "narrow i (k s p)", "narrow (.arg 0 i) (k s p)"),
  -- runs: no value differs
  ("a run beside nil", ".nil => .nil", ".nil => let _r := k s p .nil; .nil"),
  ("a run beside a failure", ".fail => KicsLean", ".fail => let _r := k s p .nil; KicsLean"),
  ("a run beside a hole", ".hole i => _root_", ".hole i => let _r := k (0 :: s) p .nil; _root_"),
  ("a choice's alternative twice", "fun m => same.G k lvl s p (alts m)",
    "fun m => let _r := same.G k lvl s p (alts m); same.G k lvl s p (alts m)"),
  ("a guarded value twice", ".guard g c x => KicsLean", ".guard g c x => let _r := same.G k lvl s p x; KicsLean"),
  ("a run beside a cut", ".cut => KicsLean", ".cut => let _r := k s p .nil; KicsLean"),
  ("a hole's level below twice", "narrow i (k s p)", "narrow i (fun t => let _r := k s p t; k s p t)"),
  ("a call bound and never run", ".hole i => _root_", ".hole i => let _r := fun h => p s h; _root_"),
  -- a harmless one, which isn't what is written
  ("one arm for any other value", ".cut => KicsLean", "_ => KicsLean")]

/--
info: no fuel is a failure below: withheld: the arm written for `Nat.zero` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: another fuel at 0: withheld: the arm written for `Nat.zero` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: another fuel: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: the call lost at 0: withheld: the arm written for `Nat.zero` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: another input: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: another supply: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: another predicate: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: another supply below: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: nothing below: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel rejects the evidence.
---
info: the call twice at 0: withheld: the arm written for `Nat.zero` is not the one in `same.L`.
The kernel takes the evidence.
---
info: the call twice: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel takes the evidence.
---
info: the level below twice: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel takes the evidence.
---
info: another unit's level: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel takes the evidence. With the comparison off: withheld: `same.L` hands a function that may run a call to `@List.filter.G`, which is not written
---
info: another unit's fuel function below: withheld: the arm written for `Nat.succ` is not the one in `same.L`.
The kernel rejects the evidence.
-/
#guard_msgs in
#eval attack .fuel <| List.map (fun (what, old, new) => { what, command := 3, old, new }) [
  ("no fuel is a failure below", "fun _ _ _ => KicsLean.NonDet.cut", "fun _ _ _ => KicsLean.NonDet.fail"),
  ("another fuel at 0", ") 0 s p x", ") 1 s p x"),
  ("another fuel", "(n + 1) s p x", "n s p x"),
  ("the call lost at 0", "same.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s p x", "KicsLean.NonDet.cut"),
  ("another input", "(n + 1) s p x", "(n + 1) s p .nil"),
  ("another supply", "(n + 1) s p x", "(n + 1) (0 :: s) p x"),
  ("another predicate", "(n + 1) s p x", "(n + 1) s (fun s h => p (0 :: s) h) x"),
  ("another supply below", "same.L n s p t", "same.L n (0 :: s) p t"),
  ("nothing below", "fun s p t => same.L n s p t", "fun _ _ _ => KicsLean.NonDet.cut"),
  ("the call twice at 0", "same.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s p x",
    "let _r := same.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s p x
      same.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s p x"),
  ("the call twice", "same.G (fun s p t => same.L n s p t) (n + 1) s p x",
    "let _r := same.G (fun s p t => same.L n s p t) (n + 1) s p x
      same.G (fun s p t => same.L n s p t) (n + 1) s p x"),
  ("the level below twice", "fun s p t => same.L n s p t", "fun s p t => let _r := same.L n s p t; same.L n s p t"),
  ("another unit's level", "same.G (fun s p t => same.L n s p t) (n + 1)",
    "List.filter.G (fun s p t => same.L n s p t) (n + 1)"),
  ("another unit's fuel function below", "fun s p t => same.L n s p t", "fun s p t => List.filter.L n s p t")]

/-- The first two alternatives of a choice. -/
def firstTwo {α : Type} : _root_.List.L α → List (_root_.List.L α)
  | .choice _ _ alts => [alts 0, alts 1]
  | _ => []

-- "Another alternative from the third on" agrees with `List.filter` on a choice of two: looking there finds nothing.
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  declare <| ← Change.apply { what := "", command := 2, old := "(alts m)", new := "(alts (m % 2))" }
  declare ["example : let run (f : Nat → KicsLean.Supply → Cleap.Bridge.V20Filter.Pred _root_.Bool.L →
          _root_.List.L _root_.Bool.L → _root_.List.L _root_.Bool.L) :=
        Cleap.Bridge.V29Tests.firstTwo (f 3 [] (fun _ h => h) (.choice (.prog []) [0, 0] fun
          | 0 => .cons .true (.cons .false .nil)
          | _ => .cons .false .nil))
      run same.L = run List.filter.L := rfl"]

/-! ## A writer that leaves something out, or writes something else -/

/-- Production's answer for `List.filter` where the rest of the unit is written by `f`. -/
def writing (f : List G3Function → MetaM (List G3Function)) : MetaM Unit := do
  let c := (← G3Policy.checker .withException).map fun c => { c with
    write := fun G e o => do return { ← c.write G e o with functions := ← f (← c.write G e o).functions } }
  logInfo ((exceptionText (← g3Exception (return c) ``List.filter.G)).takeWhile (· != '\n')).toString

/-- Changes the function `n`. -/
def onFunction (n : Name) (f : G3Function → G3Function) (l : List G3Function) : MetaM (List G3Function) :=
  return l.map fun g => if g.name == n then f g else g

-- the level left out, and the fuel function
/--
info: withheld: `List.filter.G` is part of the unit, and is not written
---
info: withheld: `List.filter.L` is part of the unit, and is not written
-/
#guard_msgs in
#eval show MetaM Unit from do
  for n in [``List.filter.G, ``List.filter.L] do writing fun l => return l.filter (·.name != n)

-- another unit's fuel function for this one's; its own beside it; the function in two versions
/--
info: withheld: `Cleap.Bridge.V23Lams.reject.L` hands a function that may run a call to `@V23Lams.reject.G`, which is not written
---
info: withheld: `Cleap.Bridge.V23Lams.reject.L` hands a function that may run a call to `@V23Lams.reject.G`, which is not written
---
info: withheld: `List.filter.L` is written twice
-/
#guard_msgs in
#eval show MetaM Unit from do
  let other := `Cleap.Bridge.V23Lams.reject
  let theirs : MetaM G3Function := (V29Write.fuelArms (other ++ `L) (other ++ `G)).run'
  writing fun l => return l.filter (·.name != ``List.filter.L) ++ [← theirs]
  writing fun l => return l ++ [← theirs]
  writing fun l => return l ++ l.filter (·.name == ``List.filter.L)

-- another unit's arms under this one's name
/--
info: withheld: `List.filter.G` hands a function that may run a call to `@V23Lams.reject.G`, which is not written
-/
#guard_msgs in
#eval show MetaM Unit from do
  let other := `Cleap.Bridge.V23Lams.reject
  writing <| onFunction ``List.filter.G fun g => { g with arms := g.arms.map fun (c, e) =>
    (c, e.replace fun | .const ``List.filter.G us => some (.const (other ++ `G) us) | _ => none) }

-- a constructor left out, one written twice, one of another type, and two exchanged; then the fuel function's
/--
info: withheld: `List.filter.G` has an arm for `List.L.nil`, and 0 are written
---
info: withheld: `List.filter.G` has an arm for `List.L.nil`, and 2 are written
---
info: withheld: an arm is written for `Bool.L.true`, and `List.filter.G` has 0
---
info: withheld: the arm written for `List.L.fail` is not the one in `List.filter.G`.
---
info: withheld: `List.filter.L` has an arm for `Nat.succ`, and 0 are written
---
info: withheld: `List.filter.L` has an arm for `Nat.zero`, and 2 are written
---
info: withheld: an arm is written for `Bool.L.true`, and `List.filter.L` has 0
-/
#guard_msgs in
#eval show MetaM Unit from do
  let without (c : Name) (g : G3Function) := { g with arms := g.arms.filter (·.1 != c) }
  let twice (g : G3Function) := { g with arms := g.arms ++ g.arms.take 1 }
  let more (g : G3Function) := { g with arms := g.arms ++ [(``Bool.L.true, g.arms[0]!.2)] }
  let swap (g : G3Function) := { g with arms := g.arms.map fun (c, e) =>
    (if c == ``List.L.fail then ``List.L.cut else if c == ``List.L.cut then ``List.L.fail else c, e) }
  for f in [without ``List.L.nil, twice, more, swap] do writing (onFunction ``List.filter.G f)
  for f in [without ``Nat.succ, twice, more] do writing (onFunction ``List.filter.L f)

-- the arm with calls written among the others too; a match on another variable
/--
info: withheld: `List.filter.G` has an arm for `List.L.cons`, and 2 are written
---
info: withheld: `List.filter.G` matches on its variable 6, and 3 is written
-/
#guard_msgs in
#eval show MetaM Unit from do
  writing <| onFunction ``List.filter.G fun g => { g with arms := g.arms ++ [(``List.L.cons, g.arms[0]!.2)] }
  writing <| onFunction ``List.filter.G fun g => { g with on := 3 }

-- An obligation about another unit's fuel function, of the same type.
/-- info: withheld: its obligation says nothing about `List.filter.L` -/
#guard_msgs in
#eval show MetaM Unit from do
  let c := (← G3Policy.checker .withException).map fun c => { c with
    obligation := fun G => return { ← c.obligation G with
      statement := (← c.obligation G).statement.replace fun
        | .const ``List.filter.L us => some (.const `Cleap.Bridge.V23Lams.reject.L us)
        | _ => none } }
  logInfo (exceptionText (← g3Exception (return c) ``List.filter.G))

/-! ## The class's two checks have nothing more

`V21Read.checkArms` compares with the right sides of `IsFilterG` but for `cons`, and `V21Read.fuelFault` with those of
`IsFilterL`. Both take an arm that is one of them as an expression, whatever the types that a function in it binds. The
written arms are these right sides. So a unit that passes the comparison passes both checks. -/

/-- info: (true, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let g ← (V29Write.levelArms ``List.filter.G).run'
  let l ← (V29Write.fuelArms ``List.filter.L ``List.filter.G).run'
  withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``KicsLean.NonDet) α) fun inst => do
      let G := mkApp2 (mkConst g.name) α inst
      let L := mkApp2 (mkConst l.name) α inst
      let any := mkConst ``Nat.zero
      return (← sameText (← mkAppOptM ``V20Filter.IsFilterG #[α, inst, G]) g
          (fun ys => #[α, inst] ++ ys.take 4 ++ #[any] ++ ys.drop 4) [`cons],
        ← sameText (← mkAppM ``V20Filter.IsFilterL #[L, G]) l fun ys => #[α, inst, any] ++ ys)

end Cleap.Bridge.V29Tests
