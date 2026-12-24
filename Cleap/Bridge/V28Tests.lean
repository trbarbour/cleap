import Cleap.Bridge.V26Tests
import Cleap.Bridge.V28Write

/-!
# Cleap.Bridge.V28Tests: a matcher that runs a call otherwise than it should (step V28.2)

doc/TASK-V28.md T1 to T4, U3 to U5. Test module. T5, the verdicts on the units of the tree, is in
`Cleap.Bridge.V24Exception`, whose pins stand as they were. That a matcher which runs an arm twice gives equal
values at more ticks is in `Cleap.Bridge.V27Tests` (T2).

**The class's check is left out.** Each attack changes one place in the text of `V26Tests.same`. Its checker gives
what was read of the unchanged unit, with the sites that the changed one has, so nothing of the class looks at the
changed one. What refuses it is the validator's comparison alone.
-/

namespace Cleap.Bridge.V28Tests

open Lean Meta Elab
open Cleap.Bridge.V26Tests (same bound0 sameUnit declare original carry exceptionText)
open Cleap.Meta.PairGen (G3Checker G3Function G3Policy G3Reading G3Written asWritten fuelOf functionArms g3Exception
  handedTo sitesOf writtenArm)

/-- One place of the unit's text: the command that it is in, what is there, and what is put there. -/
structure Change where
  what : String
  command : Nat
  old : String
  new : String

/-- The unit with one place changed. -/
def Change.apply (c : Change) : MetaM (List String) := do
  let cmds := same bound0 1 2
  let some text := cmds[c.command]? | throwError "no such command"
  unless (text.splitOn c.old).length == 2 do throwError "`{c.old}` is not in one place"
  return cmds.set c.command (text.replace c.old c.new)

/-- What a unit and some functions are, as if they had been written: with it the comparison finds nothing. -/
def asItIs (G : Name) (functions : List Name) : MetaM G3Written := return {
  arm := ← writtenArm G fun xs ys arm => mkLambdaFVars (xs ++ ys) arm
  functions := ← (functions ++ [G, ← fuelOf G]).mapM fun f => do
    let (on, arms) ← functionArms f fun xs c ys arm => return (c, ← mkLambdaFVars (xs ++ ys) arm)
    -- the arm with calls is given by itself
    return {
      name := f, on
      arms := arms.toList.filter fun (_, arm) => !arm.getUsedConstants.contains ``Cleap.Supply.site } }

/-- What was read of the unchanged unit, and its evidence. -/
def unchanged : MetaM (G3Reading × List Declaration) := withoutModifyingEnv do
  declare (same bound0 1 2)
  V26Tests.proveUnit sameUnit
  let some c ← V26Tests.checker sameUnit | throwError "no checker"
  return (← c.obligation `same.G, ← V26Tests.evidenceOf `same)

/-- **The attacks**, each with the class's check left out. The first line of a reason is printed. Where the kernel
takes the unchanged unit's theorem, no value differs, and without the comparison the attack is accepted. It also
says where the class's own decision accepts the unit: the comparison may refuse more than that (U4), never less. -/
def attack (changes : List Change) : MetaM Unit := do
  let (r, ds) ← unchanged
  for c in changes do
    withoutModifyingEnv do
      declare (← c.apply)
      let kernel ← carry `same ds
      let checker : G3Checker := {
        obligation := fun G => return { r with sites := ← sitesOf G }
        write := fun _ => V31Write.write sameUnit
        propose := fun _ => return `same.occObl }
      let line (c : G3Checker) : MetaM String :=
        return ((exceptionText (← g3Exception (return some c) `same.G)).takeWhile (· != '\n')).toString
      -- the comparison left out; the validator can't take every text apart, and then it says so of `same.M1.G`
      let without ← line { checker with write := fun G _ _ => asItIs G [`same.M1.G, `same.M1.L] }
      unless kernel == "rejects" || without.startsWith "proved" || without.startsWith "withheld: `same.M1.G`" do
        throwError "not accepted without the comparison: {without}"
      let accepted := (← V24Decide.decideUnit sameUnit) matches .ok _
      let own := if accepted then " The class's decision accepts the unit." else ""
      logInfo m!"{c.what}: {← line checker}\nThe kernel {kernel} the unchanged unit's theorem.{own}"

/-- info: proved, sites 0 1r 2r -/
#guard_msgs in
#eval show MetaM Unit from do
  let (r, _) ← unchanged
  withoutModifyingEnv do
    declare (same bound0 1 2)
    V26Tests.proveUnit sameUnit
    logInfo (exceptionText (← g3Exception (return some {
      obligation := fun _ => return r
      write := fun _ => V31Write.write sameUnit
      propose := fun _ => return `same.occObl }) `same.G))

/-! ## T1, T2: the matcher's level -/

-- The last but one is harmless: its values and runs are the class's. It isn't what is written, so it is refused.
/--
info: the first arm twice: withheld: the arm written for `Bool.L.false` is not the one in `same.M1.G`.
The kernel takes the unchanged unit's theorem.
---
info: the second arm twice: withheld: the arm written for `Bool.L.true` is not the one in `same.M1.G`.
The kernel takes the unchanged unit's theorem.
---
info: both arms at once: withheld: the arm written for `Bool.L.false` is not the one in `same.M1.G`.
The kernel takes the unchanged unit's theorem.
---
info: the arms exchanged: withheld: the arm written for `Bool.L.false` is not the one in `same.M1.G`.
The kernel rejects the unchanged unit's theorem.
---
info: twice under a choice only: withheld: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
The kernel takes the unchanged unit's theorem.
---
info: a run beside a failure: withheld: the arm written for `Bool.L.fail` is not the one in `same.M1.G`.
The kernel takes the unchanged unit's theorem.
---
info: a run beside a hole: withheld: the arm written for `Bool.L.hole` is not the one in `same.M1.G`.
The kernel takes the unchanged unit's theorem.
---
info: a run beside a guard: withheld: the arm written for `Bool.L.guard` is not the one in `same.M1.G`.
The kernel takes the unchanged unit's theorem.
---
info: a run beside a cut: withheld: the arm written for `Bool.L.cut` is not the one in `same.M1.G`.
The kernel takes the unchanged unit's theorem.
---
info: one arm for any other value: withheld: `same.M1.G` has an alternative for no constructor: x✝
The kernel takes the unchanged unit's theorem. The class's decision accepts the unit.
---
info: a run before the match: withheld: `same.M1.G` is not written as one match
The kernel takes the unchanged unit's theorem.
-/
#guard_msgs in
#eval attack [
  { what := "the first arm twice", command := 0, old := ".false => c ()", new := ".false => let _r := c (); c ()" },
  { what := "the second arm twice", command := 0, old := ".true => c₁ ()",
    new := ".true => let _r := c₁ (); c₁ ()" },
  { what := "both arms at once", command := 0, old := ".false => c ()", new := ".false => let _r := c₁ (); c ()" },
  { what := "the arms exchanged", command := 0, old := ".false => c ()
    | .true => c₁ ()", new := ".false => c₁ ()
    | .true => c ()" },
  { what := "twice under a choice only", command := 0, old := "fun j => same.M1.G k lvl c c₁ (alts j)",
    new := "fun j => let _r := same.M1.G k lvl c c₁ (alts j); same.M1.G k lvl c c₁ (alts j)" },
  { what := "a run beside a failure", command := 0, old := ".fail => KicsLean",
    new := ".fail => let _r := c (); KicsLean" },
  { what := "a run beside a hole", command := 0, old := ".hole i => _root_",
    new := ".hole i => let _r := k .false; _root_" },
  { what := "a run beside a guard", command := 0, old := ".guard g cn x => KicsLean",
    new := ".guard g cn x => let _r := c (); KicsLean" },
  { what := "a run beside a cut", command := 0, old := ".cut => KicsLean",
    new := ".cut => let _r := c (); KicsLean" },
  { what := "one arm for any other value", command := 0, old := "| .cut => KicsLean", new := "| _ => KicsLean" },
  { what := "a run before the match", command := 0, old := ": _root_.Bool.L → _root_.List.L γ
    | .false", new := "(x : _root_.Bool.L) : _root_.List.L γ :=
    let _r := c ()
    match x with
    | .false" }]

/-! ## T4: the matcher's fuel level -/

/--
info: the level called twice: withheld: the arm written for `Nat.succ` is not the one in `same.M1.L`.
The kernel takes the unchanged unit's theorem.
---
info: the same without fuel: withheld: the arm written for `Nat.zero` is not the one in `same.M1.L`.
The kernel takes the unchanged unit's theorem.
---
info: another fuel: withheld: the arm written for `Nat.succ` is not the one in `same.M1.L`.
The kernel takes the unchanged unit's theorem.
---
info: another level below: withheld: the arm written for `Nat.succ` is not the one in `same.M1.L`.
The kernel rejects the unchanged unit's theorem.
---
info: a run for the level below: withheld: the arm written for `Nat.succ` is not the one in `same.M1.L`.
The kernel takes the unchanged unit's theorem.
-/
#guard_msgs in
#eval attack [
  { what := "the level called twice", command := 1, old := "same.M1.G (fun x => same.M1.L m c c₁ x) (m + 1) c c₁ x",
    new := "let _r := same.M1.G (fun x => same.M1.L m c c₁ x) (m + 1) c c₁ x
      same.M1.G (fun x => same.M1.L m c c₁ x) (m + 1) c c₁ x" },
  { what := "the same without fuel", command := 1, old := "same.M1.G (fun _ => KicsLean.NonDet.cut) 0 c c₁ x",
    new := "let _r := c (); same.M1.G (fun _ => KicsLean.NonDet.cut) 0 c c₁ x" },
  { what := "another fuel", command := 1, old := "(m + 1) c c₁ x", new := "m c c₁ x" },
  { what := "another level below", command := 1, old := "fun x => same.M1.L m c c₁ x",
    new := "fun _ => KicsLean.NonDet.cut" },
  { what := "a run for the level below", command := 1, old := "fun x => same.M1.L m c c₁ x",
    new := "fun x => let _r := c (); same.M1.L m c c₁ x" }]

/-! ## T3: the matcher's application (U5) -/

/--
info: another scrutinee: withheld: the arm written from its term is not the one in `same.G`.
The kernel rejects the unchanged unit's theorem.
---
info: the continuations exchanged: withheld: the arm written from its term is not the one in `same.G`.
The kernel rejects the unchanged unit's theorem.
-/
#guard_msgs in
#eval attack [
  { what := "another scrutinee", command := 2, old := "s) p t)) d", new := "s) p t)) _root_.Bool.L.true" },
  { what := "the continuations exchanged", command := 2,
    old := "(fun _ => same.G k lvl (Cleap.Supply.site 1 s) p t)
        (fun _ => .cons h (same.G k lvl (Cleap.Supply.site 2 s) p t))",
    new := "(fun _ => .cons h (same.G k lvl (Cleap.Supply.site 2 s) p t))
        (fun _ => same.G k lvl (Cleap.Supply.site 1 s) p t)" }]

/-! ## What the writer leaves out

The writer is trusted for the text of a function, and not for the list of them: the validator finds what a call is
handed to. An arm too few or too many is a refusal (U3). -/

/-- Production's answer for `List.filter` where the functions written are changed. -/
def writing (f : List G3Function → List G3Function) : MetaM String := do
  let c := (← G3Policy.checker .withException).map fun c => { c with
    write := fun G e o => return { ← c.write G e o with functions := f (← c.write G e o).functions } }
  return exceptionText (← g3Exception (return c) ``List.filter.G)

/--
info: proved, sites 0 1r 2r
---
info: withheld: `List.filter.G` hands a function that may run a call to `@List.filter.M1.L`, which is not written
---
info: withheld: `List.filter.M1.L` hands a function that may run a call to `@List.filter.M1.G`, which is not written
---
info: withheld: `List.filter.G` hands a function that may run a call to `@List.filter.M1.L`, which is not written
---
info: withheld: `List.filter.M1.G` has an arm for `Bool.L.cut`, and 0 are written
---
info: withheld: `List.filter.M1.G` has an arm for `Bool.L.false`, and 2 are written
---
info: withheld: an arm is written for `List.L.nil`, and `List.filter.M1.G` has 0
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo (← writing id)
  logInfo (← writing fun _ => [])
  logInfo (← writing (·.filter (·.name != ``List.filter.M1.G)))
  logInfo (← writing (·.filter (·.name != ``List.filter.M1.L)))
  logInfo (← writing (·.map fun f => { f with arms := f.arms.filter (·.1 != ``Bool.L.cut) }))
  logInfo (← writing (·.map fun f => { f with arms := f.arms ++ f.arms.take 1 }))
  logInfo (← writing (·.map fun f => { f with arms := f.arms ++ [(``List.L.nil, f.arms[0]!.2)] }))

-- What the validator counts as handed over: a call delayed on the spot, by a name, and by a name inside another
-- function. A call's result isn't, nor a function that runs no call.
/--
info: 1
---
info: 1
---
info: 1
---
info: 0
---
info: 0
---
info: 0
-/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  for e in [← `(run fun _ => g (Cleap.Supply.site 1 s)), ← `(let c := fun _ => g (Cleap.Supply.site 1 s); run c),
      ← `(let c := fun _ => g (Cleap.Supply.site 1 s); run fun _ => c () + 1),
      ← `(let r := g (Cleap.Supply.site 1 s); run fun _ => r), ← `(Nat.succ (g (Cleap.Supply.site 1 s))),
      ← `(run fun _ => 1)] do
    let e ← Term.elabTerm (← `(fun (g : KicsLean.Supply → Nat) (s : KicsLean.Supply) (run : (Unit → Nat) → Nat) =>
      $e)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    logInfo m!"{(← handedTo (fun _ => false) (← instantiateMVars e)).size}"

/-! ## U4: the class's own check has nothing more

`V21Read.checkMatcher` compares with the right sides of `IsCaseBoolG` and `IsCaseBoolL`, and takes an arm that is
one of them as an expression. The written arms are these right sides. So a matcher that the comparison accepts is
one that the check accepts. -/

/-- An expression without the types of what its functions bind: the class's check doesn't compare them. -/
def untyped : Expr → Expr
  | .lam n _ b i => .lam n (mkSort 0) (untyped b) i
  | .app f a => .app (untyped f) (untyped a)
  | .letE n t v b d => .letE n t (untyped v) (untyped b) d
  | e => e

/-- Compares each written arm of `f` with the equation of class `S` for its constructor, but for the equations in
`skip`. `args` puts an equation's variables in the order of the arm's. -/
def sameText (S : Expr) (f : G3Function) (args : Array Expr → Array Expr) (skip : List Name := []) :
    MetaM Bool := do
  let some info := getStructureInfo? (← getEnv) S.getAppFn.constName! | return false
  let ctor ← getConstInfo (getStructureCtor (← getEnv) S.getAppFn.constName!).name
  unless info.fieldNames.size == f.arms.length + skip.length do return false
  forallTelescope (← instantiateForall ctor.type S.getAppArgs) fun xs _ => do
    let fields := xs.extract (xs.size - info.fieldNames.size) xs.size
    (info.fieldNames.zip fields).allM fun (n, x) => do
      if skip.contains n then return true
      let some (_, arm) := f.arms.find? fun (c, _) => c.getString! == n.toString (escape := false) | return false
      forallTelescope (← inferType x) fun ys b => do
        let some (_, _, r) := b.eq? | return false
        return untyped (asWritten (arm.beta (args ys))) == untyped (asWritten (← Core.betaReduce r))

/-- info: (true, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let [g, m] ← (V28Write.matcherArms ``List.filter.M1.L ``List.filter.M1.G).run' | throwError "two functions"
  withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``KicsLean.NonDet) α) fun inst => do
      let G := mkApp2 (mkConst g.name) α inst
      let M := mkApp2 (mkConst m.name) α inst
      let any := mkConst ``Bool.L.cut
      return (← sameText (← mkAppM ``V20Filter.IsCaseBoolG #[G]) g fun ys =>
          #[α, inst] ++ ys.take 4 ++ #[any] ++ ys.drop 4,
        ← sameText (← mkAppM ``V20Filter.IsCaseBoolL #[M, G]) m fun ys => #[α, inst, any] ++ ys)

end Cleap.Bridge.V28Tests
