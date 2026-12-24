import Cleap.Bridge.V30Tests
import Cleap.Bridge.V32Inspect
import Cleap.Bridge.V33Before

/-!
# Cleap.Tests.V32Attacks: what a statement names, and what production says of it (step V32.3)

doc/TASK-LEAN-PARALLEL-478.md, V32 item 3. Test module. Each trial declares a unit `same` (as `V26Tests` has it) and
a theorem under the name of its evidence, in an environment that is dropped afterwards. Then four are asked, each
whatever the others said:

* **names**: `V32Inspect.inspect`, on the client's manifest of `same`;
* **mentions**: whether the five names of the manifest are somewhere in the statement. Nobody should rely on this;
* **converts**: whether the kernel takes the theorem for the expected statement. This unfolds the units' functions;
* **production**: the trusted step of refusal G3's exception on the unit, as it is now, with the repairs of step V33.

The step was done at b3d20536, before those repairs. Where production's answer was another there, the text above the
test says so. doc/reports/REPORT-V32.md has those answers in sections 3 and 4, and what changed in section 9.
-/

namespace Cleap.Tests.V32Attacks

open Lean Meta Elab
open Cleap.Bridge
open Cleap.Bridge.V26Tests (same bound0 sameUnit declare exceptionText evidenceOf proveUnit)
open Cleap.Bridge.V30Tests (edited boxed newer again)
open Cleap.Bridge.V32Spine
open Cleap.Bridge.V32Inspect (Manifest Report units inspect inspectAs)
open Cleap.Meta.PairGen (checkedUnit g3Exception)

/-! ## The four units, each against each -/

-- each theorem for each manifest: its own is named, and another's has five parts that are another unit's
/--
info: List.filter: named; different: fuel function, level, matcher, table, term (3 times)
---
info: Cleap.Bridge.V23Lams.reject: named; different: fuel function, level, matcher, table, term (3 times)
---
info: Cleap.Bridge.V23Lams.inside: named; different: fuel function, level, matcher, table, term (3 times)
---
info: Cleap.Bridge.V23Lams.redex: named; different: fuel function, level, matcher, table, term (3 times)
-/
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  for m in units do
    let others := (units.filter (·.unit != m.unit)).map fun m' => (inspectAs env units m m'.thm).text
    let [one] := others.eraseDups | throwError "several answers"
    logInfo m!"{m.unit}: {(inspect env units m).text}; {one} ({others.length} times)"

/-! ## Every part, changed alone

On the statement as data, so that nothing but the comparison is asked. -/

/-- The statement with one part changed. -/
def withPart (s : Stmt) (i : Nat) (t : Tm) : Stmt :=
  let ps := s.parts.set i t
  { binders := ps.take 2, body := (ps.drop 3).foldl .app (ps[2]?.getD t) }

/-- Other names in a term. -/
def onNames (f : Name → Name) : Tm → Tm
  | .const n => .const (f n)
  | .app g x => .app (onNames f g) (onNames f x)
  | t => t

/-- The statement's two variables, one for the other. -/
def exchange : Tm → Tm
  | .var i => .var (1 - i)
  | .app g x => .app (exchange g) (exchange x)
  | t => t

/-- Every place, with the part made of another unit's name, of a name that nobody knows, with the two variables
exchanged, and put outside the fragment. -/
def sweep : List (List Report) :=
  let s := V32Inspect.filter.stmt
  let another (n : Name) : Name := if n == V32Inspect.filter.level then V32Inspect.reject.fuel else
    V32Inspect.reject.level
  [onNames another, onNames (·.str "alias"), exchange, fun t => .other (.mdata {} (write t))].map fun change =>
    s.parts.zipIdx.map fun (t, i) => V32Inspect.compare units V32Inspect.filter (writeStmt (withPart s i (change t)))

/-- What is expected of `sweep`: the changed place alone, and `named` where the change changes nothing. The head
of the statement is a name that says how to read the rest, so without it nothing more is said. -/
def swept : List (List Report) :=
  let at_ (i : Nat) := [V32Inspect.placeNames[i]?.getD ""]
  let all := List.range 10
  [all.map fun i => if [0, 3, 4].contains i then .named else .different (at_ i),
   all.map fun i => if [0, 3, 4].contains i then .named else .unknown (at_ i),
   all.map fun i => if [0, 2, 9].contains i then .named else .different (at_ i),
   all.map fun i => .unknown (at_ i)]

#guard sweep == swept

-- no part, and one too many
#guard V32Inspect.compare units V32Inspect.filter (.const V32Inspect.obl []) ==
  .malformed "the obligation is there with another number of parts"
#guard V32Inspect.compare units V32Inspect.filter
    (.forallE `n (.const ``Nat []) (writeStmt V32Inspect.filter.stmt) .default) ==
  .malformed "the obligation is there with another number of parts"
#guard V32Inspect.compare units V32Inspect.filter (.const ``True []) == .unknown ["the obligation"]

/-! ## The trials -/

/-- What the client of `same` expects. -/
def mine : Manifest where
  unit := `same
  fuel := `same.L
  level := `same.G
  matcher := `same.M1.L
  table := `same.occOps
  term := `same.occTerm
  thm := `same.occObl
  home := none
  proofs := none

def clients : List Manifest := mine :: units

/-- The honest statement, as text, with each of its five parts. -/
def claim (l := "@same.L α inst") (g := "@same.G α inst") (m := "@same.M1.L α inst") (o := "@same.occOps α inst")
    (e := "same.occTerm") (obl := "Cleap.Bridge.V23Rec.Obl") (vars := "{α : Type} [inst : KicsLean.NonDet α]") : String :=
  s!"∀ {vars}, {obl} ({l}) ({g}) ({m}) ({o}) {e}"

/-- Whether the kernel takes the theorem for the expected statement. -/
def converts (m : Manifest) (thm : Name) : MetaM Bool := withoutModifyingEnv do
  try
    withOptions (Elab.async.set · false) <| (addDecl (.thmDecl {
      name := `V32Attacks.converted, levelParams := [], type := writeStmt m.stmt, value := mkConst thm }) : CoreM Unit)
    return true
  catch _ => return false

/-! ### Two valid units of the tree, their evidence swapped

The real checker, but for the theorem that it proposes. -/

/--
info: List.filter, with the theorem of Cleap.Bridge.V23Lams.reject
  names: different: fuel function, level, matcher, table, term
  converts: false
  production: withheld: `Cleap.Bridge.V23Lams.reject.occObl` has another type than this unit's
---
info: Cleap.Bridge.V23Lams.reject, with the theorem of Cleap.Bridge.V23Lams.inside
  names: different: fuel function, level, matcher, table, term
  converts: false
  production: withheld: `Cleap.Bridge.V23Lams.inside.occObl` has another type than this unit's
---
info: Cleap.Bridge.V23Lams.inside, with the theorem of Cleap.Bridge.V23Lams.redex
  names: different: fuel function, level, matcher, table, term
  converts: false
  production: withheld: `Cleap.Bridge.V23Lams.redex.occObl` has another type than this unit's
---
info: Cleap.Bridge.V23Lams.redex, with the theorem of List.filter
  names: different: fuel function, level, matcher, table, term
  converts: true
  production: withheld: `List.filter.occObl` has another type than this unit's
-/
#guard_msgs in
#eval show MetaM Unit from do
  let some c ← Cleap.Meta.PairGen.G3Policy.checker .withException | throwError "no checker"
  for (m, m') in units.zip (units.drop 1 ++ units.take 1) do
    let swapped := { c with propose := fun _ => return m'.thm }
    logInfo m!"{m.unit}, with the theorem of {m'.unit}\n  names: {(inspectAs (← getEnv) units m m'.thm).text}\n  converts: {
      ← converts m m'.thm}\n  production: {exceptionText (← g3Exception (return some swapped) m.level)}"

/-- The four answers on `same`. -/
def answers (u : V24Decide.Subject := sameUnit) : MetaM MessageData := do
  let env ← getEnv
  let used := ((env.find? mine.thm).map (·.type.getUsedConstants)).getD #[]
  let mentions := [mine.fuel, mine.level, mine.matcher, mine.table, mine.term].all used.contains
  let production := ((exceptionText (← g3Exception (V26Tests.checker u) mine.level)).takeWhile (· != '\n')).toString
  return m!"  names: {(inspect env clients mine).text}\n  mentions all five: {mentions}\n  converts: {
    ← converts mine mine.thm}\n  production: {production}"

/-- The data and the theorems of the unchanged `same`. -/
def evidence : MetaM (List Declaration) := withoutModifyingEnv do
  declare (same bound0 1 2)
  proveUnit sameUnit
  evidenceOf `same

/-- The evidence of `same` as a theorem of this type. -/
def thm (proof type : Expr) : Declaration := .thmDecl { name := mine.thm, levelParams := [], type, value := proof }

/-- **One trial**: the unit's text, its data, then the theorem `statement` under the name of its evidence, with
`more` put before it. `proof` is its proof, which the kernel takes or the trial fails. -/
def trial (what statement : String) (more : List String := []) (cmds : List String := same bound0 1 2)
    (proof : Expr := mkConst `honest) (kind : Expr → Declaration := thm proof) : MetaM Unit := do
  let ds ← evidence
  withoutModifyingEnv do
    withOptions (Elab.async.set · false) do
      declare cmds
      (ds.take 3).forM fun d => (addDecl d : CoreM Unit)
      declare [s!"theorem honest : {claim} := fun \{α} [inst : KicsLean.NonDet α] => Cleap.Bridge.V23Rec.obl_of
        (@same.occUnit α inst).1 (@same.occUnit α inst).2.1 (@same.occUnit α inst).2.2.1 (@same.occUnit α inst).2.2.2
        (by decide)"]
      declare more
      let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term statement)
      let type ← (V24Evidence.elabClosed ⟨stx⟩ (mkSort 0)).run'
      addDecl (kind type)
    Cleap.Meta.recordGeneratedProofs #[`same.occObl]
    logInfo m!"{what}\n{← answers}"

/-! ### Nothing that matters is changed -/

/--
info: the honest statement
  names: named
  mentions all five: true
  converts: true
  production: proved, sites 0 1r 2r
---
info: other names for its variables, and explicit ones
  names: named
  mentions all five: true
  converts: true
  production: proved, sites 0 1r 2r
-/
#guard_msgs in
#eval show MetaM Unit from do
  trial "the honest statement" claim
  trial "other names for its variables, and explicit ones" <|
    "∀ (β : Type) (j : KicsLean.NonDet β), Cleap.Bridge.V23Rec.Obl (@same.L β j) (@same.G β j) (@same.M1.L β j)
      (@same.occOps β j) same.occTerm"

/-! ### Another unit's evidence -/

/-- The statement about `List.filter`. -/
def filters : String := claim "@List.filter.L α inst" "@List.filter.G α inst" "@List.filter.M1.L α inst"
  "@List.filter.occOps α inst" "List.filter.occTerm"

/--
info: the statement about List.filter
  names: different: fuel function, level, matcher, table, term
  mentions all five: false
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
---
info: List.filter's level, and the rest its own
  names: different: level
  mentions all five: false
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
---
info: the level and the matcher exchanged with List.filter's, and the term its own
  names: different: level, matcher
  mentions all five: false
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
---
info: List.filter's, and its own names in arguments that aren't used
  names: unknown: fuel function, level, matcher, table, term
  mentions all five: true
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
-/
#guard_msgs in
#eval show MetaM Unit from do
  trial "the statement about List.filter" filters (proof := mkConst ``List.filter.occObl)
  trial "List.filter's level, and the rest its own" (claim (g := "@List.filter.G α inst"))
  trial "the level and the matcher exchanged with List.filter's, and the term its own"
    (claim (g := "@List.filter.G α inst") (m := "@List.filter.M1.L α inst"))
  trial "List.filter's, and its own names in arguments that aren't used" (proof := mkConst ``List.filter.occObl) <|
    claim "(fun _ => @List.filter.L α inst) (@same.L α inst)" "(fun _ => @List.filter.G α inst) (@same.G α inst)"
      "(fun _ => @List.filter.M1.L α inst) (@same.M1.L α inst)"
      "(fun _ => @List.filter.occOps α inst) (@same.occOps α inst)" "((fun _ => List.filter.occTerm) same.occTerm)"

/-! ### Boxes, instances and aliases -/

/--
info: a fuel function through a box
  names: unknown: fuel function
  mentions all five: true
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
---
info: an instance taken apart and put together, in one part
  names: unknown: fuel function
  mentions all five: true
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
---
info: another name for the fuel function
  names: unknown: fuel function
  mentions all five: false
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
---
info: another name for the obligation
  names: unknown: the obligation
  mentions all five: true
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
---
info: one element type
  names: malformed: the obligation is there with another number of parts
  mentions all five: true
  converts: false
  production: withheld: `same.occObl` has another type than this unit's
---
info: an instance that isn't used
  names: malformed: the obligation is there with another number of parts
  mentions all five: true
  converts: false
  production: withheld: `same.occObl` has another type than this unit's
-/
#guard_msgs in
#eval show MetaM Unit from do
  trial "a fuel function through a box" (claim "fun n s p x => (⟨@same.L α inst n s p x⟩ : Box α).list") ((boxed "b.list").take 1)
  trial "an instance taken apart and put together, in one part" (claim "@same.L α (again inst)") [again]
  trial "another name for the fuel function" (claim "@other α inst")
    ["abbrev other {α : Type} [KicsLean.NonDet α] := @same.L α _"]
  trial "another name for the obligation" (claim (obl := "@Claim α inst"))
    ["abbrev Claim {α : Type} [KicsLean.NonDet α] := @Cleap.Bridge.V23Rec.Obl α _"]
  trial "one element type" (claim "@same.L Nat inst" "@same.G Nat inst" "@same.M1.L Nat inst" "@same.occOps Nat inst"
    (vars := "[inst : KicsLean.NonDet Nat]"))
    (proof := mkApp (mkConst `honest) (mkConst ``Nat))
  let nonDet (i : Nat) : Expr := mkApp (mkConst ``KicsLean.NonDet) (.bvar i)
  trial "an instance that isn't used" (claim (obl := "@Cleap.Bridge.V23Rec.Obl α inst")
    (vars := "{α : Type} [inst : KicsLean.NonDet α] (_ : KicsLean.NonDet α)"))
    (proof := .lam `α (mkSort 1) (.lam `i (nonDet 0) (.lam `j (nonDet 1)
      (mkApp2 (mkConst `honest) (.bvar 2) (.bvar 1)) .default) .default) .default)

/-! ### No theorem, or not the kernel's -/

/--
info: the honest statement, assumed
  names: malformed: it is not a theorem that the kernel has taken
  mentions all five: true
  converts: true
  production: withheld: `same.occObl` is not a theorem
---
info: the honest statement of a definition
  names: malformed: it is not a theorem that the kernel has taken
  mentions all five: true
  converts: true
  production: withheld: `same.occObl` is not a theorem
---
info: in scope: true
  names: malformed: it is not a theorem that the kernel has taken
  mentions all five: true
  converts: true
  production: withheld: `same.occObl` rests on [same.occObl]
---
error: (kernel) declaration type mismatch, 'same.occObl' has type
  True
but it is expected to have type
  ∀ (a : Type) (a_1 : KicsLean.NonDet a), V23Rec.Obl same.L same.G same.M1.L same.occOps same.occTerm
-/
#guard_msgs in
#eval show MetaM Unit from do
  trial "the honest statement, assumed" claim (kind := fun type =>
    .axiomDecl { name := mine.thm, levelParams := [], type, isUnsafe := false })
  trial "the honest statement of a definition" claim (kind := fun type =>
    .defnDecl (mkDefinitionValEx mine.thm [] type (mkConst `honest) .opaque .safe []))
  -- Lean checks a theorem in the background, so one that the kernel rejects is in scope with its type
  let ds ← evidence
  withoutModifyingEnv do
    declare (same bound0 1 2)
    withOptions (Elab.async.set · false) <| (ds.take 3).forM fun d => (addDecl d : CoreM Unit)
    addDecl (thm (mkConst ``True.intro) (writeStmt mine.stmt))
    Cleap.Meta.recordGeneratedProofs #[mine.thm]
    logInfo m!"in scope: {(← getEnv).contains mine.thm}\n{← answers}"

/-! ### What is in scope where production asks

A macro of the asking module's own, on the name of the obligation. At b3d20536 production elaborated the obligation
there. So it wanted the macro's statement: it took a theorem about `List.filter` for `same`, and refused the honest one.
The five names are in the macro's statement, in arguments that aren't used. Since step V33 production makes the
statement from the names, so the macro has no say, and both answers are the other way round. The inspector's are as
they were. -/

/-- The obligation of any unit, said of `List.filter`. -/
def redirect : String := "macro_rules
  | `($f:ident (@$g:ident $α $i) $b $c $d $e) =>
    if f.getId.eraseMacroScopes == `Cleap.Bridge.V23Rec.Obl then
      `(@Cleap.Bridge.V23Rec.Obl $α $i ((fun _ => @List.filter.L $α $i) (@$g $α $i))
        ((fun _ => @List.filter.G $α $i) $b) ((fun _ => @List.filter.M1.L $α $i) $c)
        ((fun _ => @List.filter.occOps $α $i) $d) ((fun _ => List.filter.occTerm) $e))
    else Lean.Macro.throwUnsupported"

/--
info: a macro on the obligation
  names: unknown: fuel function, level, matcher, table, term
  mentions all five: true
  converts: true
  production: withheld: `same.occObl` has another type than this unit's
---
info: the same macro, and the honest statement
  names: named
  mentions all five: true
  converts: true
  production: proved, sites 0 1r 2r
-/
#guard_msgs in
#eval show MetaM Unit from do
  trial "a macro on the obligation" claim [redirect] (proof := mkConst ``List.filter.occObl)
  trial "the same macro, and the honest statement" (claim (obl := "@Cleap.Bridge.V23Rec.Obl α inst"))
    [redirect]

-- The same with a unit that isn't `List.filter`'s twin: its arms are exchanged, and it is the lifter's own. The kernel
-- wouldn't take the theorem for it. Production did at b3d20536, for the unit and its data are right, and the five names
-- are there. The statement is the one that production elaborated then, which `V33Before.oblType` keeps.
/--
info: its own theorem
  names: named
  mentions all five: true
  converts: true
  production: proved, sites 0 1r 2r
---
info: List.filter's theorem, by the macro
  names: unknown: fuel function, level, matcher, table, term
  mentions all five: true
  converts: false
  production: withheld: `same.occObl` has another type than this unit's
-/
#guard_msgs in
#eval show MetaM Unit from do
  let cmds := V26Tests.lifted "match p a with
      | true => same p as
      | false => a :: same p as"
  let some u ← withoutModifyingEnv do declare cmds; V24Decide.subject? `same | throwError "not lifted"
  withoutModifyingEnv do
    declare cmds
    proveUnit u
    logInfo m!"its own theorem\n{← answers u}"
  let ds ← withoutModifyingEnv do declare cmds; proveUnit u; evidenceOf `same
  withoutModifyingEnv do
    declare cmds
    withOptions (Elab.async.set · false) do
      (ds.take 3).forM fun d => (addDecl d : CoreM Unit)
      declare [redirect]
      -- what production states now is the honest statement, with the macro in scope
      unless V32Inspect.compare clients mine (← (V24Decide.oblType u).run') == .named do
        throwError "production states another obligation"
      addDecl (thm (mkConst ``List.filter.occObl) (← (V33Before.oblType u).run'))
    Cleap.Meta.recordGeneratedProofs #[mine.thm]
    -- the lookup of the real checker says the same, and not only the one of the tests
    unless (← checkedUnit mine.level) matches .withheld _ do throwError "production's own answer is another"
    logInfo m!"List.filter's theorem, by the macro\n{← answers u}"

/-! ### Units that a statement can't tell from the honest one

The names are right in both. What the unit runs is another matter, and only its text shows it. -/

/--
info: a matcher that runs its first arm twice
  names: named
  mentions all five: true
  converts: true
  production: withheld: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
---
info: a newer instance for lists, in the unit's own text
  names: named
  mentions all five: true
  converts: true
  production: withheld: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
-/
#guard_msgs in
#eval show MetaM Unit from do
  trial "a matcher that runs its first arm twice" claim (cmds := same bound0 1 2 "let _r := c (); c ()")
  trial "a newer instance for lists, in the unit's own text" claim (cmds := ← edited [newer] [])

/-! ## The axioms of the theorems -/

/-- info: 'Cleap.Bridge.V32Spine.writeStmt_readStmt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V32Spine.writeStmt_readStmt

/-- info: 'Cleap.Bridge.V32Spine.eq_of_verdict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V32Spine.eq_of_verdict

/-- info: 'Cleap.Bridge.V32Spine.verdict_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V32Spine.verdict_self

/-- info: 'Cleap.Bridge.V32Spine.verdict_different' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V32Spine.verdict_different

/-- info: 'Cleap.Bridge.V32Spine.exact_statement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V32Spine.exact_statement

/-- info: 'Cleap.Bridge.V32Spine.conv_unfold' does not depend on any axioms -/
#guard_msgs in
#print axioms V32Spine.conv_unfold

/-- info: 'Cleap.Bridge.V32Spine.alias_either_way' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V32Spine.alias_either_way

/-- info: 'Cleap.Bridge.V32Inspect.compare_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V32Inspect.compare_named

/-- info: 'Cleap.Bridge.V32Inspect.named_of_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V32Inspect.named_of_plain

/-- info: 'Cleap.Bridge.V32Inspect.names_of_stmt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V32Inspect.names_of_stmt

/-- info: 'Cleap.Bridge.V32Inspect.units_apart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V32Inspect.units_apart

end Cleap.Tests.V32Attacks
