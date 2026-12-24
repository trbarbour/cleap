import Cleap.Bridge.V30Tests
import Cleap.Bridge.V31Check
import Cleap.Bridge.V31Texts

/-!
# Cleap.Bridge.V31Tests: the two repairs, apart and together, against the current checks (step V31, item 3)

doc/TASK-LEAN-AFTER-476.md, V31. Test module. `table` asks five validators about one unit, and prints the first stage
at which each refuses it: production's own checks (`current`), and the validator without them (`V31Check.validate`)
with no repair, with either, and with both. Each answer is checked against `PairGen.g3Exception`.

The altered units are those of `Cleap.Bridge.V30Tests`: the hand-written `same`, each time in an environment of its
own.
-/

namespace Cleap.Bridge.V31Tests

open Lean Meta Elab
open Cleap.Bridge.V23Term
open Cleap.Bridge.V24Decide (Subject Found decideUnit stated)
open Cleap.Bridge.V33Before (oblType)
open Cleap.Bridge.V26Tests (same bound0 sameUnit declare)
open Cleap.Bridge.V30Tests (Edit edited predicate boxed inBox boxedMatcher exchanged newer reading)
open Cleap.Bridge.V31Check
open Cleap.Meta.PairGen (G3Function G3Reading G3Written asWritten functionArms functionFault? writtenFault?)

/-! ## The harness -/

/-- The four ways to turn the repairs on, with a name. -/
def settings : List (String × Repairs) :=
  [("neither", ⟨false, false⟩), ("direct", ⟨true, false⟩), ("templates", ⟨false, true⟩), ("both", ⟨true, true⟩)]

/-- The unit's data as it is stated in the scope of the caller, and nothing of the class's checks. -/
def statedFor (u : Subject) (f : Found) : MetaM G3Reading := do
  G3Reading.ofStated (← stated f (← (oblType u).run'))

/-- **Five answers about one unit**, on data `f`. Both repairs together accept what the templates accept, unless the
obligation isn't direct. -/
def answers (u : Subject) (f : Found) (thm : Name := u.unit ++ `occObl) : MetaM (List (String × Answer)) := do
  let four ← settings.mapM fun (name, r) => return (name, ← answer r u (statedFor u f) thm)
  let get (name : String) : MetaM Answer := do
    let some (_, a) := four.find? (·.1 == name) | throwError "internal: no such setting"
    return a
  let expected := match ← get "templates", ← get "both" with
    | .accepts _, .accepts _ | .accepts _, .refuses .direct _ | .refuses .., .refuses .. => true
    | _, _ => false
  unless expected do throwError "internal: the first repair changes more than its own stage"
  let now ← current u thm
  -- for a unit that the lifter recorded, production itself, with the policy that it uses
  if (← V24Decide.subject? u.unit).isSome then
    unless ((← Cleap.Meta.PairGen.checkedUnit u.G) matches .proved _) == now.accepted do
      throwError "internal: production answers otherwise than `current`"
  return ("current", now) :: four

/-- The answers, one line for all the validators that agree. -/
def table (what : String) (u : Subject) (f : Found) (thm : Name := u.unit ++ `occObl) : MetaM Unit := do
  let l := (← answers u f thm).map fun (name, a) => (name, a.text)
  let lines := (l.map (·.2)).eraseDups.map fun text =>
    s!"\n  {", ".intercalate ((l.filter (·.2 == text)).map (·.1))}: {text}"
  logInfo m!"{what}{String.join lines}"

/-- How a unit's evidence is made: from its data and the declarations of the unchanged unit's. The text says how. -/
abbrev Evidence := Subject → Found → List Declaration → MetaM String

/-- The unchanged unit's theorem where the kernel takes it, and otherwise a new proof. -/
def proved : Evidence := fun u f ds => do
  let (out, how) ← V30Tests.prove u f ds
  return match out with
    | .passes => how
    | _ => ", without a proof"

/-- The unchanged unit's data and its evidence. -/
structure Base where
  data : Found
  evidence : List Declaration

/-- They are made once for each `#eval`. -/
def base : MetaM Base := return ⟨← reading, (← V28Tests.unchanged).2⟩

/-- A unit `same`, declared by `cmds`: its evidence is made, then `later` is declared, and then it is asked about. With `recorded` it is taken as the lifter recorded it. -/
def unit (b : Base) (what : String) (cmds : List String) (later : List String := []) (evidence : Evidence := proved)
    (data : Found → Found := id) (recorded : Bool := false) : MetaM Unit := do
  let f := data b.data
  withoutModifyingEnv do
    declare cmds
    let u ← if recorded then pure ((← V24Decide.subject? `same).getD sameUnit) else pure sameUnit
    let how ← evidence u f b.evidence
    declare later
    table s!"{what}{how}" u f

/-- `unit` with some edits, and commands `more` before command `place`. -/
def changed (b : Base) (what : String) (edits : List Edit) (more : List String := []) (place : Nat := 0) : MetaM Unit := do
  unit b what (← edited more edits place)

/-! ## Admitted units -/

/-- The units that production admits. `List.filter` and the other three are lifted and proved in other modules. -/
def admitted : List Name :=
  [`List.filter, `Cleap.Bridge.V23Lams.reject, `Cleap.Bridge.V23Lams.inside, `Cleap.Bridge.V23Lams.redex]

def lifted (n : Name) : MetaM (Subject × Found) := do
  let some u ← V24Decide.subject? n | throwError "`{n}` is not lifted"
  match ← decideUnit u with
  | .ok f => return (u, f)
  | .error w => throwError w.message

/--
info: List.filter
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: Cleap.Bridge.V23Lams.reject
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: Cleap.Bridge.V23Lams.inside
  current, neither, direct, templates, both: accepted, sites 0 1r
---
info: Cleap.Bridge.V23Lams.redex
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
-/
#guard_msgs in
#eval show MetaM Unit from do
  for n in admitted do
    let (u, f) ← lifted n
    table s!"{n}" u f

-- **One text for all units**: what the templates write is what the class writes in an ordinary scope, for every arm.
/--
info: [(6, [7, 2, 6, 2], true, true), (6, [7, 2, 6, 2], true, true), (6, [7, 2, 6, 2], true, true),
  (6, [7, 2, 6, 2], true, true)]
-/
#guard_msgs in
#eval show MetaM _ from do
  admitted.mapM fun n => do
    let (u, f) ← lifted n
    let (term, ops) := (V23Arm.quoteTm f.term, f.ops)
    let (a, b) := (← V29Write.write u term ops, ← V31Write.write u term ops)
    let arms (w : G3Written) := w.functions.map fun f => (f.name, f.on, f.arms.map fun (c, e) => (c, asWritten e))
    let (n, _) ← functionArms u.G fun xs _ _ _ => return xs.size
    let xs := (Array.range 9).map fun i => mkFVar ⟨.num `x i⟩
    return (n, (arms a).map (·.2.2.length), arms a == arms b, asWritten (a.arm.beta xs) == asWritten (b.arm.beta xs))

/-! ## Spellings -/

/--
info: as it is, by the unchanged unit's theorem
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: other names for what is bound, by the unchanged unit's theorem
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: a predicate's type written out, by the unchanged unit's theorem
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: another name for a predicate's type, by the unchanged unit's theorem
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: a predicate's type written out in the fuel function alone, by the unchanged unit's theorem
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: another name for a list's type in the fuel function, by the unchanged unit's theorem
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: a successor in place of a sum, by the unchanged unit's theorem
  current, neither, direct, templates, both: refused by the comparison: the arm written for `Nat.succ` is not the one in `same.L`.
---
info: _ in place of .cut, by the unchanged unit's theorem
  current, neither, direct, templates, both: refused by the comparison: `same.G` has an alternative for no constructor: x✝
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  changed b "as it is" []
  changed b "other names for what is bound" [
    ⟨2, ".guard g c x => KicsLean.NonDet.guard g c (same.G k lvl s p x)",
      ".guard v w y => KicsLean.NonDet.guard v w (same.G k lvl s p y)"⟩,
    ⟨3, "fun s p x => same.G (fun s p t => same.L n s p t) (n + 1) s p x",
      "fun u q y => same.G (fun a b c => same.L n a b c) (n + 1) u q y"⟩]
  changed b "a predicate's type written out" (predicate "(KicsLean.Supply → α → _root_.Bool.L)")
  changed b "another name for a predicate's type" (predicate "Named α")
    ["def Named (α : Type) : Type := KicsLean.Supply → α → _root_.Bool.L"]
  changed b "a predicate's type written out in the fuel function alone"
    [⟨3, V30Tests.pred, "(KicsLean.Supply → α → _root_.Bool.L)"⟩]
  changed b "another name for a list's type in the fuel function" [⟨3, "_root_.List.L α → _root_.List.L α\n",
    "Lists α → _root_.List.L α\n"⟩] ["abbrev Lists (α : Type) : Type := _root_.List.L α"]
  changed b "a successor in place of a sum" [⟨3, "(n + 1) s", "(Nat.succ n) s"⟩]
  changed b "_ in place of .cut" [⟨2, ".cut => KicsLean", "_ => KicsLean"⟩]

/-! ## The boxes of step V30 -/

/--
info: a fuel function with its result in a box, by a new proof
  current: refused by the class's own checks: outside the class: `same.L` doesn't take a supply, a predicate and a list, in this order
  neither: accepted, sites 0 1r 2r
  direct, both: refused by the direct obligation: its fuel function is `fun n s p x => (same.L n s p x).list`
  templates: refused by the comparison: the arm written for `Nat.zero` is not the one in `same.L`.
---
info: the same, and the box is opened twice, by a new proof
  current: refused by the class's own checks: outside the class: `same.L` doesn't take a supply, a predicate and a list, in this order
  neither: accepted, sites 0 1r 2r
  direct, both: refused by the direct obligation: its fuel function is `fun n s p x => (same.L n s p x).list`
  templates: refused by the comparison: the arm written for `Nat.zero` is not the one in `same.L`.
---
info: the matcher's result in a box, by a new proof
  current: refused by the class's own checks: the two readings differ.
  neither, templates: refused by the comparison: the arm written from its term is not the one in `same.G`.
  direct, both: refused by the direct obligation: its matcher is `fun n c c₁ x => (same.M1.L n c c₁ x).list`
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  changed b "a fuel function with its result in a box" inBox (boxed "b.list")
  changed b "the same, and the box is opened twice" inBox (boxed "let _r := b.list; b.list")
  changed b "the matcher's result in a box" [⟨1, "_root_.Bool.L → _root_.List.L γ", "_root_.Bool.L → Box γ"⟩] boxedMatcher

/-! ## Types -/

/--
info: a predicate that takes the element first, without a proof
  current: refused by the class's own checks: `same` is in no supported class:
  neither, direct, templates, both: refused by the obligation's elaboration: Application type mismatch: The argument
---
info: the supply after the predicate, in the level, without a proof
  current: refused by the class's own checks: `same` is in no supported class:
  neither, direct, templates, both: refused by the obligation's elaboration: Application type mismatch: The argument
---
info: another class for the element type, in the fuel function, without a proof
  current: refused by the class's own checks: outside the class: `same.L` doesn't take a supply, a predicate and a list, in this order
  neither, direct, templates, both: refused by the obligation's elaboration: Application type mismatch: The argument
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  changed b "a predicate that takes the element first" <| predicate "(α → KicsLean.Supply → _root_.Bool.L)" ++
    [⟨2, "p (Cleap.Supply.site 0 s) h", "p h (Cleap.Supply.site 0 s)"⟩]
  changed b "the supply after the predicate, in the level" exchanged
  changed b "another class for the element type, in the fuel function" [⟨3, "[KicsLean.NonDet α]", "[Other α]"⟩]
    ["class Other (α : Type) extends KicsLean.NonDet α"]

/-! ## Instances -/

/-- The newer instance under a name, and how it is taken out of the scope again. -/
def newerNamed : String := newer.replace "instance {" "instance newer {"
def without : String := "attribute [-instance] newer"

/-- The lifter's own unit `same`, from `List.filter`'s source. -/
def lifters : List String := V26Tests.lifted "match p a with
      | true => a :: same p as
      | false => same p as"

/--
info: a newer instance for lists, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
  neither, direct: accepted, sites 0 1r 2r
  templates, both: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
---
info: a newer instance, in scope for the matcher alone, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
  neither, direct, templates, both: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
---
info: a newer instance, in scope for the level alone, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
  neither, direct, templates, both: refused by the comparison: the arm written for `List.L.choice` is not the one in `same.G`.
---
info: a newer instance, in scope for the validator alone, by the unchanged unit's theorem
  current, templates, both: accepted, sites 0 1r 2r
  neither, direct: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
---
info: the lifter's unit, by the unchanged unit's theorem
  current, neither, direct, templates, both: accepted, sites 0 1r 2r
---
info: the lifter's unit after a newer instance, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
  neither, direct: accepted, sites 0 1r 2r
  templates, both: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
---
info: another instance in a call, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
  neither, direct, templates, both: refused by the comparison: the arm written for `List.L.guard` is not the one in `same.G`.
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  let cmds := same bound0 1 2
  unit b "a newer instance for lists" (newer :: cmds)
  unit b "a newer instance, in scope for the matcher alone" ([newerNamed] ++ cmds.take 2 ++ [without] ++ cmds.drop 2)
  unit b "a newer instance, in scope for the level alone"
    (cmds.take 2 ++ [newerNamed] ++ (cmds.drop 2).take 1 ++ [without] ++ cmds.drop 3)
  unit b "a newer instance, in scope for the validator alone" cmds (later := [newer])
  unit b "the lifter's unit" lifters (recorded := true)
  unit b "the lifter's unit after a newer instance" (newer :: lifters) (recorded := true)
  changed b "another instance in a call" [⟨2, "guard g c (same.G k lvl s p x)",
    "guard g c (@same.G α (again inferInstance) k lvl s p x)"⟩] [V30Tests.again]

/-! ## The matcher's own check

**Production accepted the units of this section until step V33, and shouldn't have.** Its check of the matcher is a
comparison with `V20Filter.IsCaseBoolG` at lists. That class takes the instance for lists as an argument, and
`V21Read.checkMatcher` had Lean find one where the check ran. So a newer instance was on both sides there too. It names
KicsLean's now. The check of the level was never like that: `IsFilterG` has the instance in its own text, and it is
what refuses the unit after a newer instance alone.
Here a macro gives the level's three arms with calls KicsLean's instance, and leaves the matcher the newer one. -/

/-- In every application of a choice or a guard that mentions the level of `same`, and in every narrowed list,
KicsLean's instance for lists. -/
def sparing : String := "open Lean in
@[macro Lean.Parser.Term.app] def sparing : Macro := fun stx => do
  let a := stx[1].getArgs.map fun x => (⟨x⟩ : Term)
  let head := stx[0].getId.eraseMacroScopes.replacePrefix `_root_ .anonymous
  let level := (stx.find? fun s => s.isIdent && s.getId.eraseMacroScopes == `same.G).isSome
  if head == `KicsLean.NonDet.choice && level then
    `(@KicsLean.NonDet.choice _ _root_.List.L.instNonDet $(a[0]!) $(a[1]!) $(a[2]!))
  else if head == `KicsLean.NonDet.guard && level then
    `(@KicsLean.NonDet.guard _ _root_.List.L.instNonDet $(a[0]!) $(a[1]!) $(a[2]!))
  else if head == `List.L.narrow then
    `(@_root_.List.L.narrow _ _ _ _root_.List.L.instNonDet $(a[0]!) $(a[1]!))
  else Macro.throwUnsupported"

/--
info: a newer instance for the matcher, and KicsLean's for the level, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
  neither, direct: accepted, sites 0 1r 2r
  templates, both: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
---
info: the lifter's unit, likewise, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
  neither, direct: accepted, sites 0 1r 2r
  templates, both: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  unit b "a newer instance for the matcher, and KicsLean's for the level" (newer :: sparing :: same bound0 1 2)
  unit b "the lifter's unit, likewise" (newer :: sparing :: lifters) (recorded := true)

/-- `V21Read.checkMatcher`'s comparison of the matcher's level, with the instance for lists given: `none` where Lean
is to find it, as it was before step V33. Whether it passes. -/
def matcherPasses (inst : Option Expr) : MetaM Bool := do
  withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``KicsLean.NonDet) α) fun i => do
      let β := mkApp (mkConst ``_root_.List.L) α
      let cls ← mkAppOptM ``V20Filter.IsCaseBoolG
        #[β, inst.map (·.beta #[α]), mkApp2 (mkConst `same.M1.G) α i]
      return (← V21Exact.exactly cls #[`same.M1.L, `same.M1.G]).isNone

-- The matcher as it is, and the one that runs a choice's alternative twice: the check passes both where Lean finds the
-- newer instance, and tells them apart where it is given KicsLean's.
/-- info: [(true, true), (true, false)] -/
#guard_msgs in
#eval show MetaM _ from do
  let given := mkConst ``_root_.List.L.instNonDet
  [same bound0 1 2, newer :: lifters].mapM fun cmds => withoutModifyingEnv do
    declare cmds
    return (← matcherPasses none, ← matcherPasses given)

/-! ## Syntax

A macro for an application is tried on every application, the class's included. Each one here passes over what it
isn't about, and what it makes begins with `@`, so that it isn't asked again. -/

/-- A macro that changes the applications of `head`, given their arguments as `a`. -/
def meaning (name head body : String) : String := s!"open Lean in
@[macro Lean.Parser.Term.app] def {name} : Macro := fun stx => do
  unless stx[0].getId.eraseMacroScopes == `{head} do Macro.throwUnsupported
  let a := stx[1].getArgs.map fun x => (⟨x⟩ : Term)
  {body}"

/-- A choice whose alternative is run twice. -/
def twice : String := meaning "twice" "KicsLean.NonDet.choice"
  "`(@KicsLean.NonDet.choice _ _ $(a[0]!) $(a[1]!) (fun j => let f := $(a[2]!); let _r := f j; f j))"

/-- A sum with one, written as a successor. -/
def successor : String := "macro_rules | `($x + 1) => `(Nat.succ $x)"

/--
info: a choice that means another, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p
  neither, direct: accepted, sites 0 1r 2r
  templates, both: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
---
info: a choice that means another, for the validator alone, by the unchanged unit's theorem
  current, templates, both: accepted, sites 0 1r 2r
  neither, direct: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `same.M1.G`.
---
info: a sum that means a successor, by the unchanged unit's theorem
  current, templates, both: refused by the comparison: the arm written for `Nat.succ` is not the one in `same.M1.L`.
  neither, direct: accepted, sites 0 1r 2r
---
info: a sum that means a successor, for the validator alone, by the unchanged unit's theorem
  current, templates, both: accepted, sites 0 1r 2r
  neither, direct: refused by the comparison: the arm written for `Nat.succ` is not the one in `same.M1.L`.
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  let cmds := same bound0 1 2
  unit b "a choice that means another" (twice :: cmds)
  unit b "a choice that means another, for the validator alone" cmds (later := [twice])
  unit b "a sum that means a successor" (successor :: cmds)
  unit b "a sum that means a successor, for the validator alone" cmds (later := [successor])

/-! ## A wrong target

Two calls at one site: the class's obligation about this unit is false, since two runs on one path have one supply.
Its text is what the writers give for the term with these sites. So the obligation is all that can refuse it, and here
the obligation has come to be about another unit. -/

/-- The term with other sites. -/
def sited (g : Nat → Nat) : {Γ Δ : Cx} → {a : Ty} → Tm Γ Δ a → Tm Γ Δ a
  | _, _, _, .call d => .call (g d)
  | _, _, _, .ask d => .ask (g d)
  | _, _, _, .bind c e => .bind (sited g c) (sited g e)
  | _, _, _, .delay c e => .delay (sited g c) (sited g e)
  | _, _, _, .read i => .read i
  | _, _, _, .run i => .run i
  | _, _, _, .select c e₁ e₂ => .select (sited g c) (sited g e₁) (sited g e₂)
  | _, _, _, .op0 f => .op0 f
  | _, _, _, .op1 f x => .op1 f (sited g x)
  | _, _, _, .op2 f x y => .op2 f (sited g x) (sited g y)

/-- The predicate's call at the site of a recursive one. -/
def atOne (f : Found) : Found := { f with term := sited (fun d => if d == 0 then 1 else d) f.term }

/-- The obligation of `List.filter`, with the names of the unit where they do nothing. The element type and its
instance are those that the unit's fuel function is given in the class's statement. -/
def elsewhere : String := meaning "elsewhere" "Cleap.Bridge.V23Rec.Obl" "let own := a[0]!.raw[1][1].getArgs
  let (α, inst) : Term × Term := (⟨own[0]!⟩, ⟨own[1]!⟩)
  `(@Cleap.Bridge.V23Rec.Obl $α $inst
      (Function.const _ (@List.filter.L $α $inst) $(a[0]!)) (Function.const _ (@List.filter.G $α $inst) $(a[1]!))
      (@List.filter.M1.L $α $inst) (Function.const _ (@List.filter.occOps $α $inst) $(a[3]!))
      (Function.const _ List.filter.occTerm $(a[4]!)))"

/-- The unit's own data, and evidence of whatever the obligation is in scope, by theorem `thm`. -/
def byTheorem (thm : Option Name) : Evidence := fun u f _ => do
  V24Evidence.addGenData (termOf u) V23Class.termType (V23Arm.quoteTm f.term)
  V24Evidence.addGenData (tableOf u) (← inferType (mkConst ``List.filter.occOps)) f.ops
  let some thm := thm | return ", without a proof"
  Cleap.Meta.PairGen.addGenTheorem (u.unit ++ `occObl) (← (oblType u).run') (mkConst thm)
  return s!", by `{thm}`"

/--
info: two calls at one site, without a proof
  current: refused by the class's own checks: the two readings differ.
  neither, direct, templates, both: refused by the evidence: there is no `same.occObl`
---
info: two calls at one site, and an obligation about another unit, by `List.filter.occObl`
  current: refused by the class's own checks: the two readings differ.
  neither, templates: accepted, sites 1 1r 2r
  direct, both: refused by the direct obligation: its fuel function is `Function.const (Nat → KicsLean.Supply → V20Filter.Pred α✝ → List.L α✝ → List.L α✝) List.filter.L same.L`
---
info: an obligation about another unit, by `List.filter.occObl`
  current: refused by the evidence: `same.occObl` has another type than this unit's
  neither, templates: accepted, sites 0 1r 2r
  direct, both: refused by the direct obligation: its fuel function is `Function.const (Nat → KicsLean.Supply → V20Filter.Pred α✝ → List.L α✝ → List.L α✝) List.filter.L same.L`
---
info: the lifter's unit, and an obligation about another, by `List.filter.occObl`
  current: refused by the evidence: `same.occObl` has another type than this unit's
  neither, templates: accepted, sites 0 1r 2r
  direct, both: refused by the direct obligation: its fuel function is `Function.const (Nat → KicsLean.Supply → (KicsLean.Supply → α✝ → Bool.L) → List.L α✝ → List.L α✝) List.filter.L same.L`
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  let cmds := same "let d := p (Cleap.Supply.site 1 s) h" 1 2
  unit b "two calls at one site" cmds (data := atOne) (evidence := byTheorem none)
  unit b "two calls at one site, and an obligation about another unit" (elsewhere :: cmds) (data := atOne)
    (evidence := byTheorem ``List.filter.occObl)
  unit b "an obligation about another unit" (elsewhere :: same bound0 1 2) (evidence := byTheorem ``List.filter.occObl)
  unit b "the lifter's unit, and an obligation about another" (elsewhere :: lifters) (recorded := true)
    (evidence := byTheorem ``List.filter.occObl)

/-! ### What is direct

The statements are changed here, and not the unit. Those of the first list are the expected one but for what is
harmless. -/

/-- `∀ α inst, body`, the body from its two variables. -/
def about (u : Subject) (body : (α inst : Expr) → (fuel level matcher ops term : Expr) → MetaM Expr)
    (α : Name × BinderInfo := (`α, .implicit)) (inst : Name × BinderInfo := (`inst, .instImplicit)) : MetaM Expr := do
  withLocalDecl α.1 α.2 (mkSort 1) fun a => do
    withLocalDecl inst.1 inst.2 (mkApp (mkConst ``KicsLean.NonDet) a) fun i => do
      let on (n : Name) := mkApp2 (mkConst n) a i
      mkForallFVars #[a, i] (← body a i (on (u.unit ++ `L)) (on u.G) (on u.matcher) (on (tableOf u))
        (mkConst (termOf u)))

/-- The class's obligation. -/
def obl (α inst fuel level matcher ops term : Expr) : Expr :=
  mkAppN (mkConst ``V23Rec.Obl) #[α, inst, fuel, level, matcher, ops, term]

/--
info: as it is: direct
built from its parts: direct
other names: direct
explicit variables: direct
metadata: direct
---
info: eta-expanded: its fuel function is `fun n => same.L n`
a redex: its fuel function is `(fun f => f) same.L`
a definition that unfolds to it: its fuel function is `alias`
another instance for the level: its level is `@same.G α (@again α inst)`
another instance throughout: its instance is `again inst`
lists for the element type: its element type is `List.L α`
another unit's matcher: its matcher is `List.filter.M1.L`
the unit's fuel function where it does nothing: its fuel function is `Function.const (Nat → KicsLean.Supply → V20Filter.Pred α → List.L α → List.L α) List.filter.L same.L`
the term written out: its term is `(Tm.ask 0).bind ((Tm.read Ix.here).select (Tm.call 1) (Tm.op1 0 (Tm.call 2)))`
a premise: it is another statement
a part of it: it is another statement
another term is handed over: `same.occTerm` is not what was handed over
another table is handed over: `same.occOps` is not what was handed over
-/
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  let f ← reading
  declare (same bound0 1 2 ++ [V30Tests.again, "abbrev alias {α : Type} [KicsLean.NonDet α] := @same.L α _"])
  V26Tests.proveUnit sameUnit
  let r ← statedFor sameUnit f
  let u := sameUnit
  let ask (what : String) (statement : MetaM Expr) : MetaM String := do
    let e ← statement
    -- each of them is a statement
    check e
    unless ← isProp e do throwError "{what}: no statement"
    return s!"{what}: {(← directFault? u { r with statement := e }).getD "direct"}"
  let instAgain (α inst : Expr) : Expr := mkApp2 (mkConst `again) α inst
  let lines ← [
    ask "as it is" (return r.statement),
    ask "built from its parts" (about u fun α i l g m o e => return obl α i l g m o e),
    ask "other names" (about u (fun α i l g m o e => return obl α i l g m o e) (`β, .implicit) (`other, .instImplicit)),
    ask "explicit variables" (about u (fun α i l g m o e => return obl α i l g m o e) (`α, .default) (`inst, .default)),
    ask "metadata" (about u fun α i l g m o e => return .mdata {} (obl α i (.mdata {} l) g m o e))].mapM id
  let others ← [
    ask "eta-expanded" (about u fun α i l g m o e => return obl α i (.lam `n (mkConst ``Nat) (.app l (.bvar 0)) .default) g m o e),
    ask "a redex" (about u fun α i l g m o e => return obl α i (.app (.lam `f (← inferType l) (.bvar 0) .default) l) g m o e),
    ask "a definition that unfolds to it" (about u fun α i _ g m o e => return obl α i (mkApp2 (mkConst `alias) α i) g m o e),
    ask "another instance for the level" (about u fun α i l _ m o e =>
      return obl α i l (mkApp2 (mkConst u.G) α (instAgain α i)) m o e),
    ask "another instance throughout" (about u fun α i _ _ _ _ e => do
      let on (n : Name) := mkApp2 (mkConst n) α (instAgain α i)
      return obl α (instAgain α i) (on `same.L) (on u.G) (on u.matcher) (on (tableOf u)) e),
    ask "lists for the element type" (about u fun α _ _ _ _ _ e => do
      let β := mkApp (mkConst ``_root_.List.L) α
      let i ← synthInstance (mkApp (mkConst ``KicsLean.NonDet) β)
      let on (n : Name) := mkApp2 (mkConst n) β i
      return obl β i (on `same.L) (on u.G) (on u.matcher) (on (tableOf u)) e),
    ask "another unit's matcher" (about u fun α i l g _ o e =>
      return obl α i l g (mkApp2 (mkConst ``List.filter.M1.L) α i) o e),
    ask "the unit's fuel function where it does nothing" (about u fun α i l g m o e => do
      return obl α i (← mkAppM ``Function.const #[← inferType l, mkApp2 (mkConst ``List.filter.L) α i, l]) g m o e),
    ask "the term written out" (about u fun α i l g m o _ => return obl α i l g m o r.term),
    ask "a premise" (about u fun α i l g m o e => return .forallE `h (mkConst ``False) (obl α i l g m o e) .default),
    ask "a part of it" (about u fun _ _ l g _ _ _ => mkAppM ``V20Filter.IsFilterL #[l, g])].mapM id
  let handed ← [("another term is handed over", { r with term := V23Arm.quoteTm (atOne f).term }),
    ("another table is handed over", { r with table := mkConst (tableOf u) })].mapM fun (what, r) =>
      return s!"{what}: {(← directFault? u r).getD "direct"}"
  logInfo ("\n".intercalate lines)
  logInfo ("\n".intercalate (others ++ handed))

/-! ## Runs that no value shows

These give every value that the unchanged unit gives, and make a run more. -/

/--
info: the level twice, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: its fuel level may make another call than its one: `same.L (n + 1) s p
  neither, direct, templates, both: refused by the comparison: the arm written for `Nat.succ` is not the one in `same.L`.
---
info: a run beside nil, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: `same.G k n s p List.L.nil` is `have _r := k s p List.L.nil;
  neither, direct, templates, both: refused by the comparison: the arm written for `List.L.nil` is not the one in `same.G`.
---
info: a call at a site of its own, discarded, by the unchanged unit's theorem
  current: refused by the class's own checks: the two readings differ.
  neither, direct, templates, both: refused by the sites: handed over are 0 1r 2r, and `same.G` has 3r 0 1r 2r
---
info: a matcher that runs its first arm twice, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
  neither, direct, templates, both: refused by the comparison: the arm written for `Bool.L.false` is not the one in `same.M1.G`.
---
info: another unit's level in the fuel function, by the unchanged unit's theorem
  current: refused by the class's own checks: outside the class: its fuel level may make another call than its one: `same.L (n + 1) s p
  neither, direct, templates, both: refused by the comparison: the arm written for `Nat.succ` is not the one in `same.L`.
---
info: another unit's matcher, by the unchanged unit's theorem
  current: refused by the class's own checks: its arm can't be read: an operation that mentions something other than the head and its results: `lvl`.
  neither, direct, templates, both: refused by the comparison: the arm written from its term is not the one in `same.G`.
---
info: another site, without a proof
  current: refused by the class's own checks: the two readings differ.
  neither, direct, templates, both: refused by the sites: handed over are 0 1r 2r, and `same.G` has 0 3r 2r
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  changed b "the level twice" [⟨3, "| n + 1 => fun s p x => same.G",
    "| n + 1 => fun s p x =>
      let _r := same.G (fun s p t => same.L n s p t) (n + 1) s p x
      same.G"⟩]
  changed b "a run beside nil" [⟨2, ".nil => .nil", ".nil => let _r := k s p .nil; .nil"⟩]
  changed b "a call at a site of its own, discarded" [⟨2, "let d := p", "let _r := same.G k lvl (Cleap.Supply.site 3 s) p t
      let d := p"⟩]
  unit b "a matcher that runs its first arm twice" (same bound0 1 2 "let _r := c (); c ()")
  changed b "another unit's level in the fuel function" [⟨3, "same.G (fun s p t", "List.filter.G (fun s p t"⟩]
  changed b "another unit's matcher" [⟨2, "same.M1.L", "List.filter.M1.L"⟩]
  changed b "another site" [⟨2, "site 1 s", "site 3 s"⟩]

/-! ## The comparison reads the unit -/

/-- The unit with something bound and not used in one of its arms: arm `i` of command `c`. -/
def inArm (c i : Nat) : MetaM (List String) := do
  let cmds := same bound0 1 2
  let some text := cmds[c]? | throwError "no such command"
  let parts := text.splitOn " =>"
  -- the arms are the lines that begin with a bar
  let mut (out, seen) := (parts.headD "", 0)
  for (before, part) in parts.zip parts.tail do
    let bar := ((before.splitOn "\n").getLastD "").trimAsciiStart.startsWith "|"
    out := out ++ " =>" ++ (if bar && seen == i then " let _r : Nat := 0;" else "") ++ part
    if bar then seen := seen + 1
  unless i < seen do throwError "no such arm"
  return cmds.set c out

-- Every arm of every function, one after another: the repaired validator refuses each at the comparison.
/--
info: [["for `Bool.L.false` is not the one in `same.M1.G`.", "for `Bool.L.true` is not the one in `same.M1.G`.",
    "for `Bool.L.choice` is not the one in `same.M1.G`.", "for `Bool.L.fail` is not the one in `same.M1.G`.",
    "for `Bool.L.hole` is not the one in `same.M1.G`.", "for `Bool.L.guard` is not the one in `same.M1.G`.",
    "for `Bool.L.cut` is not the one in `same.M1.G`."],
  ["for `Nat.zero` is not the one in `same.M1.L`.", "for `Nat.succ` is not the one in `same.M1.L`."],
  ["for `List.L.nil` is not the one in `same.G`.", "from its term is not the one in `same.G`.",
    "for `List.L.choice` is not the one in `same.G`.", "for `List.L.fail` is not the one in `same.G`.",
    "for `List.L.hole` is not the one in `same.G`.", "for `List.L.guard` is not the one in `same.G`.",
    "for `List.L.cut` is not the one in `same.G`."],
  ["for `Nat.zero` is not the one in `same.L`.", "for `Nat.succ` is not the one in `same.L`."]]
-/
#guard_msgs in
#eval show MetaM _ from do
  let f ← reading
  let w ← withoutModifyingEnv do
    declare (same bound0 1 2)
    V31Write.write sameUnit (V23Arm.quoteTm f.term) f.ops
  [(0, 7), (1, 2), (2, 7), (3, 2)].mapM fun (c, n) => do
    (List.range n).mapM fun i => withoutModifyingEnv do
      declare (← inArm c i)
      let some why ← writtenFault? sameUnit.G w | throwError "accepted"
      return ((V31Check.firstLine why).splitOn "the arm written ").getLastD ""

/-! ## Evidence of another module

`scripts/v31/stale.sh` does what can't be done in one environment: a unit is compiled again, and the module with its
evidence isn't. -/

/--
info: the theorem of an imported unit
  current, neither, direct, templates, both: refused by the evidence: `Cleap.Bridge.V23Lams.reject.occObl` has another type than this unit's
---
info: an imported unit, after a newer instance
  current, templates, both: accepted, sites 0 1r 2r
  neither, direct: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `Cleap.Bridge.V23Lams.reject.M1.G`.
---
info: an imported unit, after a choice that means another
  current, templates, both: accepted, sites 0 1r 2r
  neither, direct: refused by the comparison: the arm written for `Bool.L.choice` is not the one in `Cleap.Bridge.V23Lams.reject.M1.G`.
---
info: an imported unit, after a sum that means a successor
  current, templates, both: accepted, sites 0 1r 2r
  neither, direct: refused by the comparison: the arm written for `Nat.succ` is not the one in `Cleap.Bridge.V23Lams.reject.M1.L`.
---
info: an imported unit, after an obligation about another unit
  current: accepted, sites 0 1r 2r
  neither, templates: refused by the evidence: `Cleap.Bridge.V23Lams.reject.occObl` has another type than this unit's
  direct, both: refused by the direct obligation: its fuel function is `Function.const (Nat → KicsLean.Supply → (KicsLean.Supply → α✝ → Bool.L) → List.L α✝ → List.L α✝) List.filter.L
-/
#guard_msgs in
#eval show MetaM Unit from do
  let f ← reading
  let (_, ds) ← V28Tests.unchanged
  withoutModifyingEnv do
    declare (same bound0 1 2)
    discard <| proved sameUnit f ds
    table "the theorem of an imported unit" sameUnit f `Cleap.Bridge.V23Lams.reject.occObl
  -- an imported unit with its evidence, and a newer instance or another syntax in the importing module
  let (u, f) ← lifted `Cleap.Bridge.V23Lams.reject
  for (what, cmd) in [("a newer instance", newer), ("a choice that means another", twice),
      ("a sum that means a successor", successor), ("an obligation about another unit", elsewhere)] do
    withoutModifyingEnv do
      declare [cmd]
      table s!"an imported unit, after {what}" u f

/-! ## Limits -/

/-- A step that binds the predicate's result again and again, `n` times. -/
def again : (n : Nat) → {Γ Δ : Cx} → Tm (.bool :: Γ) Δ .list
  | 0, _, _ => .select (.read .here) (.call 1) (.op1 0 (.call 2))
  | n + 1, _, _ => .bind (.read .here) (again n)

/-- The unit written like that, and its data. -/
def deep (n : Nat) : List String × (Found → Found) :=
  let binds := (List.range n).map fun i => s!"\n      let d{i + 1} := {if i == 0 then "d" else s!"d{i}"}"
  (same (bound0 ++ String.join binds ++ s!"\n      let d := d{n}") 1 2,
    fun f => { f with term := .bind (.ask 0) (again (n + 1)) })

-- The reader of terms goes 400 deep, and both writers begin with it. The evidence isn't made: a unit that is
-- written has come to the last stage.
/--
info: 2 bindings more, without a proof
  current: refused by the class's own checks: the two readings differ.
  neither, direct, templates, both: refused by the evidence: there is no `same.occObl`
---
info: 50 bindings more, without a proof
  current: refused by the class's own checks: the two readings differ.
  neither, direct, templates, both: refused by the evidence: there is no `same.occObl`
---
info: 395 bindings more, without a proof
  current: refused by the class's own checks: its arm can't be read: it nests deeper than 400 terms (an analysis limit).
  neither, direct, templates, both: refused by the evidence: there is no `same.occObl`
---
info: 400 bindings more, without a proof
  current: refused by the class's own checks: its arm can't be read: it nests deeper than 400 terms (an analysis limit).
  neither, direct, templates, both: refused by the writer: the term handed over is not one of the class
-/
#guard_msgs in
#eval show MetaM Unit from do
  let b ← base
  for n in [2, 50, 395, 400] do
    let (cmds, data) := deep n
    unit b s!"{n} bindings more" cmds (data := data) (evidence := byTheorem none)

-- The model's walk is within its limit on every template, and refuses under a small one.
/-- info: (7, [false, false, true, true, true, true, true, true]) -/
#guard_msgs in
#eval
  let r := V31Texts.rows[15]?.getD ⟨.L, `none, .atom "", .atom "", [], []⟩
  let walk (n : Nat) : Bool := V30Runs.accepts r.asks (fun _ _ => true) n r.arm r.right
  (r.arm.depth, (List.range 8).map walk)

/-! ## Universe arguments and instances -/

-- What the templates hold beside their parameters.
/--
info: matcherFalse: takes []
matcherTrue: takes []
matcherChoice: takes [MG]; instances List.L.instNonDet, the variable's own; universes List.[0]
matcherFail: takes []; instances List.L.instNonDet
matcherHole: takes []; instances List.L.instNonDet
matcherGuard: takes [MG]; instances List.L.instNonDet, the variable's own
matcherCut: takes []; instances List.L.instNonDet
matcherZero: takes [MG]; instances the variable's own, List.L.instNonDet, instOfNatNat 0; universes OfNat.ofNat.[0]
matcherSucc: takes [M, MG]; instances the variable's own, instHAdd, instAddNat, instOfNatNat 1; universes HAdd.hAdd.[0, 0, 0], instHAdd.[0], OfNat.ofNat.[0]
levelNil: takes []
levelChoice: takes [G]; instances List.L.instNonDet, the variable's own; universes List.[0]
levelFail: takes []; instances List.L.instNonDet
levelHole: takes []; instances List.L.instNonDet, the variable's own
levelGuard: takes [G]; instances List.L.instNonDet, the variable's own
levelCut: takes []; instances List.L.instNonDet
fuelZero: takes [G]; instances the variable's own, List.L.instNonDet, instOfNatNat 0; universes OfNat.ofNat.[0]
fuelSucc: takes [L, G]; instances the variable's own, instHAdd, instAddNat, instOfNatNat 1; universes HAdd.hAdd.[0, 0, 0], instHAdd.[0], OfNat.ofNat.[0]
partCall: takes [G]; instances the variable's own
partAsk: takes []
partSelect: takes [M]; instances the variable's own
partBind: takes []
partDelay: takes []
partRun: takes []
typeBool: takes []
typeList: takes []
Statement: takes [L, G, M]; instances the variable's own; universes List.nil.[0]
-/
#guard_msgs in
#eval show MetaM Unit from do
  let mut lines := []
  for (n, takes) in V31Write.templates do
    let i ← V31Write.inputs n
    let list (what : String) (l : Array String) : String :=
      if l.isEmpty then "" else s!"; {what} {", ".intercalate l.toList}"
    lines := lines ++ [s!"{n.getString!}: takes {(takes.map fun r => ((repr r).pretty.splitOn ".").getLastD "")}{
      list "instances" i.instances}{list "universes" i.universes}"]
  logInfo ("\n".intercalate lines)

-- A template is a definition of the templates' module, whatever name is asked for.
/--
info: ["a template", "`Cleap.Bridge.V31Check.firstLine` is not a definition of `Cleap.Bridge.V31Templates`",
  "there is no template `Cleap.Bridge.V31Templates.other`"]
-/
#guard_msgs in
#eval show MetaM _ from do
  [``V31Templates.levelNil, ``V31Check.firstLine, `Cleap.Bridge.V31Templates.other].mapM fun n => do
    try discard <| V33Statement.template n; return "a template" catch e => return ← e.toMessageData.toString

/-- `e` with other universe arguments for constant `c`. -/
def raised (c : Name) (e : Expr) : Expr := e.replace fun
  | .const n us => if n == c then some (.const n (us.map .succ)) else none
  | _ => none

-- Whatever constant of a written unit has universe arguments, the comparison looks at them; and so does the first
-- repair in the statement.
/--
info: ["OfNat.ofNat: the arm written from its term is not the one in `same.G`.",
  "HAdd.hAdd: the arm written for `Nat.succ` is not the one in `same.M1.L`.",
  "instHAdd: the arm written for `Nat.succ` is not the one in `same.M1.L`.",
  "statement: it differs in universe arguments"]
-/
#guard_msgs in
#eval show MetaM _ from do
  let f ← reading
  withoutModifyingEnv do
    declare (same bound0 1 2)
    V26Tests.proveUnit sameUnit
    let w ← V31Write.write sameUnit (V23Arm.quoteTm f.term) f.ops
    let change (c : Name) : G3Written := { arm := raised c w.arm
                                           functions := w.functions.map fun g =>
      { g with arms := g.arms.map fun (k, e) => (k, raised c e) } }
    let written ← [``OfNat.ofNat, ``HAdd.hAdd, ``instHAdd].mapM fun c => do
      let some why ← writtenFault? sameUnit.G (change c) | throwError "`{c}`: accepted"
      return s!"{c}: {firstLine why}"
    let r ← statedFor sameUnit f
    let statement := r.statement.replace fun
      | .const ``V23Rec.Obl _ => some (.const ``V23Rec.Obl [.zero])
      | _ => none
    return written ++ [s!"statement: {(← directFault? sameUnit { r with statement }).getD "direct"}"]

/-! ## The texts of the units

The templates' rows, filled with a unit's names and its spelling of the types, are the rows that are read from the
unit itself: from the bodies that it has, and from the class's equations at its functions. -/

/-- The types of what two texts bind, side by side, where they are one text otherwise. -/
def types : V30Runs.Txt → V30Runs.Txt → List (V30Runs.Txt × V30Runs.Txt)
  | .app f x, .app g y => types f g ++ types x y
  | .lam t b, .lam t' b' => (t, t') :: types b b'
  | _, _ => []

/-- Whether `b` is `a` filled with these names, by some spelling of the types. -/
def filled (f : Name → Name) (a b : V30Runs.Txt) : Bool :=
  let l := types a b
  a.fill f (fun t => (l.lookup t).getD t) == b

/--
info: [(`List.filter, 17, 17), (`Cleap.Bridge.V23Lams.reject, 17, 17), (`Cleap.Bridge.V23Lams.inside, 17, 17),
  (`Cleap.Bridge.V23Lams.redex, 17, 17)]
-/
#guard_msgs in
#eval show MetaM _ from do
  admitted.mapM fun n => do
    let (u, _) ← lifted n
    let N ← V31Write.namesOf u
    let F : V31Texts.Functions := ⟨mkConst N.L, mkConst N.G, mkConst N.M, mkConst N.MG⟩
    let rows ← V31Texts.unitRows F (fun _ => none) fun r => do
      let (_, arms) ← functionArms (r.name N) fun xs c ys arm => return (c, ← mkLambdaFVars (xs ++ ys) arm)
      return arms.toList
    let name (n : Name) : Name := ([.L, .G, .M, .MG].find? fun r => V31Texts.placeholder r == n).elim n (·.name N)
    unless rows.length == V31Texts.rows.length do throwError "other rows"
    let ok := (rows.zip V31Texts.rows).filter fun (r, t) =>
      r.role == t.role && r.ctor == t.ctor && filled name t.arm r.arm && filled name t.right r.right
    -- the premise on instances: they are the template's, letter for letter
    let instances := (rows.zip V31Texts.rows).filter fun (r, t) => r.instances.all t.instances.contains
    return (n, ok.length, instances.length)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.V31Runs.accepts_fill' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V31Runs.accepts_fill

/-- info: 'Cleap.Bridge.V31Texts.rows_fit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V31Texts.rows_fit

/-- info: 'Cleap.Bridge.V31Texts.every_unit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V31Texts.every_unit

end Cleap.Bridge.V31Tests
