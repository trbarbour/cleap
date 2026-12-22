import Cleap.Bridge.P22Tests
import Cleap.Bridge.V23Fixtures

/-!
# Cleap.Bridge.V23Calls: the calls that return functions, by record and by reading (steps V23, W11, and V24.2)

doc/TASK-V23.md W11, doc/TASK-V24.md S5 and T3. Test module. The lifter's record names a returned function
by its call since step P22 (`callsOfRun`), and step V22's reading names it from the body alone
(`V22CallRead`). `V22CallRead.compareUses` compares the two as multisets of scope, path and function, and
`P22Tests` runs it on every body in scope. Here are the units of step V23 and the faults it must find.

In a unit of `List.filter`'s class neither side names any: its one function is a parameter. The term of
step V23 has no form for a returned function, so that is what its class needs.
-/

namespace Cleap.Bridge.V23Calls

open Lean Meta
open Cleap.Std (N)
open Cleap.Bridge.V22CallRead (NamedUse NamedFn agree surplus compareUses)
open Cleap.Bridge.P22Tests (agreed)
open Cleap.Bridge.V22Lams

/-- info: 'Cleap.Bridge.V22CallRead.agree_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V22CallRead.agree_iff

/-! ## The units of the class -/

/-- info: [0, 0, 0, 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval show MetaM _ from [``List.filter.G, ``V23Lams.early.G, ``V23Lams.reject.G, ``V23Lams.unused.G,
  ``V23Lams.takeOrStop.G, ``V23Lams.nested.G, ``V23Lams.inside.G, ``V23Lams.redex.G].mapM agreed

/-! ## Units with returned functions -/

/-- Applies a function. -/
@[logic] def ap (f : N → N) (x : N) : N := f x

/-- Two results, each used in a lambda of its own. -/
@[logic] def inLams (a : N) : N × N :=
  let g := keep a
  let h := keep (N.succ a)
  (ap (fun x => N.succ (g x)) a, ap (fun x => N.succ (h x)) a)

/-- info: [2, 2, 2, 2, 2, 2] -/
#guard_msgs in
#eval show MetaM _ from [``V22Lams.oneResult.L, ``V22Lams.oneArgument.L, ``V22Lams.twoArguments.L,
  ``P22Tests.two.L, ``P22Tests.arms.G, ``inLams.L].mapM agreed

/-! ## Mutations (T3) -/

/-- What the comparison of `D` finds when the record is changed. -/
def found (D : Name) (change : List NamedUse → List NamedUse) : MetaM String := do
  match ← compareUses D change with
  | none => return "no record"
  | some (.ok n) => return s!"{n} agree"
  | some (.error (r, b)) => return s!"record: {r.map P22Tests.useText}; body: {b.map P22Tests.useText}"

/-- Every use given the function of the first, as a lookup by path alone may do. -/
def allFirst (us : List NamedUse) : List NamedUse :=
  match us with
  | [] => []
  | u :: _ => us.map ({ · with fn := u.fn })

/-- The functions of the uses in reverse, the sites as they are. -/
def exchanged (us : List NamedUse) : List NamedUse :=
  us.zipWith (fun u v => { u with fn := v.fn }) us.reverse

-- A use left out of the record; one written twice; the functions exchanged between two sites of one
-- scope, and between two scopes; one function for both.
/--
info: 2 agree
---
info: record: []; body: [[2] to the call at [0], arrow 0]
---
info: record: [[2] to the call at [0], arrow 0]; body: []
---
info: record: [[2] to the call at [1, 0], arrow 0, [3] to the call at [0], arrow 0]; body: [[2] to the call at [0], arrow 0, [3] to the call at [1, 0], arrow 0]
---
info: 2 agree
---
info: record: [lambda 0, [2] to the call at [1, 0], arrow 0, lambda 1, [4] to the call at [0], arrow 0]; body: [lambda 0, [2] to the call at [0], arrow 0, lambda 1, [4] to the call at [1, 0], arrow 0]
---
info: record: [lambda 1, [4] to the call at [0], arrow 0]; body: [lambda 1, [4] to the call at [1, 0], arrow 0]
-/
#guard_msgs in
#eval show MetaM _ from do
  for (D, change) in [(``P22Tests.two.L, id), (``P22Tests.two.L, List.drop 1),
      (``P22Tests.two.L, fun us => us ++ us.take 1), (``P22Tests.two.L, exchanged),
      (``inLams.L, id), (``inLams.L, exchanged), (``inLams.L, allFirst)] do
    logInfo (← found D change)

/-- `inLams`'s body with one digit in both lambdas. The lifter numbers the sites of a unit through its
lambdas, so no lifted body has one path in two scopes; the validator reads paths by scope all the same. -/
def onePath (lvl : Nat) (s : KicsLean.Supply) (a : N.L) : _root_.Prod.L N.L N.L :=
  let g := keep.L lvl (Cleap.Supply.site 0 s) a
  let h := keep.L lvl (Cleap.Supply.site 1 s) (.succ a)
  .mk (ap.L lvl (Cleap.Supply.site 2 s) (fun t x => .succ (g (Cleap.Supply.site 0 t) x)) a)
    (ap.L lvl (Cleap.Supply.site 3 s) (fun t x => .succ (h (Cleap.Supply.site 0 t) x)) a)

-- The two functions exchanged leave the paths as they are, and the functions as a whole.
/--
info: (["lambda 0, [0] to the call at [0], arrow 0", "lambda 1, [0] to the call at [1, 0], arrow 0"], false, true)
-/
#guard_msgs in
#eval show MetaM _ from do
  let (P, own) ← V22CallRead.readProg ``onePath
  let us := V22CallRead.readUses ``onePath 3 id P own
  let forget (us : List NamedUse) := us.map fun u => { u with scope := none }
  return (us.map P22Tests.useText, agree (exchanged us) us, agree (forget (exchanged us)) (forget us))

-- The brief's two examples. A record's two uses of `A` at one path, against a reading of `A` and `B`: a
-- lookup by path finds the one reading of `A` twice. And one path in two scopes, the functions exchanged.
def A : NamedFn := .call [0] 0
def B : NamedFn := .call [1] 0

#guard !agree [NamedUse.mk none [1] A, ⟨none, [1], A⟩] [⟨none, [1], A⟩, ⟨none, [1], B⟩]
#guard !agree [NamedUse.mk (some 0) [1] A, ⟨some 1, [1], B⟩] [⟨some 0, [1], B⟩, ⟨some 1, [1], A⟩]
#guard agree [NamedUse.mk (some 0) [1] A, ⟨some 1, [1], B⟩] [⟨some 1, [1], B⟩, ⟨some 0, [1], A⟩]

end Cleap.Bridge.V23Calls
