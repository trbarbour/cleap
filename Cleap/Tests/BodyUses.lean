import Cleap.Meta.AuditChecks
import Cleap.Meta.Body
import KicsLean.Linear

/-!
# What a body uses, which recursions are refused, and what the runtime's basics depend on (step I17)

Three facts that depend on how the Lean version in use compiles a definition, checked on that version:

* **U3a, T-calls**: `Cleap.Meta.bodyUses` finds the functions that a definition calls, whatever auxiliary
  definition Lean put the call into. Up to 4.25 the body of a structural recursion is in the definition's
  own value, and in 4.36 it isn't. An answer that lacks a call isn't an error anywhere: it is evidence lost.
* **U3, T1**: the audit refuses each kind of recursion that isn't structural. `Cleap.Meta.nonStructural` is
  a list of names, and a list doesn't show that it is complete. These definitions do.
* **U2, U4**: `nth` and `nthD` use no axiom, and Lean's search finds our instances on numbers.
-/

namespace Cleap.Tests.BodyUses

/-! ## The definitions -/

inductive T where
  | z
  | s (t : T)
  | p (a b : T)

/-- What the definitions below call. The calls are what must be found. -/
def leaf (n : Nat) : Nat := n
def node (a b : Nat) : Nat := a + b

/-- A structural recursion. -/
def structural : T → Nat
  | .z => leaf 0
  | .s t => leaf (structural t)
  | .p a b => node (structural a) (structural b)

/-- A structural recursion with a match inside a match. -/
def nested : T → T → Nat
  | .z, _ => leaf 0
  | .s t, u => match u with
    | .z => node (nested t .z) 1
    | .s v => leaf (nested t v)
    | .p a _ => match a with
      | .z => leaf 1
      | _ => nested t a
  | .p a b, u => node (nested a u) (nested b u)

mutual
  /-- Two structural recursions, each by way of the other. -/
  def mutualA : T → Nat
    | .z => leaf 0
    | .s t => mutualB t
    | .p a _ => mutualB a
  def mutualB : T → Nat
    | .z => node 0 1
    | .s t => mutualA t
    | .p _ b => mutualA b
end

/-- A recursion on a measure in `Nat`. -/
def onMeasure (n : Nat) : Nat :=
  if h : n < 2 then leaf n else node (onMeasure (n / 2)) 1
termination_by n
decreasing_by omega

/-- A recursion on a pair of measures, in lexicographic order. -/
def onPair (n m : Nat) : Nat :=
  match n, m with
  | 0, m => leaf m
  | n + 1, 0 => onPair n 1
  | n + 1, m + 1 => node (onPair n (m + 2)) (onPair (n + 1) m)
termination_by (n, m)

mutual
  /-- Two recursions on a measure, each by way of the other. -/
  def measureA (n : Nat) : Nat := if h : n < 2 then leaf n else measureB (n / 2)
  termination_by n
  decreasing_by omega
  def measureB (n : Nat) : Nat := if h : n < 2 then node n n else measureA (n / 2)
  termination_by n
  decreasing_by omega
end

/-- A recursion as a least fixed point. -/
def fixpoint (n : Nat) : Option Nat :=
  if n < 2 then some (leaf n) else do
    let m ← fixpoint (n / 2 + n % 2)
    return node m 1
partial_fixpoint

/-! ## U3a: the calls are found -/

open Lean Cleap.Meta

/-- Which of `leaf` and `node` the body of `f` uses, by `bodyUses`. -/
def calls (f : Name) : CoreM (List Name) := do
  let used ← bodyUses f
  return [``leaf, ``node].filter used.contains

/-- Fails unless the body of `f` is seen to use both. -/
def requireCalls (f : Name) : CoreM Unit := do
  let found ← calls f
  unless found == [``leaf, ``node] do
    throwError "`bodyUses {f}` finds {found} of `leaf` and `node`; Lean {Lean.versionString} may put the body \
      into an auxiliary definition that `Cleap.Meta.usesThrough` doesn't look into"

run_cmd Elab.Command.liftCoreM do
  for f in [``structural, ``nested, ``onMeasure, ``onPair, ``fixpoint] do requireCalls f

-- Each member of a mutual recursion calls one of them itself, and that one must be found. The other is its
-- partner's. Lean may put both bodies into one auxiliary, and then the answer has both.
run_cmd Elab.Command.liftCoreM do
  for (f, own) in [(``mutualA, ``leaf), (``mutualB, ``node), (``measureA, ``leaf), (``measureB, ``node)] do
    unless (← calls f).contains own do throwError "`bodyUses {f}` doesn't find `{own}`"

/-! ### A theorem's proof is there

`ConstantInfo.value?` answers `none` for a theorem on 4.36.0, and gave the proof on 4.25.0. -/

theorem leafSame (n : Nat) : leaf n = leaf n := (fun m => Eq.refl (leaf m)) n

run_cmd Elab.Command.liftCoreM do
  let some ci := (← getEnv).find? ``leafSame | throwError "no `leafSame`"
  let some proof := valueOrProof? ci | throwError "`valueOrProof?` gives no proof for a theorem"
  unless proof.getUsedConstants.contains ``leaf do throwError "the proof doesn't name `leaf`"

/-! ### Where the answer isn't known, there is none -/

-- An auxiliary of a form that no version of Lean makes, with a call inside, and a definition that uses it.
run_cmd Elab.Command.liftCoreM do
  let nat := mkConst ``Nat
  let define (n : Name) (v : Expr) : CoreM Unit :=
    addDecl (.defnDecl { name := n, levelParams := [], type := .forallE `n nat nat .default, value := v,
                         hints := .abbrev, safety := .safe })
  define (``leaf ++ `_strange) (.lam `n nat (.app (mkConst ``leaf) (.bvar 0)) .default)
  define `Cleap.Tests.BodyUses.viaStrange (mkConst (``leaf ++ `_strange))

/--
error: what the body of `Cleap.Tests.BodyUses.viaStrange` uses: `Cleap.Tests.BodyUses.leaf._strange` is an auxiliary definition of a form that `Cleap.Meta.usesThrough` doesn't know; say in `Cleap.Meta.auxiliaryForms` whether it holds a part of a program
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do let _ ← bodyUses `Cleap.Tests.BodyUses.viaStrange

/--
error: what the body of `Cleap.Tests.BodyUses.absent` uses isn't known: `Cleap.Tests.BodyUses.absent` isn't declared
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do let _ ← bodyUses `Cleap.Tests.BodyUses.absent

/-- A definition whose author gave it such a name is an ordinary constant: it has a place in this file. -/
def _mine (n : Nat) : Nat := leaf n
def viaMine (n : Nat) : Nat := _mine n
run_cmd Elab.Command.liftCoreM do
  unless (← bodyUses ``viaMine).contains ``_mine do throwError "`_mine` isn't found"

/-! ### R2 of step I21: "no body to read" is never "a body that uses nothing"

Each case has an answer of its own: opaque, an axiom, no body by its kind, not declared (above), a body that isn't
loaded, an extension that isn't loaded, an auxiliary inside an auxiliary. -/

/-- A body that uses nothing. This alone gives the empty answer. -/
def usesNothing (n : Nat) : Nat := n
opaque sealedLeaf : Nat → Nat := leaf
/-- An opaque constant for the logic: its program is in another declaration. -/
partial def loops (n : Nat) : Nat := node (loops (leaf n)) 0

/-- What `usesOf` answers, as text. -/
def answer (env : Environment) (n : Name) : String := match usesOf env n with
  | .ok used => s!"uses {used.filter (#[``Nat].contains · == false)}"
  | .error why => why

/--
info: uses #[]
what the body of `Cleap.Tests.BodyUses.sealedLeaf` uses isn't known: it is opaque, so its value needn't be its program
what the body of `Cleap.Tests.BodyUses.loops` uses isn't known: it is opaque, so its value needn't be its program
what the body of `propext` uses isn't known: it is an axiom
what the body of `Cleap.Tests.BodyUses.T.s` uses isn't known: a constant of its kind has no body
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo ("\n".intercalate ([``usesNothing, ``sealedLeaf, ``loops, ``propext, ``T.s].map (answer env)))

-- A body that isn't loaded: a client's view of a file with a `module` header.
/--
info: what the body of `KicsLean.Linear.checkClose` uses isn't known: the body isn't loaded
-/
#guard_msgs in
run_cmd do
  let env ← importModules #[{ module := `KicsLean.Linear }] {} (level := .exported)
  logInfo (answer env `KicsLean.Linear.checkClose)

-- An extension that isn't loaded: without the places in source files, `_mine` can't be told from an auxiliary
-- of a form that nobody has classed, and the answer is that error, not one without `leaf`.
/--
info: what the body of `Cleap.Tests.BodyUses.viaMine` uses: `Cleap.Tests.BodyUses._mine` is an auxiliary definition of a form that `Cleap.Meta.usesThrough` doesn't know; say in `Cleap.Meta.auxiliaryForms` whether it holds a part of a program
-/
#guard_msgs in
run_cmd do logInfo (answer (declRangeExt.modifyState (asyncMode := .mainOnly) (← getEnv) fun _ => {}) ``viaMine)

-- An auxiliary inside an auxiliary: the call is found through both, and a fault of the inner one isn't lost.
run_cmd Elab.Command.liftCoreM do
  let nat := mkConst ``Nat
  let type := .forallE `n nat nat .default
  let define (n v : Name) : CoreM Unit :=
    addDecl (.defnDecl { name := n, levelParams := [], type, value := mkConst v, hints := .abbrev, safety := .safe })
  let sealed (n v : Name) : CoreM Unit :=
    addDecl (.opaqueDecl { name := n, levelParams := [], type, value := mkConst v, isUnsafe := false, all := [n] })
  let test := `Cleap.Tests.BodyUses
  define (test ++ `twice ++ `_unary ++ `_f) ``leaf
  define (test ++ `twice ++ `_unary) (test ++ `twice ++ `_unary ++ `_f)
  define (test ++ `twice) (test ++ `twice ++ `_unary)
  sealed (test ++ `shut ++ `_unary ++ `_f) ``leaf
  define (test ++ `shut ++ `_unary) (test ++ `shut ++ `_unary ++ `_f)
  define (test ++ `shut) (test ++ `shut ++ `_unary)

/--
info: uses #[Cleap.Tests.BodyUses.twice._unary, Cleap.Tests.BodyUses.twice._unary._f, Cleap.Tests.BodyUses.leaf]
what the body of `Cleap.Tests.BodyUses.shut` uses: the body of the auxiliary definition `Cleap.Tests.BodyUses.shut._unary._f` isn't available, so what it uses isn't known
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo ("\n".intercalate ([`twice, `shut].map fun n => answer env (`Cleap.Tests.BodyUses ++ n)))

#guard auxiliaryForm? `f._proof_1_2 == some "_proof"
#guard auxiliaryForm? `f._sizeOf_inst == some "_sizeOf_inst"
#guard auxiliaryForm? `f._f == some "_f"
#guard auxiliaryForm? `f.match_1 == none
#guard auxiliaryForm? `f.L == none

/-! ## U3, T1: recursion that isn't structural is refused -/

/-- What check 1 of the audit says of `n`, as if a generator had made these definitions. A generator records
every member of a mutual group: the group's auxiliary has the first member's name. -/
def refusedIn (env : Environment) (n : Name) : Array Name :=
  structuralViolations env ([``structural, ``nested, ``mutualA, ``mutualB, ``onMeasure, ``onPair, ``measureA,
    ``measureB, ``fixpoint].foldl (·.insert ·) NameSet.empty) n

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  for f in [``onMeasure, ``onPair, ``measureA, ``measureB, ``fixpoint] do
    if (refusedIn env f).isEmpty then
      throwError "the audit passes `{f}`, which isn't structural: Lean {Lean.versionString} compiles it by a \
        constant that `Cleap.Meta.nonStructural` doesn't name"
  for f in [``structural, ``nested, ``mutualA, ``mutualB] do
    unless (refusedIn env f).isEmpty do
      throwError "the audit refuses `{f}`, which is structural: {refusedIn env f}"

/-! ## U2 and U4: positions, and core's instances -/

#guard KicsLean.nth [3, 5] 0 == some 3
#guard KicsLean.nth [3, 5] 1 == some 5
#guard KicsLean.nth [3, 5] 2 == none
#guard KicsLean.nthD [3, 5] 1 0 == 5
#guard KicsLean.nthD [3, 5] 2 0 == 0

/-- info: 'KicsLean.nth' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.nth
/-- info: 'KicsLean.nthD' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.nthD

-- The instances that Lean's search finds are ours, and none depends on choice.
run_cmd Elab.Command.liftTermElabM do
  for (goal, ours) in [(← `(BEq Int), ``KicsLean.instBEqInt), (← `(LawfulBEq Int), ``KicsLean.instLawfulBEqInt),
      (← `(LawfulBEq Nat), ``KicsLean.instLawfulBEqNat), (← `(BEq String), ``KicsLean.instBEqString),
      (← `(LawfulBEq String), ``KicsLean.instLawfulBEqString),
      (← `(Std.IsLinearOrder Int), ``KicsLean.instIsLinearOrderInt),
      (← `(Std.IsPreorder Int), ``KicsLean.instIsPreorderInt)] do
    let found ← Meta.synthInstance (← Elab.Term.elabType goal)
    unless found.isConstOf ours do throwError "Lean finds {found} for {goal}, not `{ours}`"
    if (← collectAxioms ours).contains ``Classical.choice then throwError "`{ours}` depends on choice"

end Cleap.Tests.BodyUses
