import NatRecursion.Transitions
import NatRecursion.Candidate

/-!
# The judge

It gets a tree of compiled files, the release's own core, and what the baseline version says of the same sources. It
believes no list of what to check: the roots are what the modules declare.

1. **Core.** Every constant of core that the roots reach must be the release's, type and body. The one exception is
   the body of `Nat.strongRecOn`, where the `Arm` says which body the files must have: the release's, or `approved`,
   which is written out here. That is decided on the files as they are, before a body is replaced. So neither an
   altered helper nor an altered pair of definitions that agree with each other can pass.
2. **Kernel.** Each root and all it rests on are checked again from nothing (`replay`).
3. **Baseline.** No declaration of the baseline may be missing or have another statement, and none may need an axiom
   that it didn't need there. What the baseline doesn't have may use `propext` and `Quot.sound`, but no whole module
   may be new.

Names that the compiler makes, for matchers and equations, move between versions. They are checked like all others,
and a missing or changed one is counted apart (`auxiliary`). Such a name isn't enough: what has a place in the source,
here or in the baseline, was written by somebody and is excused from nothing.
-/

open Lean

namespace NatRecursion

def replaced : Name := ``Nat.strongRecOn

/-- The body that may stand for the release's:
`fun {motive} n ind => WellFounded.Nat.fix (fun n => n) ind n`. -/
def approved (u : Level) : Expr :=
  let nat : Expr := .const ``Nat []
  let lt (a b : Expr) := mkApp4 (.const ``LT.lt [.zero]) nat (.const ``instLTNat []) a b
  let motive := Expr.forallE `n nat (.sort u) .default
  let smaller (motive n : Expr) :=  -- `∀ m, m < n → motive m`, under the binder of `m` and of the proof
    Expr.forallE `m nat (.forallE `h (lt (.bvar 0) (n.liftLooseBVars 0 1)) (.app (motive.liftLooseBVars 0 2) (.bvar 1))
      .default) .default
  let step := Expr.forallE `n nat (.forallE `ih (smaller (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.bvar 1)) .default)
    .default
  .lam `motive motive (.lam `n nat (.lam `ind step
    (mkAppN (.const ``WellFounded.Nat.fix [1, u]) #[nat, .bvar 2, .lam `n nat (.bvar 0) .default, .bvar 0, .bvar 1])
    .default) .default) .implicit

-- `approved` is the definition whose equation is proved in `Candidate.lean`.
run_meta do
  let some (.defnInfo c) := (← getEnv).find? ``NatRecursion.strongRecOn | throwError "no candidate"
  let some s := (← getEnv).find? replaced | throwError "no {replaced}"
  let us := s.levelParams.map Level.param
  unless c.value.instantiateLevelParams c.levelParams us == approved us.head! do
    throwError "the approved body isn't the candidate's:{indentExpr c.value}"
  unless c.type.instantiateLevelParams c.levelParams us == s.type do
    throwError "the candidate has another type than {replaced}"

/-- The release's core with the change. -/
def withChange (src : Source) : Source := fun n =>
  if n != replaced then src n else match src n with
    | some (.defnInfo d) => some (.defnInfo { d with value := approved (.param d.levelParams.head!) })
    | c => c

/-! ## Core against the release -/

def sameConstant (a b : ConstantInfo) : Bool :=
  kindOf a == kindOf b && a.levelParams == b.levelParams && a.type == b.type && bodyOf? a == bodyOf? b
    && match a, b with
      | .recInfo a, .recInfo b => a.rules.map (·.rhs) == b.rules.map (·.rhs) && a.k == b.k
        && a.numParams == b.numParams && a.numIndices == b.numIndices && a.numMotives == b.numMotives
        && a.numMinors == b.numMinors
      | .inductInfo a, .inductInfo b => a.ctors == b.ctors && a.all == b.all && a.numParams == b.numParams
      | _, _ => true

/-- What is wrong with a constant of core, if anything. Not every constant of the tree need be in core: `none` for
the release means that the tree has it from elsewhere. -/
def coreFault (release : Source) (further : NameMap (List ConstantInfo)) (c : ConstantInfo) : Option String :=
  match release c.name with
  | none => some "isn't in the release's core"
  | some r => if sameConstant c r || ((further.find? c.name).getD []).any (sameConstant c) then none
    else if c.type != r.type || c.levelParams != r.levelParams then some "has another type than in the release"
    else some "has another body than in the release"

/-- What is judged. -/
inductive Arm where
  /-- The release as it is. -/
  | stock
  /-- Files compiled over the release, with the approved body put in its place here: the frozen proofs. -/
  | frozen
  /-- Files compiled over a core that has the approved body. Nothing is replaced. -/
  | rebuilt
  deriving BEq, Repr

/-- What is wrong with the operator under review in the files as they are. -/
def operatorFault (arm : Arm) (tree release : Source) : Option String :=
  let expected := if arm == .rebuilt then withChange release else release
  match tree replaced, expected replaced with
  | some c, some e => if sameConstant c e then none else
    some s!"isn't {if arm == .rebuilt then "the approved one" else "the release's"} in the files"
  | _, _ => some "is missing"

/-! ## The verdict -/

/-- The last component, or one before it, is of a kind that Lean numbers or reserves. Somebody may write one too. -/
def looksMade (n : Name) : Bool :=
  let made (s : String) := s.startsWith "_" || ["match_", "eq_", "congr_eq_", "proof_"].any fun p =>
    s.startsWith p && (s.drop p.length).toString.any Char.isDigit
  let parts := n.components.filterMap fun | .str _ s => some s | _ => none
  -- a private name begins with `_private`, which says nothing
  (parts.filter (· != "_private")).any fun s => made s || ["splitter", "eq_def", "eq_unfold", "ctorIdx"].contains s

inductive Outcome where
  | kept | newName | gains | newGains | changed | refused | blocked
  deriving BEq, Repr

def Outcome.text : Outcome → String
  | .kept => "within its budget" | .newName => "new, within the policy" | .gains => "over its budget"
  | .newGains => "new, over the policy" | .changed => "another statement" | .refused => "refused by the kernel"
  | .blocked => "rests on something refused"

def Outcome.passes : Outcome → Bool | .kept | .newName => true | _ => false

structure Judged where
  name : Name
  module : Name
  auxiliary : Bool
  outcome : Outcome
  row : Row
  baseline : Option Row
  /-- Its statement is the same text, and rests on a definition or type that isn't the baseline's. -/
  readOver : Bool
  /-- The same, and on one that is neither convertible nor proved equal to the baseline's. -/
  meansOther : Bool
  /-- Its statement rests on the operator under review, through definitions. -/
  restsOnReplaced : Bool

/-- A theorem that somebody wrote or that one of our commands made, and none of those that Lean adds to a declaration of
its own accord: parts of proofs, equations, the three laws of each constructor, and the equation of a type's recursion. -/
def isClaim (src : Source) (written : Bool) (c : ConstantInfo) : Bool :=
  let ofType := match c.name with
    | .str (.str _ r) "eq" => r.startsWith "brecOn"
    | .str k s => ["inj", "injEq", "sizeOf_spec"].contains s && (src k matches some (.ctorInfo _))
    | _ => false
  c matches .thmInfo _ && (written || !(looksMade c.name || ofType))

/-- A definition or type that a root reaches and that isn't the baseline's. -/
structure Definition where
  name : Name
  verdict : Verdict
  /-- The change that this one is laid to; its own name if there is no other. -/
  cause : Name
  /-- How many of the roots have a statement that reaches it, and how many of these are claims (`isClaim`). -/
  statements : Nat
  claims : Nat

structure Report where
  judged : Array Judged := #[]
  /-- Constants of core that aren't the release's, and constructors and recursors that aren't the kernel's, with what
  is wrong. -/
  core : Array (Name × String) := #[]
  /-- In the baseline and not in the tree. The names are encoded, and the flag is for compiler-made ones. -/
  missing : Array (String × Bool) := #[]
  /-- Definitions reached that aren't the baseline's. They don't fail by themselves, since a new version changes many;
  `ledger.py` compares them, with their hashes, with those that were looked at. -/
  definitions : Array Definition := #[]
  /-- Modules that declare something and of which the baseline says nothing. -/
  newModules : Array Name := #[]
  state : State

structure Input where
  arm : Arm
  /-- The tree's constants as the files have them, core included. -/
  tree : Source
  /-- The release's core. -/
  release : Source
  isCore : Name → Bool
  /-- Has a place in the source (`isWritten`). -/
  written : Name → Bool
  roots : Array (Name × Name)
  /-- Further proofs in the release of a lemma that it has. -/
  further : NameMap (List ConstantInfo) := {}
  baseline : Std.HashMap String Row
  /-- Which modules are in question: a baseline row of another module isn't missed. -/
  baselineRows : Array Row
  /-- The baseline's declarations themselves. A row only speeds up the search for a difference. -/
  records : Std.HashMap Name Record
  /-- For a definition of core, a theorem that it is equal to the baseline's; and where these theorems are. -/
  laws : NameMap Name := {}
  lawSource : Source := fun _ => none

/-- What a statement means depends on the types and definitions it reaches, and on no proof. -/
def meaning (src : Source) : Source := fun n => (src n).map fun
  | .thmInfo t => .axiomInfo { t with isUnsafe := false }
  | c => c

/-- The definitions and types reached that aren't the baseline's. A type is one unit: a change in any part of it, a
constructor or a rule of its recursor, is a change of all of it (J3). What the baseline doesn't have can only be
reached through something that is changed itself. -/
def changedOf (found : Array ConstantInfo) (records : Std.HashMap Name Record) : Array Name :=
  found.filterMap fun c =>
    if c matches .axiomInfo _ then none else
    (records[c.name]?).bind fun b => if b.same (recordOf c) then none else some c.name

/-- Everything that the baseline's versions of `changed` are made of. -/
def partsOf (records : Std.HashMap Name Record) (changed : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := changed
  let mut i := 0
  while h : i < todo.size do
    for e in ((records[todo[i]]?).map (·.terms)).getD [] do
      for n in e.getUsedConstants do
        unless seen.contains n do
          seen := seen.insert n
          todo := todo.push n
    i := i + 1
  return todo

/-- Whether two declarations state the same. The statement of a theorem is all that its record has. -/
def sameStatement (a b : Record) : Bool := a.levels == b.levels && a.terms.head? == b.terms.head?

/-- What `Laws.lean` proves. -/
def lawsOf : NameMap Name := ({} : NameMap Name).insert ``List.utf8Encode `NatRecursion.utf8Encode

def policy : List String := [``propext, ``Quot.sound].map encode

/-- The name that `encode` wrote. -/
partial def decode (s : String) : Name :=
  let rec go : List Char → Name → Name
    | [], n => n
    | ' ' :: cs, n => go cs n
    | '"' :: cs, n =>
      let rec part : List Char → List Char → String × List Char
        | '\\' :: c :: cs, acc => part cs (c :: '\\' :: acc)
        | '"' :: cs, acc => (String.ofList acc.reverse, cs)
        | c :: cs, acc => part cs (c :: acc)
        | [], acc => (String.ofList acc.reverse, [])
      let (p, rest) := part cs []
      go rest (.str n p)
    | cs, n =>
      let digits := cs.takeWhile Char.isDigit
      if digits.isEmpty then n else go (cs.drop digits.length) (.num n ((String.ofList digits).toNat?.getD 0))
  go s.toList .anonymous

def judge (i : Input) : IO Report := do
  let names := i.roots.map (·.1)
  let tree := if i.arm == .frozen then withChange i.tree else i.tree
  let (_, reached) := graph tree names
  let core := (operatorFault i.arm i.tree i.release).toArray.map (replaced, ·) ++ reached.filterMap fun c =>
    if i.isCore c.name && c.name != replaced then (coreFault i.release i.further c).map (c.name, ·) else none
  let state ← replay tree names
  -- The kernel makes the constructors and recursors itself. The tree's must be those.
  let made := reached.filterMap fun c =>
    if !(c matches .ctorInfo _ || c matches .recInfo _) then none else
    match state.kenv.find? c.name with
    | some k => if sameConstant c k then none else some (c.name, "isn't what the kernel makes")
    | none => none
  let reach := reaching (state.kenv.find? ·) names
  let refused : NameSet := state.refused.foldl (·.insert ·.1) {}
  let (users, found) := graph (meaning tree) names
  let changed := changedOf found i.records
  -- The laws are checked like the roots, on the constants of the tree where it has them. One with an axiom that a
  -- root couldn't have isn't used.
  let withLaws : Source := fun n => (tree n).or (i.lawSource n)
  let proved ← i.laws.foldlM (fun s _ law => visit withLaws (unitOf withLaws law) s) state
  let lawAxioms := reaching (proved.kenv.find? ·) (i.laws.toList.map (·.2)).toArray
  let laws := i.laws.foldl (fun (m : NameMap Name) n law =>
    if proved.done.contains law && (axiomsOf lawAxioms law).all fun a => policy.contains (encode a) then m.insert n law
    else m) {}
  -- An old definition may be made of constants that no root uses any more, and that the release still has.
  let all : Source := fun n => (withLaws n).or (i.release n)
  let parts ← (partsOf i.records changed).foldlM (fun s n => visit all (unitOf all n) s) proved
  let verdicts ← compare parts.kenv i.records laws changed
  let statements := i.roots.filterMap fun (n, _) => (tree n).map fun c =>
    (n, isClaim tree (i.written n) c, c.type.getUsedConstants)
  -- What each statement needs of its levels, where a type has moved to another universe.
  let changedSet : NameSet := changed.foldl (·.insert ·) {}
  let moved := changed.foldl (fun (m : NameMap (Level × Level)) n =>
    match (i.records[n]?, tree n) with
    | (some old, some new) => match movedSorts old (recordOf new) with | some s => m.insert n s | none => m
    | _ => m) {}
  let needing : Needing :=
    { record := fun old n => if old then i.records[n]? else (tree n).map recordOf, changed := changedSet, moved }
  let needsOfRoot : NeedM (NameMap (List Name)) := i.roots.foldlM (init := {}) fun m (n, _) => do
    let some c := tree n | return m
    let r := recordOf c
    let needs ← needsOf (fun k => (needing.record false k).map (·.levels)) (needing.of false) (usesIn (r.terms.take 1))
    return if needs.isEmpty then m else m.insert n (needs.map (·.1)).eraseDups
  let needs : NameMap (List Name) := if moved.isEmpty then {} else (needsOfRoot.run {}).1
  let definitions := changed.map fun name =>
    let (verdict, cause) := verdicts.getD name (.incomparable "not looked at", name)
    let on := dependents users #[name]
    let resting := statements.filter fun (_, _, uses) => uses.any on.contains
    -- For a type in another universe, only the claims that use it where that matters.
    let resting' := if verdict == .moved then resting.filter fun (n, _) => ((needs.find? n).getD []).contains name else resting
    { name, verdict, cause, statements := resting.size, claims := (resting'.filter (·.2.1)).size : Definition }
  let over := dependents users changed
  let other := dependents users (definitions.filterMap fun d => if d.verdict.keeps || d.verdict == .moved then none else some d.name)
  let under := dependents users #[replaced]
  let mut judged := #[]
  for (n, m) in i.roots do
    let some c := tree n | continue
    let record := recordOf c
    let row := rowOf c record.hash m (axiomsOf reach n) (i.written n)
    let old := i.baseline[row.name]?
    let budget := (old.map (·.axioms)).getD policy
    let outcome : Outcome :=
      if refused.contains (unitOf tree n) then .refused
      else if (state.kenv.find? n).isNone then .blocked
      else if old.isSome && !(i.records[n]?).any (sameStatement record) then .changed
      else if row.axioms.any (!budget.contains ·) then if old.isSome then .gains else .newGains
      else if old.isSome then .kept else .newName
    judged := judged.push { name := n, module := m, outcome, row, baseline := old
                            auxiliary := looksMade n && !row.written && !old.any (·.written)
                            readOver := c.type.getUsedConstants.any over.contains
                            meansOther := c.type.getUsedConstants.any other.contains || needs.contains n
                            restsOnReplaced := c.type.getUsedConstants.any under.contains }
  let have_ : Std.HashSet String := judged.foldl (·.insert ·.row.name) {}
  let missing := i.baselineRows.filterMap fun r =>
    if have_.contains r.name then none else some (r.name, looksMade (decode r.name) && !r.written)
  let known : Std.HashSet String := i.baselineRows.foldl (·.insert ·.module) {}
  let newModules := (i.roots.foldl (fun (s : NameSet) r => s.insert r.2) {}).toArray.filter
    fun m => !known.contains (encode m)
  return { judged, newModules, core := core ++ made, missing, definitions, state }

/-- An auxiliary with another statement, or that is gone, is a matter of numbering. It must still pass the rest. -/
def Judged.passes (j : Judged) : Bool :=
  j.outcome.passes || (j.auxiliary && j.outcome == .changed && j.row.axioms.all fun a =>
    policy.contains a || (j.baseline.any (·.axioms.contains a)))

def Report.passes (r : Report) : Bool :=
  r.core.isEmpty && r.state.failed.isEmpty && r.judged.all (·.passes) && r.missing.all (·.2) && r.newModules.isEmpty
    && !r.judged.isEmpty

end NatRecursion
