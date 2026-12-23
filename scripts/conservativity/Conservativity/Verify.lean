import Lean
import Conservativity.Interface

/-!
# Judging a certificate (step I17B, part 3)

`verify` is given the certificate that `rebuild` wrote, the tree it was made from, and the budgets. It
trusts nothing that `rebuild` says, and shares no code with it, so that a fault there can't replace a
conclusion or lose a proof unseen. It checks that

1. **the mapping is the identity.** Every constant of the certificate is the tree's constant of the same
   name, equal in every field, but for the bodies of the three interface declarations; and those three
   bodies are the reviewed ones of `Conservativity.Interface`, at the unchanged types;
2. **nothing is lost.** Every root has a constant in the certificate;
3. **the proofs check**, by Lean's own `Lean.Kernel.Environment.replay`, from an empty environment;
4. **each root keeps its budget**: the axioms it uses in the certificate are among those it used on Lean
   4.36.0, or, for a name that Lean 4.36.0 didn't make, within the policy of L13;
5. **no computation is cleared.** For anything but a proof the *stock* axioms count: a generated computation
   has none there either.

It also says which statements are the original ones in every respect, and which are to be read over the
reference, because their meaning reaches the recursion.
-/

open Lean

namespace Conservativity.Verify

/-- What is wrong with a certificate. Each kind has a control that shows it (`ControlsMain.lean`). -/
inductive Violation where
  | toolchain (found : String)
  | interface (name : Name) (why : String)
  | altered (name : Name) (field : String)
  | foreign (name : Name)
  | twice (name : Name)
  | missing (root : Name)
  | kernel (message : String)
  | budget (root : Name) (extra : List Name) (path : List Name)
  | computation (root : Name) (stock : List Name)
  deriving Inhabited

def Violation.kind : Violation → String
  | .toolchain .. => "toolchain" | .interface .. => "interface" | .altered .. => "altered"
  | .foreign .. => "foreign" | .twice .. => "twice" | .missing .. => "missing" | .kernel .. => "kernel"
  | .budget .. => "budget" | .computation .. => "computation"

def Violation.render : Violation → String
  | .toolchain v => s!"toolchain: this is Lean {v}"
  | .interface n w => s!"interface: {n}: {w}"
  | .altered n f => s!"altered: {n}: its {f} isn't the tree's"
  | .foreign n => s!"foreign: {n} isn't in the tree"
  | .twice n => s!"twice: {n} occurs twice"
  | .missing n => s!"missing: {n} has no rebuilt declaration"
  | .kernel m => s!"kernel: {m}"
  | .budget n e p => s!"budget: {n} uses {e}: {" → ".intercalate (p.map toString)}"
  | .computation n s => s!"computation: {n} uses {s} in the stock build"

/-- What an audited constant may use, and what kind of constant it is. -/
structure Root where
  name : Name
  /-- The axioms allowed to its rebuilt declaration. -/
  budget : List Name
  /-- A generated computation: judged by the stock build alone, and allowed nothing. -/
  computation : Bool
  stock : List Name

/-- The version that the interface was reviewed for. A different one needs a new review. -/
def reviewedVersion : String := "4.37.1"

/-! ## The mapping -/

/-- The three declarations whose bodies differ. A list of its own: were `rebuild` to swap a fourth, that one
would be reported as altered. -/
def interfaceNames : List (Name × Name) :=
  [(`WellFounded.fixF, ``Conservativity.fixF),
   (`WellFounded.fixGraph_fixF, ``Conservativity.fixGraph_fixF),
   (`WellFounded.fixF_eq, ``Conservativity.fixF_eq)]

/-- The first field in which two constants differ, bodies included. -/
def difference? (a b : ConstantInfo) : Option String :=
  if a.levelParams != b.levelParams then some "list of universe parameters"
  else if a.type != b.type then some "statement"
  else match a, b with
    | .defnInfo x, .defnInfo y =>
      if x.value != y.value then some "body" else if x.safety != y.safety then some "safety"
      else if x.all != y.all then some "group" else none
    | .thmInfo x, .thmInfo y =>
      if x.value != y.value then some "proof" else if x.all != y.all then some "group" else none
    | .opaqueInfo x, .opaqueInfo y =>
      if x.value != y.value then some "body" else if x.isUnsafe != y.isUnsafe then some "safety"
      else if x.all != y.all then some "group" else none
    | .axiomInfo x, .axiomInfo y => if x.isUnsafe != y.isUnsafe then some "safety" else none
    | .quotInfo x, .quotInfo y => if x.kind == y.kind then none else some "kind"
    | .ctorInfo x, .ctorInfo y => if x == y then none else some "constructor"
    | .recInfo x, .recInfo y => if x == y then none else some "recursor"
    | .inductInfo x, .inductInfo y =>
      if x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all && x.ctors == y.ctors
          && x.numNested == y.numNested && x.isRec == y.isRec && x.isUnsafe == y.isUnsafe
          && x.isReflexive == y.isReflexive then none else some "group of types"
    | _, _ => some "kind"

/-- The body of a definition or theorem. -/
def bodyOf? : ConstantInfo → Option Expr
  | .defnInfo d => some d.value
  | .thmInfo t => some t.value
  | _ => none

/-- Renames the realisation's constants to the stock ones: the reading under which bodies are compared. -/
def renamed (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (interfaceNames.find? (·.2 == n)).map fun (stock, _) => .const stock us
    | _ => none

/-- Checks one interface declaration: the type is the tree's, the body the reviewed one. -/
def checkInterface (tree : Name → Option ConstantInfo) (stock real : Name) (cert : ConstantInfo) :
    List Violation :=
  match tree stock, tree real with
  | some s, some r =>
    let read (e : Expr) : Expr := renamed (e.instantiateLevelParams r.levelParams (cert.levelParams.map .param))
    if cert.levelParams != s.levelParams || cert.type != s.type then [.interface stock "another type than the tree's"]
    else if read r.type != s.type then [.interface stock "the tree's type isn't the reviewed one"]
    else match bodyOf? cert, bodyOf? r with
      | some b, some v =>
        if b != read v then [.interface stock "the body isn't the reviewed one"]
        else if (cert matches .thmInfo _) != (s matches .thmInfo _) then [.interface stock "another kind"]
        else []
      | _, _ => [.interface stock "no body"]
  | _, _ => [.interface stock "not declared"]

/-- Parts 1 and 2: the mapping and the roots. -/
def checkMapping (tree : Name → Option ConstantInfo) (cert : Array ConstantInfo) (roots : Array Root) :
    Array Violation := Id.run do
  let mut out := #[]
  let mut seen : NameSet := {}
  for ci in cert do
    if seen.contains ci.name then out := out.push (.twice ci.name)
    seen := seen.insert ci.name
    match interfaceNames.find? (·.1 == ci.name) with
    | some (stock, real) => out := out ++ checkInterface tree stock real ci
    | none => match tree ci.name with
      | none => out := out.push (.foreign ci.name)
      | some t => if let some field := difference? ci t then out := out.push (.altered ci.name field)
  for r in roots do
    unless seen.contains r.name do out := out.push (.missing r.name)
  return out

/-! ## The axioms, and the reading of the statements -/

/-- The constants in the certificate, numbered, with what each mentions. -/
structure Graph where
  consts : Array ConstantInfo
  index : Std.HashMap Name Nat
  uses : Array (Array Nat)

/-- What a constant mentions. For an inductive type, its constructors belong to it. -/
def mentions (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo t => t.value.getUsedConstants
    | .opaqueInfo o => o.value.getUsedConstants
    | .inductInfo i => (i.ctors ++ i.all).toArray
    | .ctorInfo c => #[c.induct]
    | .recInfo r => r.all.toArray ++ r.rules.toArray.flatMap (·.rhs.getUsedConstants)
    | _ => #[]

def Graph.of (consts : Array ConstantInfo) : Graph :=
  let index : Std.HashMap Name Nat :=
    (consts.foldl (init := (({} : Std.HashMap Name Nat), 0)) fun (m, i) ci => (m.insert ci.name i, i + 1)).1
  { consts, index, uses := consts.map fun ci => (mentions ci).filterMap (index[·]?) }

/-- The least assignment of sets to the constants with `own i ⊆ s i`, and `s j ⊆ s i` wherever `i` uses `j` and
`follow i`. Repeated passes until nothing changes, so cycles (a type and its constructors) need no care.
Sets are bits of a number. -/
partial def Graph.least (g : Graph) (own : Nat → Nat) (edges : Nat → Array Nat) : Array Nat := Id.run do
  let mut s : Array Nat := (Array.range g.consts.size).map own
  let mut changed := true
  while changed do
    changed := false
    for i in [0:s.size] do
      let new := (edges i).foldl (fun acc j => acc ||| s[j]!) s[i]!
      if new != s[i]! then
        s := s.set! i new
        changed := true
  return s

/-- A path from `i` to a constant with bit `b` of its own, through constants that have it. -/
def Graph.path (g : Graph) (s : Array Nat) (own : Nat → Nat) (b i : Nat) : List Name := Id.run do
  let mut from_ : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert i i
  let mut queue := #[i]
  let mut k := 0
  while k < queue.size do
    let v := queue[k]!
    k := k + 1
    if (own v).testBit b then
      let mut out := [g.consts[v]!.name]
      let mut w := v
      while from_[w]! != w do
        w := from_[w]!
        out := g.consts[w]!.name :: out
      return out
    for u in g.uses[v]! do
      if s[u]!.testBit b && !from_.contains u then
        from_ := from_.insert u v
        queue := queue.push u
  return []

/-- What a verdict says about the certificate. -/
structure Report where
  violations : Array Violation
  /-- The axioms of each root, rebuilt. -/
  axioms : Std.HashMap Name (List Name)
  /-- Roots whose statement reaches the recursion, so that it is read over the reference. -/
  interpreted : NameSet

/-- **The verdict.** `tree` is the stock environment, `cert` the certificate. -/
def judge (tree : Name → Option ConstantInfo) (cert : Array ConstantInfo) (roots : Array Root)
    (version : String := Lean.versionString) : IO Report := do
  let mut out := checkMapping tree cert roots
  unless version == reviewedVersion do out := out.push (.toolchain version)
  -- The kernel, on the certificate and nothing else.
  let consts : Std.HashMap Name ConstantInfo := cert.foldl (fun m ci => m.insert ci.name ci) {}
  try
    let empty := (← mkEmptyEnvironment).toKernelEnv
    discard <| empty.replay consts
  catch e => out := out.push (.kernel (toString e))
  -- The axioms.
  let g := Graph.of cert
  let axs := cert.filterMap fun ci => if ci matches .axiomInfo _ then some ci.name else none
  let bit (n : Name) : Nat := match axs.findIdx? (· == n) with | some k => 1 <<< k | none => 0
  let own (i : Nat) : Nat := bit g.consts[i]!.name
  let sets := g.least own (g.uses[·]!)
  let mut axioms : Std.HashMap Name (List Name) := {}
  for r in roots do
    if let some i := g.index[r.name]? then
      let used := (axs.toList.zipIdx.filter fun (_, k) => sets[i]!.testBit k)
      axioms := axioms.insert r.name (used.map (·.1))
      let extra := used.filter fun (a, _) => !r.budget.contains a
      if let (_, k) :: _ := extra then
        out := out.push (.budget r.name (extra.map (·.1)) (g.path sets own k i))
    if r.computation && !r.stock.isEmpty then out := out.push (.computation r.name r.stock)
  -- The statements. What a statement means doesn't depend on the proofs of the theorems it mentions.
  let meaning (i : Nat) : Array Nat := match g.consts[i]! with
    | .thmInfo t => t.type.getUsedConstants.filterMap (g.index[·]?)
    | _ => g.uses[i]!
  let recursion := g.least (fun i => if g.consts[i]!.name == `WellFounded.fixF then 1 else 0) meaning
  let interpreted := roots.foldl (init := ({} : NameSet)) fun s r =>
    match g.index[r.name]? with
    | none => s
    | some i =>
      let stmt := g.consts[i]!.type.getUsedConstants.filterMap (g.index[·]?)
      if stmt.any (recursion[·]! != 0) then s.insert r.name else s
  return { violations := out, axioms, interpreted }

end Conservativity.Verify
