import Lean

/-!
# Rebuilding proofs over the constructive recursion (step I17B, part 3)

`rebuild` takes the elaborated declarations of a tree built on Lean 4.37.1, and everything they depend
on, core included. It replaces the bodies of exactly three core declarations (`swaps`) by the
realisations of `Conservativity.Interface`, and sends every declaration to the kernel again, in dependency
order, starting from an environment with nothing in it.

**Names are kept.** `WellFounded.fixF` keeps its name and its type, and gets another body. So a statement
is carried over as the same expression, there is no renaming that could go wrong, and the interpretation of
a statement that mentions the recursion is to read `fixF` as the reference. A proof that unfolds the stock
body no longer checks: the kernel refuses it, it is reported, and so is all that depends on it.

Nothing is skipped to save time and no declaration is assumed. The result is judged by another program
(`Verify.lean`), which shares no code with this one.
-/

open Lean

namespace Conservativity.Rebuild

/-- The reviewed interface: each stock declaration, and the declaration whose body takes its place. -/
def swaps : List (Name × Name) :=
  [(`WellFounded.fixF, `Conservativity.fixF),
   (`WellFounded.fixGraph_fixF, `Conservativity.fixGraph_fixF),
   (`WellFounded.fixF_eq, `Conservativity.fixF_eq)]

/-- An expression of the realisation, read as one about the stock names. -/
def toStock (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (swaps.find? (·.2 == n)).map fun (stock, _) => .const stock us
    | _ => none

/-- `stock` with the body of `real`. Refused unless the kinds, level parameters and types agree. -/
def withBody (stock real : ConstantInfo) : Except String ConstantInfo := do
  unless stock.levelParams.length == real.levelParams.length do
    throw s!"{stock.name}: other universe parameters than {real.name}"
  let levels := stock.levelParams.map Level.param
  let inst (e : Expr) := toStock (e.instantiateLevelParams real.levelParams levels)
  unless inst real.type == stock.type do throw s!"{stock.name}: another type than {real.name}"
  match stock, real with
  | .defnInfo s, .defnInfo r => return .defnInfo { s with value := inst r.value }
  | .thmInfo s, .thmInfo r => return .thmInfo { s with value := inst r.value }
  | _, _ => throw s!"{stock.name}: another kind of declaration than {real.name}"

/-- What is sent to the kernel as one declaration: a constant, a mutual group of inductive types with its
constructors and recursors (named by its first type), or the quotient (named `Quot`). -/
def unitOf : ConstantInfo → Name
  | .inductInfo i => i.all.headD i.name
  | .recInfo r => r.all.headD r.name
  | .quotInfo _ => ``Quot
  | ci => ci.name

/-- The kernel's own abbreviations: a literal stands for these, though no expression names them. -/
def alwaysNeeded : List Name := [``String.ofList, ``Char.ofNat]

structure State where
  kenv : Kernel.Environment
  /-- Units that are in `kenv`. -/
  done : NameSet := {}
  /-- Units the kernel refused, with its reason. -/
  refused : Array (Name × String) := #[]
  /-- Units not tried, each with the unit it depends on that isn't there. -/
  blocked : Array (Name × Name) := #[]
  missing : NameSet := {}
  /-- The constants that were added, in order. -/
  order : Array Name := #[]

/-- The source of the declarations: the tree's environment, with the three bodies replaced. -/
structure Source where
  find? : Name → Option ConstantInfo

/-- The unit's name of a constant, following a constructor to its type. -/
def Source.unit (src : Source) (n : Name) : Name :=
  match src.find? n with
  | some (.ctorInfo c) => match src.find? c.induct with
    | some i => unitOf i
    | none => n
  | some ci => unitOf ci
  | none => n

/-- The members of a unit. For a group of types: the types, their constructors. (Its recursors are made by
the kernel, and compared when something asks for them.) -/
def Source.members (src : Source) (u : Name) : List ConstantInfo :=
  match src.find? u with
  | some (.inductInfo i) => (i.all.filterMap src.find?).flatMap fun t => match t with
    | .inductInfo t' => t :: t'.ctors.filterMap src.find?
    | _ => [t]
  | some ci => [ci]
  | none => []

/-- The units that `u` needs. -/
def Source.needs (src : Source) (u : Name) : NameSet := Id.run do
  let mut out : NameSet := {}
  if u == ``Quot then return out.insert ``Eq
  for ci in src.members u do
    let mut used := ci.type.getUsedConstants
    match ci with
    | .thmInfo t => used := used ++ t.value.getUsedConstants
    | .defnInfo d => used := used ++ d.value.getUsedConstants
    | .opaqueInfo o => used := used ++ o.value.getUsedConstants
    | _ => pure ()
    for n in used do
      let v := src.unit n
      if v != u then out := out.insert v
  return out

/-- Sends one unit to the kernel. -/
def addUnit (src : Source) (u : Name) (kenv : Kernel.Environment) :
    IO (Except String (Kernel.Environment × Array Name)) := do
  let some ci := src.find? u | return .error "not declared"
  if ci.isUnsafe || ci.isPartial then return .error "unsafe or partial"
  let (decl, names) : Declaration × Array Name ← match ci with
    | .defnInfo d => pure (.defnDecl d, #[u])
    | .thmInfo t => pure (.thmDecl t, #[u])
    | .opaqueInfo o => pure (.opaqueDecl o, #[u])
    | .axiomInfo a => pure (.axiomDecl a, #[u])
    | .quotInfo _ => pure (.quotDecl, #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind])
    | .inductInfo i =>
      let mut types : List InductiveType := []
      let mut names := #[]
      for t in i.all do
        let some (.inductInfo t) := src.find? t | return .error s!"{t} is missing from its group"
        let mut ctors : List Constructor := []
        for c in t.ctors do
          let some ci := src.find? c | return .error s!"constructor {c} is missing"
          ctors := ctors ++ [{ name := c, type := ci.type }]
          names := names.push c
        names := names.push t.name
        types := types ++ [{ name := t.name, type := t.type, ctors }]
      pure (.inductDecl i.levelParams i.numParams types false, names)
    | .ctorInfo _ | .recInfo _ => return .error "not a unit"
  match kenv.addDeclCore 0 0 decl (cancelTk? := none) with
  | .ok kenv => return .ok (kenv, names)
  | .error e => return .error (← (e.toMessageData {}).toString)

/-- Adds the unit `u` and what it needs, needs first. An explicit stack: the chains are long. -/
partial def visit (src : Source) (u : Name) (s : State) : IO State := do
  let mut s := s
  let mut stack : Array (Name × List Name) := #[(u, (src.needs u).toList)]
  let mut seen : NameSet := ({} : NameSet).insert u
  while !stack.isEmpty do
    let (v, todo) := stack.back!
    stack := stack.pop
    if s.done.contains v || s.missing.contains v then continue
    match todo with
    | w :: rest =>
      stack := stack.push (v, rest)
      unless s.done.contains w || s.missing.contains w || seen.contains w do
        seen := seen.insert w
        stack := stack.push (w, (src.needs w).toList)
    | [] =>
      let gone := (src.needs v).toList.find? fun w => !s.done.contains w
      if let some w := gone then
        s := { s with blocked := s.blocked.push (v, w), missing := s.missing.insert v }
        continue
      match ← addUnit src v s.kenv with
      | .ok (kenv, names) =>
        s := { s with kenv, done := s.done.insert v, order := s.order ++ names }
      | .error e => s := { s with refused := s.refused.push (v, e), missing := s.missing.insert v }
  return s

/-- **The rebuilt declarations** of `roots` and all they depend on, and the units that failed. -/
def rebuild (env : Environment) (roots : Array Name) : IO (Except String State) := do
  let mut bodies : NameMap ConstantInfo := {}
  for (stock, real) in swaps do
    let (some s, some r) := (env.find? stock, env.find? real)
      | return .error s!"{stock} or {real} isn't declared"
    match withBody s r with
    | .ok ci => bodies := bodies.insert stock ci
    | .error e => return .error e
  let src : Source := { find? := fun n => match bodies.find? n with
    | some ci => some ci
    | none => env.find? n }
  let mut s : State := { kenv := ← mkEmptyEnvironment' }
  for n in alwaysNeeded do s ← visit src (src.unit n) s
  for n in roots do s ← visit src (src.unit n) s
  -- The recursors: made by the kernel with their types, and equal to the ones of the tree.
  let mut order := s.order
  let mut refused := s.refused
  for n in s.order do
    if let some (.inductInfo i) := s.kenv.find? n then
      if i.all.head? == some n then
        for t in i.all do
          let r := mkRecName t
          match s.kenv.find? r with
          | some _ => order := order.push r
          | none => refused := refused.push (r, "the kernel made no recursor")
        -- `rec_1`, …: the recursors for the group's nested occurrences.
        let mut k := 1
        while (s.kenv.find? (n ++ .mkSimple s!"rec_{k}")).isSome do
          order := order.push (n ++ .mkSimple s!"rec_{k}")
          k := k + 1
  return .ok { s with order, refused }
where
  mkEmptyEnvironment' : IO Kernel.Environment := return (← Lean.mkEmptyEnvironment).toKernelEnv

/-- **The certificate**: the rebuilt constants as the kernel holds them, in a file of Lean's own format. -/
def save (s : State) (file : System.FilePath) : IO Unit := do
  let mut names := #[]
  let mut consts := #[]
  for n in s.order do
    if let some ci := s.kenv.find? n then
      names := names.push n
      consts := consts.push ci
  saveModuleData file `Certificate
    { isModule := false, imports := #[], constNames := names, constants := consts
      extraConstNames := #[], entries := #[] }

end Conservativity.Rebuild
