import Conservativity.Rebuild
import Conservativity.Verify

/-!
# The required controls (doc/TASK-I17B.md, "Required controls")

Each control rebuilds fixtures and judges the result, or damages a good certificate in one way, and says what
must come out: which violation, and about which name. A control that finds nothing wrong fails, and so does
one that finds something else. `controls` exits 1 if any control fails.
-/

open Lean Conservativity

/-- A fixture's name. -/
def fx (s : String) : Name := `Conservativity.Fixtures ++ .mkSimple s

def policy : List Name := [``propext, ``Quot.sound]

def root (s : String) (computation := false) (stock : List Name := []) : Verify.Root :=
  { name := fx s, budget := if computation then [] else policy, computation, stock }

/-- The rebuilt constants of some fixtures. -/
def certify (env : Environment) (names : List String) : IO Rebuild.State := do
  match ← Rebuild.rebuild env (names.toArray.map fx) with
  | .ok s => return s
  | .error e => throw <| .userError e

def constants (s : Rebuild.State) : Array ConstantInfo := s.order.filterMap s.kenv.find?

/-- The verdict in short: kinds of violation, with the names concerned. -/
def short (vs : Array Verify.Violation) : List String :=
  (vs.toList.map fun v => match v with
    | .altered n _ | .foreign n | .twice n | .missing n | .interface n _ | .budget n .. | .computation n .. =>
      s!"{v.kind} {n.replacePrefix `Conservativity.Fixtures .anonymous}"
    | .kernel _ | .toolchain _ => v.kind).mergeSort

/-- Replaces the constant `n`. -/
def edit (cert : Array ConstantInfo) (n : Name) (f : ConstantInfo → Option ConstantInfo) : Array ConstantInfo :=
  cert.filterMap fun ci => if ci.name == n then f ci else some ci

/-- An axiom, in place of a declaration with a body. -/
def axiomFor (name : Name) (levelParams : List Name) (type : Expr) : ConstantInfo :=
  .axiomInfo { name := name, levelParams := levelParams, type := type, isUnsafe := false }

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Conservativity.Fixtures }, { module := `Conservativity.Interface }] {}
    (loadExts := false)
  let failed ← IO.mkRef 0
  let expect (what : String) (found wanted : List String) : IO Unit := do
    if found == wanted then IO.println s!"ok    {what}: {if wanted.isEmpty then "accepted" else ", ".intercalate wanted}"
    else
      failed.modify (· + 1)
      IO.println s!"FAIL  {what}: expected {wanted}, found {found}"
  let judge (cert : Array ConstantInfo) (roots : List Verify.Root) (version := Lean.versionString)
      (tree : Name → Option ConstantInfo := env.find?) := Verify.judge tree cert roots.toArray version
  -- What must pass.
  let goodNames := ["plain", "arithmetic", "halves", "halves_two", "halves_zero"]
  let good := constants (← certify env goodNames)
  let goodRoots := goodNames.map (root ·)
  let r ← judge good goodRoots
  expect "constructive, arithmetic and dependent recursive clients" (short r.violations) []
  expect "axioms of the unaffected proof" ((r.axioms.getD (fx "plain") [`none]).map toString) []
  let stock : Array ConstantInfo := good.filterMap fun ci => env.find? ci.name
  expect "the only statements read over the reference"
    (goodNames.filter fun n => r.interpreted.contains (fx n)) ["halves_two", "halves_zero"]
  -- The same roots without the substitution: the stock path is visible.
  let s ← certifyStock env stock goodRoots
  expect "the stock declarations of the same clients" s
    ["budget arithmetic", "budget halves", "budget halves_two", "budget halves_zero",
     "interface WellFounded.fixF", "interface WellFounded.fixF_eq", "interface WellFounded.fixGraph_fixF"]
  -- Another way to choice.
  for n in ["beside", "inStep", "inInstance", "inType"] do
    let c := constants (← certify env [n])
    expect s!"another way to choice, {n}" (short (← judge c [root n]).violations) [s!"budget {n}"]
  -- More than the interface.
  let s ← certify env ["exposes", "exposesToo", "unmodelled"]
  expect "a client that unfolds the stock body: refused by the kernel"
    (s.refused.toList.map fun (n, _) => toString (n.replacePrefix `Conservativity.Fixtures .anonymous)).mergeSort
    ["exposes", "unmodelled"]
  expect "what rests on it: not tried"
    (s.blocked.toList.map fun (n, _) => toString (n.replacePrefix `Conservativity.Fixtures .anonymous)) ["exposesToo"]
  expect "and no certificate for either"
    (short (← judge (constants s) [root "exposes", root "exposesToo", root "unmodelled"]).violations)
    ["missing exposes", "missing exposesToo", "missing unmodelled"]
  -- A computation.
  let c := constants (← certify env ["computes"])
  expect "a computation, judged as a proof would be" (short (← judge c [root "computes"]).violations) []
  expect "a generated computation that reaches the recursion"
    (short (← judge c [root "computes" (computation := true) (stock := [``Classical.choice])]).violations)
    ["budget computes", "computation computes"]
  -- Damaged certificates.
  let a := fx "arithmetic"
  let trueInstead := edit good a fun
    | .thmInfo t => some (.thmInfo { t with type := .const ``True [], value := .const ``True.intro [] })
    | ci => some ci
  expect "an altered conclusion, with a proof that checks" (short (← judge trueInstead goodRoots).violations)
    ["altered arithmetic"]
  let otherProof := edit good a fun
    | .thmInfo t => some (.thmInfo { t with value := .const ``True.intro [] })
    | ci => some ci
  expect "an altered proof" (short (← judge otherProof goodRoots).violations) ["altered arithmetic", "kernel"]
  expect "a missing root" (short (← judge (edit good (fx "plain") fun _ => none) goodRoots).violations)
    ["missing plain"]
  let noBody := edit good (fx "plain") fun
    | .thmInfo t => some (axiomFor t.name t.levelParams t.type)
    | ci => some ci
  expect "a missing body" (short (← judge noBody goodRoots).violations) ["altered plain", "budget plain"]
  expect "a constant given twice" (short (← judge (good ++ good.filter (·.name == fx "plain")) goodRoots).violations)
    ["twice plain"]
  expect "a constant from elsewhere"
    (short (← judge (good.push (axiomFor `smuggled [] (.const ``False []))) goodRoots).violations) ["foreign smuggled"]
  expect "another toolchain" (short (← judge good goodRoots (version := "4.38.0")).violations) ["toolchain"]
  -- A changed interface: core's type, and the reviewed body.
  let otherType (n : Name) : Option ConstantInfo := match n, env.find? n with
    | `WellFounded.fixF, some (.defnInfo d) => some (.defnInfo { d with type := .const ``Nat [] })
    | _, ci => ci
  expect "core declares another type for the operator"
    (short (← judge good goodRoots (tree := otherType)).violations) ["interface WellFounded.fixF"]
  let otherReview (n : Name) : Option ConstantInfo := match n, env.find? n with
    | ``Conservativity.fixF, some (.defnInfo d) => some (.defnInfo { d with value := .const ``Nat [] })
    | _, ci => ci
  expect "the body isn't the reviewed one"
    (short (← judge good goodRoots (tree := otherReview)).violations) ["interface WellFounded.fixF"]
  -- And `rebuild` refuses a realisation that doesn't fit.
  let fit := match env.find? `WellFounded.fixF, env.find? ``Conservativity.fixF_eq with
    | some s, some r => (match Rebuild.withBody s r with | .ok _ => "accepted" | .error _ => "refused")
    | _, _ => "not declared"
  expect "a realisation of another type, in rebuild" [fit] ["refused"]
  let n ← failed.get
  IO.println (if n == 0 then "controls: all as expected" else s!"controls: {n} failed")
  return if n == 0 then 0 else 1
where
  /-- The verdict on the stock declarations themselves, given as a certificate. -/
  certifyStock (env : Environment) (stock : Array ConstantInfo) (roots : List Verify.Root) : IO (List String) := do
    -- The stock bodies need constants that the rebuilt ones don't: close over them.
    let mut todo := stock.map (·.name)
    let mut seen : NameSet := {}
    let mut out := #[]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        out := out.push ci
        todo := todo ++ Verify.mentions ci
        if let .inductInfo i := ci then
          todo := todo ++ (i.all.map mkRecName).toArray
    return short (← Verify.judge env.find? out roots.toArray).violations
