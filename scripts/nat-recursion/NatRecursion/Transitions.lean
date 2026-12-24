import NatRecursion.Moved
import NatRecursion.Replay

/-!
# What a changed definition does to the statements about it

A definition whose text differs between two versions may still be the same function. Where it is, the kernel can say
so: the baseline's definition is declared beside the candidate's, under a name of its own, and the two are compared
by conversion, in the candidate's kernel (doc/TASK-I17E.md J5). Then every statement about the one is a statement
about the other, and nothing has to be argued.

Where it isn't by conversion, a theorem may say so (`Laws.lean`), of the baseline's own text. The library has few such
definitions, and an equality of constants can be used in every statement.

A baseline definition is made of the baseline's own parts. A part stands for itself if it has the same text and so do,
in turn, all the parts that it is made of, or if it was found convertible. The same text alone isn't enough: it may name
something that has changed. Another definition is declared in the same way first. A theorem that is gone is
declared as an axiom: only its type matters to conversion, and nothing here is a proof of a claim.

Types have no copy, since a copy would be another type. The types defined together, with their constructors and
recursors, stand for themselves if for each of them all that isn't a term is the same and the terms convert, and
otherwise what mentions one of them isn't comparable. A recursor into
propositions alone is a proof, so its rules say nothing that a statement could depend on.
-/

open Lean

namespace NatRecursion

inductive Verdict where
  /-- The kernel converts the one to the other. -/
  | convertible
  /-- A theorem says that they are equal. -/
  | equal (law : Name)
  /-- A type that is in another universe, and the same otherwise. Whether that matters depends on the use (`Moved.lean`). -/
  | moved
  /-- It doesn't. -/
  | different
  /-- The comparison couldn't be made, and why. -/
  | incomparable (why : String)
  deriving BEq, Inhabited

def Verdict.text : Verdict → String
  | .convertible => "convertible" | .equal l => s!"equal by {l}" | .moved => "in another universe" | .different => "different" | .incomparable w => s!"incomparable: {w}"

/-- Whether a statement about the one is a statement about the other. -/
def Verdict.keeps : Verdict → Bool | .convertible | .equal _ => true | _ => false

def oldName (n : Name) : Name := `Baseline ++ n

/-- How much the kernel may allocate for one comparison. -/
def limit : USize := 20000000

/-- Why a baseline constant has no counterpart here, and at which constant that begins. -/
structure Blame where
  root : Name
  why : String

structure Compared where
  kenv : Kernel.Environment
  /-- For a definition, the theorem that it is equal to the baseline's. It is in `kenv`. -/
  laws : NameMap Name := {}
  verdicts : Std.HashMap Name Verdict := {}
  /-- What the baseline's name is called here, or why it can't be. -/
  standsFor : Std.HashMap Name (Except Blame Name) := {}

abbrev CompareM := StateT Compared IO

/-- The text of an exception of the kernel, on one line. -/
def said (e : Kernel.Exception) : IO String := return (← (e.toMessageData {}).toString).replace "\n" " "

/-- The level of the sort that a closed type is in. -/
def sortOf (kenv : Kernel.Environment) (type : Expr) : IO (Option Level) := do
  match Kernel.whnf (.ofKernelEnv kenv) {} (← match Kernel.check (.ofKernelEnv kenv) {} type with
    | .ok s => pure s | .error _ => pure (.bvar 0)) with
  | .ok (.sort l) => return some l
  | _ => return none

/-- Whether the kernel converts `a` to `b`, both of the type `type`. It is asked as `∀ P : type → Prop, P a → P b`, by the
identity: the kernel accepts that if and only if it converts the two, and unlike a bare comparison it takes a limit. -/
def converts (kenv : Kernel.Environment) (ps : List Name) (type a b : Expr) : IO Verdict := do
  let claim := Expr.forallE `P (.forallE `x type (.sort .zero) .default)
    (.forallE `h (.app (.bvar 0) a) (.app (.bvar 1) b) .default) .default
  let proof := Expr.lam `P (.forallE `x type (.sort .zero) .default)
    (.lam `h (.app (.bvar 0) a) (.bvar 0) .default) .default
  let decl : Declaration := .thmDecl { name := `Baseline.same, levelParams := ps, value := proof, type := claim }
  -- In a thread of its own, since the kernel counts from the thread's start.
  let task ← IO.asTask (prio := .dedicated) (IO.lazyPure fun _ => kenv.addDeclCore limit 0 decl none)
  match ← IO.ofExcept task.get with
  | .ok _ => return .convertible
  | .error .deterministicTimeout => return .incomparable "the limit is reached"
  | .error .deepRecursion => return .incomparable "too deep"
  | .error _ => return .different

mutual

/-- The name for the baseline's constant `n`. `records` are the baseline's. -/
partial def standIn (records : Std.HashMap Name Record) (n : Name) : CompareM (Except Blame Name) := do
  if let some r := (← get).standsFor[n]? then return r
  -- against a loop, which a well-founded set of declarations doesn't have
  modify fun s => { s with standsFor := s.standsFor.insert n (.error ⟨n, "defined by way of itself"⟩) }
  let r ← find
  modify fun s => { s with standsFor := s.standsFor.insert n r }
  return r
where
  /-- A reason to be found in `n` itself. -/
  fail {α : Type} (why : String) : Except Blame α := .error ⟨n, why⟩
  find : CompareM (Except Blame Name) := do
    let here := (← get).kenv.find? n
    let some old := records[n]? | return fail "it has no record"
    if ["type", "constructor", "recursor"].contains old.kind then return ← group
    if here.any (fun c => old.same (recordOf c)) && (← kept old []).isNone then return .ok n
    match old.kind, old.terms with
    | "definition", [type, value] =>
      let type ← match ← translate records type with | .ok e => pure e | .error b => return .error b
      let value ← match ← translate records value with | .ok e => pure e | .error b => return .error b
      let ps := (List.range old.levels).map (.num `u ·)
      let decl : Declaration := .defnDecl { name := oldName n, levelParams := ps, type, value, hints := .abbrev, safety := .safe }
      match (← get).kenv.addDeclCore 0 0 decl none with
      | .error e => return fail s!"the baseline's isn't accepted here: {← said e}"
      | .ok kenv =>
        modify fun s => { s with kenv }
        let some c := here | return .ok (oldName n)
        let us := ps.map Level.param
        let new (e : Expr) := e.instantiateLevelParams c.levelParams us
        let verdict : Verdict ← if c.levelParams.length != old.levels then pure .different else
          match ← converts kenv ps type (.const (oldName n) us) (new (.const n us)) with
          | .different => match (← get).laws.find? n with
            | none => pure .different
            | some law =>
              let some sort ← sortOf kenv type | pure (.incomparable "its type has no sort")
              let equation := mkApp3 (.const ``Eq [sort]) type (.const (oldName n) us) (new (.const n us))
              let decl : Declaration := .thmDecl
                { name := oldName n ++ `equal, levelParams := ps, type := equation, value := .const law us }
              match kenv.addDeclCore 0 0 decl none with
              | .ok _ => pure (.equal law)
              | .error _ => pure .different
          | v => pure v
        modify fun s => { s with verdicts := s.verdicts.insert n verdict }
        return .ok (if verdict.keeps then n else oldName n)
    | "theorem", [type] =>
      let type ← match ← translate records type with | .ok e => pure e | .error b => return .error b
      let ps := (List.range old.levels).map (.num `u ·)
      match (← get).kenv.addDeclCore 0 0 (.axiomDecl { name := oldName n, levelParams := ps, type, isUnsafe := false }) none with
      | .error e => return fail s!"the baseline's isn't accepted here: {← said e}"
      | .ok kenv => modify fun s => { s with kenv }; return .ok (oldName n)
    | kind, _ =>
      let some c := here | return fail s!"the {kind} is gone"
      if (movedSorts old (recordOf c)).isSome then
        modify fun s => { s with verdicts := s.verdicts.insert n .moved }
        return .ok n
      if let some b ← kept old [] then return .error b
      return fail s!"the {kind} is changed"
  /-- The first part of a declaration that doesn't stand for itself, if there is one. -/
  kept (old : Record) (but : List Name) : CompareM (Option Blame) := do
    for e in old.terms do
      for m in e.getUsedConstants do
        if but.contains m then continue
        match ← standIn records m with
        | .error b => return some b
        | .ok m' => if m' != m then return some ⟨m, "it is made of something that is changed"⟩
    return none
  /-- All that is defined together with `n`. -/
  group : CompareM (Except Blame Name) := do
    let some first := (groupOf (records[·]?) n).head? | return fail "its type has no record"
    let types := groupOf (records[·]?) first
    let recursors := types.flatMap fun t =>
      mkRecName t :: (List.range 32).map fun i => .str t s!"rec_{i + 1}"
    let members := types ++ recursors.filter records.contains
    -- They mention one another, so all stand for themselves until one is found that doesn't.
    modify fun s => { s with standsFor := members.foldl (fun m k => m.insert k (.ok k)) s.standsFor }
    let kenv := (← get).kenv
    let mut blame : Option Blame := none
    for m in members do
      let some old := records[m]? | blame := some ⟨first, s!"{m} has no record"⟩; break
      let some c := kenv.find? m | blame := some ⟨first, s!"{m} is gone"⟩; break
      let new := recordOf c
      if old.same new && (← kept old members).isNone then continue
      if (movedSorts old new).isSome then
        modify fun s => { s with verdicts := s.verdicts.insert m .moved }
      else if ← unit old new then
        modify fun s => { s with verdicts := s.verdicts.insert m .convertible }
      else
        blame := some <| ← match old.same new, ← kept old members with
          | true, some b => pure b
          | _, _ => pure ⟨first, s!"the {old.kind} {m} is changed"⟩
        break
    let some b := blame | return .ok n
    modify fun s => { s with
      standsFor := members.foldl (fun m k => m.insert k (.error b)) s.standsFor
      verdicts := members.foldl (fun m k => m.erase k) s.verdicts }
    return .error b
  /-- A type, a constructor or a recursor, compared part by part. -/
  unit (old new : Record) : CompareM Bool := do
    unless old.kind == new.kind && old.levels == new.levels do return false
    let ps := (List.range old.levels).map (.num `u ·)
    let agree (a b : Expr) : CompareM Bool := do
      if a == b then return true
      let .ok a ← translate records a | return false
      let kenv := (← get).kenv
      let .ok type := Kernel.check (.ofKernelEnv kenv) {} b | return false
      return (← converts kenv ps type a b) == .convertible
    let (a :: as, b :: bs) := (old.terms, new.terms) | return false
    unless ← agree a b do return false
    if old.kind == "recursor" && (← sortOf (← get).kenv b).any (·.normalize == .zero) then
      -- The numbers of parameters, indices, motives and minor premises; then the types, and constructors if any.
      return old.numbers.take 4 == new.numbers.take 4 &&
        (old.names.isPrefixOf new.names || new.names.isPrefixOf old.names)
    unless old.numbers == new.numbers && old.names == new.names && as.length == bs.length do return false
    (as.zip bs).allM fun (a, b) => agree a b

/-- The baseline's term, about the stand-ins. -/
partial def translate (records : Std.HashMap Name Record) (e : Expr) : CompareM (Except Blame Expr) := do
  let mut names : NameMap Name := {}
  for n in e.getUsedConstants do
    match ← standIn records n with
    | .ok m => names := names.insert n m
    | .error b => return .error b
  return .ok <| e.replace fun
    | .const n us => (names.find? n).map (.const · us)
    | _ => none

end

/-- A verdict for each of `changed`, which are declared here and have another record in the baseline, with the constant
that it is laid to where that is another one. -/
def compare (kenv : Kernel.Environment) (records : Std.HashMap Name Record) (laws : NameMap Name)
    (changed : Array Name) : IO (Std.HashMap Name (Verdict × Name)) := do
  let go : CompareM (Std.HashMap Name (Verdict × Name)) := do
    let mut out := {}
    for n in changed do
      let r ← standIn records n
      out := out.insert n <| match (← get).verdicts[n]?, r with
        | some v, _ => (v, n)
        | none, .error b => (.incomparable b.why, b.root)
        | none, .ok _ => (.incomparable "not looked at", n)
    return out
  return (← go.run { kenv, laws }).1

end NatRecursion
