import Lean.Elab.Command

/-!
# Cleap.Category: library membership as a fact a module states about itself (step I9, L1)

doc/TASK-I9.md L1–L5. Every library module of the inventory states its category in one line after
its imports:

```
  library_module runtime
```

The command records the pair (this module, its category) in a persistent environment extension, so
whether a constant's module is a library module is read from the environment: the module of any
constant present is imported, so its fact is present.

**Two forms, one reader** (Fable's ruling on I9). The runtime and the source semantics import nothing
of Lean (CS1 for the source; the runtime links into `bench`), and importing this module would put Lean
in their closure: measured on 21 December, `bench` grew from 12 MB to 188 MB and its start from 0.28 s
to 0.34 s. So a runtime or source module states its fact by a **marker**, a theorem named after the
module and its category, which needs no import:

```
  theorem CleapLibraryModule.KicsLean.Core.runtime : True := trivial
```

and a generator or bridge module uses the command. `categoryOf?` reads both; a marker counts only in
the module it names (its home module is checked). Before step I9 the answer came from the list
`Cleap.Meta.Inventory.librarySet`, which the audit and the generators imported, so adding a library
module rebuilt two thirds of the tree. The list now lives in `Audit/Library.lean`, a leaf, as the
check that every fact matches it (L3); nothing in the library imports it.

A module with no fact (an example, a fixture, or a client's own module) is treated as every
non-library module was before, so no import can change a verdict (V2 of step E4).

**Kept minimal, near the root.** Every library module imports this one, so an edit here rebuilds the
tree. It holds the categories, the extension, the command and the two readers; the import rule and the
lists are at the leaf (Fable's ruling on I9). It imports only `Lean.Elab.Command`. It states its own
fact by a marker (category generator: its command is the generator's), and the leaf lists it apart
(`foundationModules`), so the import rule H3 treats an edge into it as one into Lean's toolchain.

**Residual (recorded in the report).** Membership is self-asserted at elaboration: a client could
write `library_module bridge` and count as library while it is elaborated. The audit's leaf check
refuses a fact in a module the list doesn't call library, so such a module fails CI, but its own
elaboration has already run under the claim.

The namespace stays `Cleap.Meta.Inventory`, where `Category` was declared before, so no consumer
renames an identifier (renaming namespaces to match modules is out of the brief's scope).
-/

namespace Cleap.Meta.Inventory

open Lean Elab Command

/-- The categories of H1. -/
inductive Category where
  /-- The verified runtime: `KicsLean` without its tests, `Cleap.Prelude*`, and runtime helpers. -/
  | runtime
  /-- The source semantics (L15, D34): judges the implementation, so it imports none of it. -/
  | source
  /-- The generator's metaprograms, and the owned lifts shipped with it (`Cleap.Std`'s lifts). -/
  | generator
  /-- The reusable bridge between the source semantics and the generated code. -/
  | bridge
  /-- Tests, examples, clients, tools: everything a library module must not import. -/
  | «example»
  /-- Negative fixtures, which the checks expect to fail (H7). -/
  | fixture
  deriving DecidableEq, Repr, Inhabited

/-- The four library categories. -/
def Category.isLibrary : Category → Bool
  | .runtime | .source | .generator | .bridge => true
  | .«example» | .fixture => false

/-- How a category is written in messages. -/
def Category.describe : Category → String
  | .runtime => "runtime"
  | .source => "source"
  | .generator => "generator"
  | .bridge => "reusable bridge"
  | .«example» => "example"
  | .fixture => "fixture"

/-- How a category is written in a fact (the command's argument, a marker's last component). -/
def Category.keyword : Category → String
  | .runtime => "runtime"
  | .source => "source"
  | .generator => "generator"
  | .bridge => "bridge"
  | .«example» => "example"
  | .fixture => "fixture"

/-- The library categories, in the order a marker is looked for. -/
def libraryCategories : List Category := [.runtime, .source, .generator, .bridge]

/-- Lean's toolchain: library for both policies of E4.4, by prefix (the only prefix rule). -/
def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

-- No injectivity or `sizeOf` lemmas: the `NameMap` and `NameSet` fields make them need
-- `Classical.choice` (rule R9), and nothing proves facts about this structure.
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The facts of the imported modules and of the module being elaborated: each module's stated
category, and the library modules among them as a set, built once at import (L4). -/
structure Facts where
  /-- Module ↦ the category it states. -/
  categories : NameMap Category := {}
  /-- The modules whose stated category is a library one. -/
  library : NameSet := {}
  /-- The facts the module being elaborated stated by the command (exported with it). -/
  own : Array (Name × Category) := #[]
  deriving Inhabited

/-- Adds one fact. -/
def Facts.add (s : Facts) (m : Name) (c : Category) : Facts :=
  { s with
    categories := s.categories.insert m c
    library := if c.isLibrary then s.library.insert m else s.library }

/-- The root of the markers' names. -/
def markerRoot : Name := `CleapLibraryModule

/-- The marker by which module `m` states category `c`: `CleapLibraryModule.<m>.<c>`. -/
def markerName (m : Name) (c : Category) : Name :=
  (markerRoot ++ m).str c.keyword

/-- The category whose marker module `m` declares, read from the constants of `env`: the marker
must be declared in `m` itself. -/
def markerCategory? (env : Environment) (m : Name) : Option Category :=
  libraryCategories.find? fun c =>
    let n := markerName m c
    env.contains n && (match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]? == some m
      | none => env.mainModule == m)

/-- **The facts stated by the command** (L1): one entry per module, exported by that module. At
import the markers of every imported module are read too, so the set is built once (L4). -/
initialize factsExt : PersistentEnvExtension (Name × Category) (Name × Category) Facts ←
  registerPersistentEnvExtension {
    name := `Cleap.Meta.Inventory.factsExt
    mkInitial := pure {}
    addEntryFn := fun s (m, c) => { s.add m c with own := s.own.push (m, c) }
    exportEntriesFn := (·.own)
    addImportedFn := fun arrs => do
      let env := (← read).env
      let s := arrs.foldl (fun s a => a.foldl (fun s (m, c) => s.add m c) s) {}
      return env.header.moduleNames.foldl (init := s) fun s m =>
        match markerCategory? env m with
        | some c => if s.categories.contains m then s else s.add m c
        | none => s }

/-- The category module `m` states, if it is the module being elaborated or an imported one: by
the command or by a marker. -/
def categoryOf? (env : Environment) (m : Name) : Option Category :=
  match (factsExt.getState env).categories.find? m with
  | some c => some c
  | none => if m == env.mainModule then markerCategory? env m else none

/-- The library modules of the environment (L4): every imported module, and the module being
elaborated, that states a library category. -/
def librarySetOf (env : Environment) : NameSet :=
  let s := (factsExt.getState env).library
  match markerCategory? env env.mainModule with
  | some _ => s.insert env.mainModule
  | none => s

/-- Whether a module is library for the two policies of E4.4: it states a library category, or it
is Lean's toolchain's. A module with no fact (example, fixture, or a client's own) is not. -/
def isLibraryModule (lib : NameSet) (m : Name) : Bool :=
  lib.contains m || toolchainRoots.any (·.isPrefixOf m)

/-- The library category a fact names: an example or a fixture states nothing. -/
def libraryCategory? (n : Name) : Option Category :=
  libraryCategories.find? (Name.mkSimple ·.keyword == n)

/-- `library_module c`: this module is a library module of category `c` (`runtime`, `source`,
`generator` or `bridge`). At most once per module; `Audit/Library.lean` checks it against the list. -/
syntax (name := libraryModuleCmd) "library_module " ident : command

@[command_elab libraryModuleCmd] def elabLibraryModule : CommandElab := fun stx => do
  let id := stx[1]
  let some c := libraryCategory? id.getId.eraseMacroScopes
    | throwErrorAt id "library_module: `{id.getId}` is not a library category (runtime, source, generator or bridge); an example or a fixture states no category"
  let env ← getEnv
  let m ← getMainModule
  if let some c' := categoryOf? env m then
    throwError "library_module: module `{m}` already states category {c'.describe}"
  modifyEnv (factsExt.addEntry · (m, c))

-- The fact of this module itself, by a marker: its own command can't run here, since the
-- extension is registered only when the module is imported.
end Cleap.Meta.Inventory

theorem CleapLibraryModule.Cleap.Category.generator : True := trivial
