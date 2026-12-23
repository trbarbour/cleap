import Cleap.Meta.Body

/-! **Loading the project's modules in a program** (step I17): the one way in which `lake exe audit` and
`lake exe coverage` get an environment.

The recording extensions are registered by `initialize`, and their entries are needed (`loadExts`). Lean
4.36.0 refuses to load them unless the program has said beforehand that initializers may run; 4.25.0 loaded
without a word, and ran no initializer of a module that isn't compiled into the program. The permission is given
here and nowhere else, so that no program can load and forget it. What then runs are the initializers of
modules of this tree, the same ones that every file runs which imports them. -/

open Lean

namespace Audit

/-- Lean's own `enableInitializersExecution`, which is unsafe since it runs the code of imported modules. -/
private unsafe def allowInitializersImpl : BaseIO Unit := enableInitializersExecution

/-- Allows this process to run the initializers of the modules it loads. -/
@[implemented_by allowInitializersImpl]
private opaque allowInitializers : BaseIO Unit

/-- **An environment of modules, with every extension's entries and every body** (step I15, N5): the walks of
both programs read bodies, and a body that isn't loaded would look like an axiom. `importModules` at its
default level loads every body, as an import by a legacy file does; that it did is checked. -/
def load (mods : Array Name) : IO (Except String Environment) := do
  allowInitializers
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  return Cleap.Meta.requireBodies env |>.map fun _ => env

end Audit
