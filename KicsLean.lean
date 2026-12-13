/-
Root module of the KicsLean library. Importing it builds every module,
so `lake build` also runs the `#guard` tests in `KicsLean.Tests`.
-/
import KicsLean.Core
import KicsLean.Lifted
import KicsLean.Search
import KicsLean.Proofs
import KicsLean.Tests
