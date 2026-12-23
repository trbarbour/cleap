module

meta import KicsLean.ExtremalCloser

/-!
# Cleap.Tests.I18Run: a client that runs the closers without seeing them (step I18, N4)

`meta import` gives the compiled code. So this file runs what is hidden from it, and it is built again when that code
changes, although no body is exposed: to run is a dependence of its own (`scripts/module_chain.py`).
-/

namespace Cleap.Tests.I18Run

open KicsLean.Linear

/-- `x ≤ 0` and `1 ≤ x`. -/
meta def store : List Atom := [.le ⟨[1], 0⟩, .le ⟨[-1], 1⟩]

#guard intervalCloser store == some [(0, 1), (1, 1)]
#guard extremalCloser store == some [(0, 1), (1, 1)]
#guard checkClose store [(0, 1), (1, 1)]
#guard intervalCloser [.le ⟨[1], 0⟩] == none

end Cleap.Tests.I18Run
