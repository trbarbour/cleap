import Cleap.Bridge.M176Read

/-! Step M185: the file that `editor.py` opens in Lean's server. The same evidence three times, and with a mistake twice. `editor.py` finds the parts by the names and the words, so each has its own line. -/

open Cleap.Bridge.M19Cert

example : Evidence := -- lean
  (.guards ⟨[⟨.div 2000 (.row 1), ([1, -4, 0], 7)⟩], .line 0⟩)
example : Evidence := -- written%
  written% (.guards ⟨[⟨.div 2000 (.row 1), ([1, -4, 0], 7)⟩], .line 0⟩)
example : Evidence := -- written%, the last word computed
  written% (.guards ⟨[⟨.div 2000 (.row 1), ([1, -4, 0], 7)⟩], .line (0 + 0)⟩)
example : Evidence := -- lean, with a mistake
  (.guards ⟨[⟨.dib 2000 (.row 1), ([1, -4, 0], 7)⟩], .line 0⟩)
example : Evidence := -- written%, with a mistake
  written% (.guards ⟨[⟨.dib 2000 (.row 1), ([1, -4, 0], 7)⟩], .line 0⟩)
