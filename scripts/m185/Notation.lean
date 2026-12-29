import Cleap.Bridge.M176Read

/-! Step M185: evidence under notation that a client has given another meaning, on main 792233c3. Lean's term follows it, and the term of that main's `written%` doesn't. It isn't a test in the build, because a later reader may do better. -/

open Cleap.Bridge.M19Cert

section
local macro_rules | `([$x, $y]) => `([$y, $x, 5])
example : (.guards ⟨[⟨.div 2 (.row 1), ([0, 1], 1)⟩], .line 0⟩ : Evidence) = .guards ⟨[⟨.div 2 (.row 1), (1 :: 0 :: 5 :: .nil, 1)⟩], .line 0⟩ := rfl
example : (written% (.guards ⟨[⟨.div 2 (.row 1), ([0, 1], 1)⟩], .line 0⟩)) = .guards ⟨[⟨.div 2 (.row 1), (0 :: 1 :: .nil, 1)⟩], .line 0⟩ := rfl
end
section
local macro_rules | `(($x, $_)) => `(Prod.mk $x 9)
example : (.guards ⟨[⟨.div 2 (.row 1), ([0], 1)⟩], .line 0⟩ : Evidence) = .guards ⟨[⟨.div 2 (.row 1), .mk [0] 9⟩], .line 0⟩ := rfl
example : (written% (.guards ⟨[⟨.div 2 (.row 1), ([0], 1)⟩], .line 0⟩)) = .guards ⟨[⟨.div 2 (.row 1), .mk [0] 1⟩], .line 0⟩ := rfl
end
