import Cleap.Bridge.REP38Parity

/-!
# Cleap.Bridge.REP45Mixed: three lengths after the result that may be mixed (step REP45)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, D33, Q22. Step REP38 leaves out every second length after the result
(`parity_iff`), and with four fields left it lets the lengths one and two be mixed (`mixed`). With five fields left the
lengths two and three may be mixed as well.

* **`mixed_two`**: beside the orders with four fields after the result it is enough, for any two fields `a` and `m`, to
  have one of the orders `a`; `a, m`; `m, a`, and for any three fields `a`, `b` and `m` one of the orders `a, b`;
  `a, b, m`; `a, m, b`; `m, a, b`.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- **Two fields after the result, while five or more are left**: they need no test of their own. -/
theorem mixed_two {g : List (Leaf c)} (h₅ : 5 ≤ (rest g).length) (h₀ : SameOn d e e' (order g []))
    (first : ∀ l, l ∉ g → SameOn d e e' (order (g ++ [l]) []))
    (four : ∀ {t : List (Leaf c)}, t.Nodup → (∀ l ∈ t, l ∉ g) → t.length = 4 → SameOn d e e' (order g t))
    (one : ∀ {a m : Leaf c}, a ∉ g → m ∉ g → a ≠ m →
      SameOn d e e' (order g [a]) ∨ SameOn d e e' (order g [a, m]) ∨ SameOn d e e' (order g [m, a]))
    (two : ∀ {a b m : Leaf c}, a ∉ g → b ∉ g → m ∉ g → a ≠ b → a ≠ m → b ≠ m → SameOn d e e' (order g [a, b]) ∨
      SameOn d e e' (order g [a, b, m]) ∨ SameOn d e e' (order g [a, m, b]) ∨ SameOn d e e' (order g [m, a, b]))
    {a b : Leaf c} (ha : a ∉ g) (hb : b ∉ g) (hab : a ≠ b) : SameOn d e e' (order g [a, b]) := by
  refine one_known h₀ first fun {D E m} hm hT ⟨v, hv⟩ ⟨w, hw⟩ aft => ?_
  -- Some order with four fields has `m` in it, so both programs know one value of `m`.
  have more : ∀ (n : Nat) {t : List (Leaf c)}, t.Nodup → (∀ l ∈ t, l ∉ g) → t.length + n ≤ (rest g).length →
      ∃ s, (t ++ s).Nodup ∧ (∀ l ∈ t ++ s, l ∉ g) ∧ s.length = n := by
    intro n
    induction n with
    | zero => exact fun {t} ht hr _ => ⟨[], by rwa [List.append_nil], by rwa [List.append_nil], rfl⟩
    | succ n ih =>
      intro t ht hr hl
      obtain ⟨x, hx, hxt⟩ := another (g := g) (s := t) (by omega)
      obtain ⟨s, h₁, h₂, h₃⟩ := ih (nodup_snoc ht hxt) (fun l hl => by
        rcases List.mem_append.mp hl with hl | hl
        · exact hr l hl
        · cases List.mem_singleton.mp hl; exact hx) (by rw [List.length_append, List.length_singleton]; omega)
      exact ⟨x :: s, by rwa [List.append_assoc] at h₁, by rwa [List.append_assoc] at h₂, congrArg (· + 1) h₃⟩
  obtain ⟨s, h₁, h₂, h₃⟩ := more 3 (t := [m]) (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
    (fun l hl => List.mem_singleton.mp hl ▸ hm) (Nat.le_trans (Nat.le_succ 4) h₅)
  have K : Known d D E m := known_of hT hv hw List.mem_cons_self
    (aft _ (four (t := m :: s) h₁ h₂ (congrArg (· + 1) h₃)))
  have single : ∀ {l : Leaf c}, l ∉ g → l ≠ m → At d (placeOf (pack d e)) (placeOf (pack d e')) D E [l] :=
    fun {l} hl hlm => by
      rcases one hl hm hlm with h | h | h
      · exact aft _ h
      · exact K.take (g := [l]) (t := []) (aft _ h)
      · exact K.take (g := []) (t := [l]) (aft _ h)
  by_cases hma : a = m
  · subst hma
    exact K.put (g := []) (t := [b]) (single hb (Ne.symm hab))
  by_cases hmb : b = m
  · subst hmb
    exact K.put (g := [a]) (t := []) (single ha hab)
  rcases two ha hb hm hab hma hmb with h | h | h | h
  · exact aft _ h
  · exact K.take (g := [a, b]) (t := []) (aft _ h)
  · exact K.take (g := [a]) (t := [b]) (aft _ h)
  · exact K.take (g := []) (t := [a, b]) (aft _ h)

end Cleap.Trace.Obs.FieldsEnv
