import Cleap.Bridge.REP46Cover
import Cleap.Bridge.REP49Uses
import Cleap.Bridge.REP52Decide

/-!
# Cleap.Bridge.REP60Envs: one environment in the place of another (step REP60)

doc/TASK-LEAN-AFTER-754.md; doc/DESIGN.md D24, D33, Q22. A piece in an environment is a client of that environment. So
if no client of the environments alone tells `d` from `d'`, then the piece `e'` may be moved from `d'` to `d`, and only
two pieces in **one** environment are left to compare. Nothing is run for this.

* **`common_shared`, `common_code`**: that step, for `x` and a result of any type and for clients of either kind.
* **`three_tests`**: for one bit beside one bit, `x` alone, `(y, x)` and two runs decide every client, also with two
  different environments. It is `two_tests` of step REP52 after that step.
* **`meets_envs`**: a family of orders that decides in a common environment (steps REP29 to REP46) decides for two
  environments too, together with the tests of `x` alone.
-/

namespace Cleap.Trace.Obs.Uses

open KicsLean
open Reruns (calls two_tests)

section Any

variable {a c : Ty} {d d' : Tm [] c} {e e' : Tm [.shared c] a}

/-- No client that shares it tells the two environments apart. -/
abbrev SameEnv (d d' : Tm [] c) : Prop := ∀ {b : Ty} (u : Tm [.shared c] b), Agree (.letS d u) (.letS d' u)

/-- Finitely many tests decide it (step REP5). -/
theorem sameEnv_iff : SameEnv d d' ↔ ∀ t ∈ tests c, Agree (.letS d t.2) (.letS d' t.2) :=
  ⟨fun h t _ => h t.2, fun h => (tests_iff.mp h).1⟩

/-- **The second piece moves to the first environment**, for a client that shares the result. -/
theorem common_shared (h : SameEnv d d') {b : Ty} (t : Tm [.shared a, .shared c] b) :
    Agree (.letS d (.letS e t)) (.letS d' (.letS e' t)) ↔ Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  ⟨fun g => g.trans (h _).symm, fun g => g.trans (h _)⟩

/-- The same for a client that runs the piece at each use. -/
theorem common_code (h : SameEnv d d') {b : Ty} (t : Tm [.code a, .shared c] b) :
    Agree (.letS d (.letN e t)) (.letS d' (.letN e' t)) ↔ Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) :=
  ⟨fun g => g.trans (h _).symm, fun g => g.trans (h _)⟩

/-- No client of either kind tells the two programs apart. -/
def Same₂ (d d' : Tm [] c) (e e' : Tm [.shared c] a) : Prop :=
  (∀ {b : Ty} (t : Tm [.shared a, .shared c] b), Agree (.letS d (.letS e t)) (.letS d' (.letS e' t))) ∧
  ∀ {b : Ty} (t : Tm [.code a, .shared c] b), Agree (.letS d (.letN e t)) (.letS d' (.letN e' t))

theorem same₂_common (h : SameEnv d d') : Same₂ d d' e e' ↔ Same₂ d d e e' :=
  ⟨fun g => ⟨fun t => (common_shared h t).mp (g.1 t), fun t => (common_code h t).mp (g.2 t)⟩,
    fun g => ⟨fun t => (common_shared h t).mpr (g.1 t), fun t => (common_code h t).mpr (g.2 t)⟩⟩

end Any

/-! ## One bit -/

section Bit

variable {d d' : Tm [] .bit} {e e' : Tm [.shared .bit] .bit}

/-- For a bit one test is enough: the program itself. -/
theorem sameEnv_bit : SameEnv d d' ↔ Agree d d' := by
  have one : tests .bit = [⟨.bit, .var .here⟩] := rfl
  rw [sameEnv_iff, one]
  constructor
  · exact fun h => (agree_shared .hole d d').mp (h _ List.mem_cons_self)
  · intro h t ht
    cases List.mem_singleton.mp ht
    exact (agree_shared .hole d d').mpr h

/-- A client of both kinds of names may ask for `x` alone. -/
theorem same_env_of (h : Same₂ d d' e e') : Agree d d' :=
  (ignored d e).symm.trans ((h.1 (.var (.there .here))).trans (ignored d' e'))

/-- **Three tests decide for two environments**: `x` alone; the result, then `x`; and two runs. -/
theorem three_tests : (Agree d d' ∧ Agree (.letS d (.letS e askYX)) (.letS d' (.letS e' askYX)) ∧
    Agree (calls d e rerun) (calls d' e' rerun)) ↔ Same₂ d d' e e' := by
  constructor
  · rintro ⟨hx, hyx, hyy⟩
    have h : SameEnv d d' := fun u => sameEnv_bit.mpr hx u
    exact (same₂_common h).mpr (two_tests.mp ⟨(common_code h _).mp hyy, (common_shared h _).mp hyx⟩)
  · exact fun h => ⟨same_env_of h, h.1 _, h.2 _⟩

end Bit

/-! ## Orders over several fields -/

section Orders

open FieldsEnv

variable {c : Ty} {d d' : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- The client that asks in this order. -/
def asks : (o : List (Leaf c) × List (Leaf c)) → (b : Ty) × Tm [.shared .bit, .shared c] b
  | ([], t) => ⟨_, client res (t.map field)⟩
  | (l :: g, t) => ⟨_, client (.fst l) (order g t)⟩

theorem asks_iff (o : List (Leaf c) × List (Leaf c)) :
    Agree (.letS d (.letS e (asks o).2)) (.letS d (.letS e' (asks o).2)) ↔ SameOn d e e' (order o.1 o.2) := by
  obtain ⟨g, t⟩ := o
  cases g with
  | nil => exact FieldsEnv.client_iff
  | cons l g => exact FieldsEnv.client_iff

/-- **A family that decides in a common environment decides for two**, with the tests of the environments alone. -/
theorem meets_envs {F : List (List (Leaf c) × List (Leaf c))} (hF : Meets F) :
    ((∀ t ∈ tests c, Agree (.letS d t.2) (.letS d' t.2)) ∧
      ∀ o ∈ F, Agree (.letS d (.letS e (asks o).2)) (.letS d' (.letS e' (asks o).2))) ↔
    SameEnv d d' ∧ Same₂ d d' e e' := by
  rw [← sameEnv_iff]
  refine and_congr_right fun h => ?_
  constructor
  · intro ho
    have all : ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
      fun t => (enough hF).mp (fun o hoF => (asks_iff o).mp ((common_shared h _).mp (ho o hoF))) t
    exact (same₂_common h).mpr ⟨all, uses_iff.mp all⟩
  · exact fun hs o _ => hs.1 _

end Orders

end Cleap.Trace.Obs.Uses
