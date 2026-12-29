import Cleap.Bridge.REP160Exact
import Cleap.Tests.REP72Example

/-!
# Cleap.Tests.REP160Data: signatures for six fields, and what a certificate says about one (step REP160)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP160.md. Six fields, `0` to `5`. A *signature* has a digit for each three
fields in increasing order (`triples`): the field in the middle of the two words with these three fields.

* `arranged`: the words of a signature. The digit 6 stands for the four words of `0, 1, 2` besides `0, 1, 2` and `2, 1, 0`.
* `signed`: whether a list is a signature. `check`: whether a certificate excludes one, for some absent words.
* **`excluded`**: then no table has the words of the signature.
-/

namespace Cleap.Tests.REP160

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Open Reuse
open Absent (Word)
open Cleap.Tests.REP72Example (S₆ good₆)

/-- Three fields in increasing order, in the order of the signatures. -/
def triples : List Word := (List.range 6).flatMap fun a => (List.range 6).flatMap fun b => (List.range 6).flatMap fun c =>
  bif Nat.blt a b && Nat.blt b c then [[a, b, c]] else []

/-- The words of one digit. -/
def around (t : Word) (d : Nat) : List Word :=
  match t with
  | [a, b, c] => bif Nat.beq d 6 then [[a, c, b], [b, a, c], [b, c, a], [c, a, b]]
    else bif Nat.beq d a then [[b, a, c], [c, a, b]]
    else bif Nat.beq d b then [[a, b, c], [c, b, a]]
    else bif Nat.beq d c then [[a, c, b], [b, c, a]] else []
  | _ => []

/-- **The words of a signature.** -/
def arranged (code : List Nat) : List Word := (triples.zip code).flatMap fun x => around x.1 x.2

/-- Whether this is a signature: 20 digits, each a field of its triple. The digit 6 is for `0, 1, 2` only. -/
def signed (code : List Nat) : Bool := Nat.beq code.length 20 &&
  (triples.zip code).all fun x => x.1.any (Nat.beq x.2) || (Nat.beq x.2 6 && Absent.same x.1 [0, 1, 2])

/-- The single letters. -/
def letters : List Word := (List.range 6).map fun x => [x]

/-- **Whether a certificate excludes the signature for the absent words `gs`.** -/
noncomputable def check (gs : List Word) (code steps : List Nat) : Bool :=
  signed code && Exactly.refuted S₆ 11 gs (letters ++ arranged code) steps

/-- **No table has the words of the signature.** -/
theorem excluded {gs : List Word} {code steps : List Nat} (h : check gs code steps = true) {F : Word → Prop}
    (S : Exactly.Counts gs (List.range 6) F) (h₀ : ¬ F []) (hg : Exactly.Apart gs (List.range 6))
    (go : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ List.range 6) : ¬ ∀ w ∈ arranged code, F w := fun hw =>
  Exactly.refuted_sound good₆ S (by decide) hg (Bool.and_eq_true_iff.mp h).2 go fun w h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact S.letter h₀ hx
    · exact hw w h

end Cleap.Tests.REP160
