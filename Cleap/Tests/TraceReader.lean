import Cleap.Bridge.TraceReader
import Cleap.Tests.TraceCount

/-!
# Cleap.Tests.TraceReader: one section, or two (step REP1.1, test T1)

doc/TASK-REP1.md T1; `Cleap/Bridge/TraceReader.lean`. The lemma on the reader of step C6, and what goes
wrong when the reader sees less: two occurrences of one value are two ways to build it, and exchanging
them keeps their number.
-/

namespace Cleap.Tests.TraceReader

open Cleap.Trace Cleap.Tests.TraceCount
open KicsLean (Answer DerivationOf)

/-! ## The reader of step C6 -/

section Client

variable {a : Ty} (e : Tm [] a) (v : Val a)

/-- Any map into the derivations, from any type, is given by its traces. -/
example {X : Type} (n : Nat) (u : X → { ks // Valid e v ks })
    (f : X → { t : Answer (L a) // DerivationOf (target e n) v t })
    (h : ∀ x, toTrace e n v (f x) = u x) (x : X) : f x = toDerivation e n v (u x) :=
  (traceReading e n v).unique h x

/-- Three levels, so three readers: from the first to the third directly, or by the second. -/
example (n m k : Nat) (t : { t : Answer (L a) // DerivationOf (target e n) v t }) :
    (traceReading e m v).compare (traceReading e k v) ((traceReading e n v).compare (traceReading e m v) t) =
      (traceReading e n v).compare (traceReading e k v) t :=
  (traceReading e n v).compare_trans _ _ t

/-- There and back. -/
example (n m : Nat) (t : { t : Answer (L a) // DerivationOf (target e n) v t }) :
    (traceReading e m v).compare (traceReading e n v) ((traceReading e n v).compare (traceReading e m v) t) =
      t :=
  (traceReading e n v).compare_back _ t

end Client

/-! ## A reader with two sections -/

/-- Two occurrences of one value, with their labels. -/
inductive Occ : Type where
  | left
  | right
  deriving DecidableEq

/-- All that is read of an occurrence is that there is one. -/
def seen : Occ → Unit := fun _ => ()

def takeLeft : Unit → Occ := fun _ => .left
def takeRight : Unit → Occ := fun _ => .right

/-- **Both are sections, and they differ at the one input.** A right inverse alone gives no uniqueness. -/
theorem two_sections : (∀ u, seen (takeLeft u) = u) ∧ (∀ u, seen (takeRight u) = u) ∧
    takeLeft () ≠ takeRight () := ⟨fun _ => rfl, fun _ => rfl, by decide⟩

/-- So `seen` has no inverse on both sides. -/
theorem seen_no_reading : ¬ ∃ r : Reading Occ Unit, r.read = seen := fun ⟨r, _⟩ =>
  two_sections.2.2 (r.agree (f := takeLeft) (g := takeRight) (fun _ => rfl) ())

/-- The exchange of the two. -/
def swap : Occ → Occ
  | .left => .right
  | .right => .left

/-- **It keeps the number**: it is its own inverse. -/
theorem swap_swap : ∀ o, swap (swap o) = o
  | .left => rfl
  | .right => rfl

/-- It keeps what `seen` reads. -/
theorem seen_swap (o : Occ) : seen (swap o) = seen o := rfl

/-- **It moves every label.** -/
theorem swap_label : ∀ o, swap o ≠ o := by intro o; cases o <;> decide

/-! ## The same with the two ways of `false <|> false` -/

/-- The traces of `false`, all of them. -/
theorem zz_valid (ks : List Bool) : Valid p2 false ks ↔ ks = [false] ∨ ks = [true] := by
  have ht : traces p2 1 = some [([false], false), ([true], false)] := rfl
  refine (tracesOf_mem ht false ks).symm.trans ?_
  show ks ∈ [[false], [true]] ↔ _
  rw [List.mem_cons, List.mem_singleton]

/-- The answers of `false`. -/
abbrev Zz : Type := { t : Answer (L .bit) // DerivationOf (target p2 0) false t }

def zzLeft : Zz := toDerivation p2 0 false ⟨[false], (zz_valid _).mpr (.inl rfl)⟩
def zzRight : Zz := toDerivation p2 0 false ⟨[true], (zz_valid _).mpr (.inr rfl)⟩

/-- The two valid alternatives differ, so the two answers do, although their values are the same. -/
theorem zz_differ : zzLeft.1.value = zzRight.1.value ∧ zzLeft ≠ zzRight := ⟨rfl, fun h =>
  absurd (congrArg (fun t => (toTrace p2 0 false t).1) h)
    (show ([false] : List Bool) ≠ [true] by decide)⟩

/-- **So a reader that sees only that there is an answer has two sections here**, and no inverse on both
sides. -/
theorem zz_no_reading : ¬ ∃ r : Reading Zz Unit, r.read = fun _ => () := fun ⟨r, _⟩ =>
  zz_differ.2 (r.agree (f := fun _ => zzLeft) (g := fun _ => zzRight) (fun _ => rfl) ())

/-- Each alternative exchanged for the other. -/
def flip (ks : { ks // Valid p2 false ks }) : { ks // Valid p2 false ks } :=
  ⟨ks.1.map not, (zz_valid _).mpr (((zz_valid _).mp ks.2).elim (fun h => .inr (by rw [h]; rfl))
    fun h => .inl (by rw [h]; rfl))⟩

theorem flip_flip (ks : { ks // Valid p2 false ks }) : flip (flip ks) = ks := Subtype.ext <| by
  rcases (zz_valid _).mp ks.2 with h | h <;> (show (ks.1.map not).map not = ks.1; rw [h]; rfl)

/-- The exchange on the answers. -/
def swapZz (t : Zz) : Zz := toDerivation p2 0 false (flip (toTrace p2 0 false t))

/-- **It keeps the number and the value.** -/
theorem swapZz_swapZz (t : Zz) : swapZz (swapZz t) = t := by
  have h : toTrace p2 0 false (swapZz t) = flip (toTrace p2 0 false t) := toTrace_toDerivation p2 0 false _
  exact (congrArg (fun ks => toDerivation p2 0 false (flip ks)) h).trans
    ((congrArg (toDerivation p2 0 false) (flip_flip _)).trans (toDerivation_toTrace p2 0 false t))

/-- **The reader of step C6 sees it at every answer**: the trace isn't kept, so this isn't a comparison
in the sense of `Reading.compare_unique`. -/
theorem swapZz_trace (t : Zz) : toTrace p2 0 false (swapZz t) ≠ toTrace p2 0 false t := by
  intro h
  have h : (toTrace p2 0 false t).1.map not = (toTrace p2 0 false t).1 :=
    congrArg Subtype.val ((toTrace_toDerivation p2 0 false _).symm.trans h)
  rcases (zz_valid _).mp (toTrace p2 0 false t).2 with h' | h' <;> (rw [h'] at h; exact absurd h (by decide))

/-- info: 'Cleap.Tests.TraceReader.two_sections' does not depend on any axioms -/
#guard_msgs in #print axioms two_sections
/-- info: 'Cleap.Tests.TraceReader.swapZz_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swapZz_trace

end Cleap.Tests.TraceReader
