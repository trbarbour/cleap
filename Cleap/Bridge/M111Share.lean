/-!
# Cleap.Bridge.M111Share: one search and its two answers, written in fourteen ways (step M111, a study)

doc/TASK-LEAN-AFTER-928.md, M111; doc/reports/REPORT-M111.md. A pure search returns a record with two fields, and a consumer reads both. Is the search run once or twice? The kernel, `Meta`
and compiled code answer differently, and `scripts/m111` counts it. Here are the ways to write it, and the proofs that all of them give the same number (`way_eq`), so that only the cost differs.

Nothing here depends on the rest of the library, and **no table and no command reads this module.**
-/

namespace Cleap.Bridge.M111Share

/-- What the search returns: the greatest number that satisfies the test (0 if there is none), and how many were looked at. -/
structure Found where
  best : Nat
  looked : Nat
  deriving DecidableEq, Repr

/-- One step: this number is looked at, after all smaller ones. If it passes, it takes their place. -/
@[noinline] def step (p : Nat → Bool) (n : Nat) (r : Found) : Found :=
  bif p n then ⟨n, r.looked + 1⟩ else ⟨r.best, r.looked + 1⟩

/-- **The search**, over the numbers from `m` on, `n` of them. -/
@[noinline] def search (p : Nat → Bool) (m : Nat) : Nat → Found
  | 0 => ⟨0, 0⟩
  | n + 1 => step p (m + n) (search p m n)

/-- The same with an explicit continuation, which gets the two fields. -/
@[noinline] def searchK {α : Type} (p : Nat → Bool) (m : Nat) : Nat → (Nat → Nat → α) → α
  | 0, k => k 0 0
  | n + 1, k => searchK p m n fun best looked => bif p (m + n) then k (m + n) (looked + 1) else k best (looked + 1)

/-- The test. No number passes, so each search looks at all. -/
@[noinline] def none7 (n : Nat) : Bool := Nat.beq (n % 7) 9
/-- **Equal by definition**: another name for the same test. -/
@[noinline] def alias7 (n : Nat) : Bool := none7 n
/-- **Equal by a proof only**: for an unknown number the two sides don't reduce to one another. -/
@[noinline] def proved7 (n : Nat) : Bool := bif none7 n then true else false

theorem alias_eq : alias7 = none7 := rfl
theorem proved_eq : proved7 = none7 := funext fun n => by unfold proved7; cases none7 n <;> rfl

theorem searchK_eq {α : Type} (p : Nat → Bool) (m : Nat) : (n : Nat) → (k : Nat → Nat → α) → searchK p m n k = k (search p m n).best (search p m n).looked
  | 0, _ => rfl
  | n + 1, k => by
    rw [searchK, searchK_eq p m n, search, step]
    cases p (m + n) <;> rfl

/-! ## The ways -/

/-- One field only. -/
def oneField (n : Nat) : Nat := (search none7 0 n).looked
/-- One binding. -/
def bound (n : Nat) : Nat := let r := search none7 0 n; r.best + r.looked
/-- One pattern match. -/
def matched (n : Nat) : Nat := match search none7 0 n with | ⟨b, l⟩ => b + l
/-- Two calls in one function. -/
def twoCalls (n : Nat) : Nat := (search none7 0 n).best + (search none7 0 n).looked

@[noinline] def bestOf (n : Nat) : Nat := (search none7 0 n).best
@[noinline] def lookedOf (n : Nat) : Nat := (search none7 0 n).looked
/-- Two calls in two functions. -/
def apart (n : Nat) : Nat := bestOf n + lookedOf n

/-- A continuation. -/
def continued (n : Nat) : Nat := searchK none7 0 n fun b l => b + l
/-- Two calls, the second with a number that is equal by definition. -/
def sameNumber (n : Nat) : Nat := (search none7 0 n).best + (search none7 0 (n + 0)).looked
/-- Two calls, the second with a test that is equal by definition: under another name. -/
def sameTest (n : Nat) : Nat := (search none7 0 n).best + (search alias7 0 n).looked
/-- Two calls, the second with the same test as a function that is written out. -/
def wrapped (n : Nat) : Nat := (search none7 0 n).best + (search (fun k => none7 k) 0 n).looked
/-- Two calls, the second with a test that is equal by a proof only. -/
def provedTest (n : Nat) : Nat := (search none7 0 n).best + (search proved7 0 n).looked
/-- The call under a binder, which runs three times. -/
def underBinder (n : Nat) : Nat := (List.range 3).foldl (fun s _ => s + (search none7 0 n).best) 0 + n

/-- Two searches over different numbers, as a pair. -/
@[noinline] def both (n : Nat) : Found × Found := (search none7 0 n, search none7 1 n)
/-- **A field that isn't used**: the second search. -/
def unused (n : Nat) : Nat := (both n).1.looked

/-- The second is read only where the first found something. -/
@[noinline] def pick (r s : Found) : Nat := bif Nat.beq r.best 0 then r.looked else s.looked
/-- **A branch that isn't taken**, with the second search as an argument. -/
def branchArgument (n : Nat) : Nat := pick (search none7 0 n) (search none7 1 n)
/-- The same in one function: the second search is bound before the branch. -/
def branchBound (n : Nat) : Nat :=
  let r := search none7 0 n
  let s := search none7 1 n
  bif Nat.beq r.best 0 then r.looked else s.looked

/-! ## The same number -/

theorem search_none (m : Nat) : (n : Nat) → search none7 m n = ⟨0, n⟩
  | 0 => rfl
  | n + 1 => by
    have h : none7 (m + n) = false := by
      unfold none7
      cases hb : Nat.beq ((m + n) % 7) 9 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb ▸ Nat.mod_lt (m + n) (by decide : 0 < 7) : 9 < 7) (by decide)
    rw [search, search_none m n, step, h]; rfl

/-- Every way, with its name. -/
def ways : List (String × (Nat → Nat)) := [("oneField", oneField), ("bound", bound), ("matched", matched), ("twoCalls", twoCalls), ("apart", apart), ("continued", continued),
  ("sameNumber", sameNumber), ("sameTest", sameTest), ("wrapped", wrapped), ("provedTest", provedTest), ("underBinder", underBinder), ("unused", unused), ("branchArgument", branchArgument),
  ("branchBound", branchBound)]

theorem provedTest_eq (n : Nat) : provedTest n = twoCalls n := by unfold provedTest twoCalls; rw [proved_eq]

/-- **All ways give the same number.** -/
theorem way_eq (n : Nat) : ∀ w ∈ ways, w.2 n = n := by
  have h := search_none 0 n
  have h2 : twoCalls n = n := by unfold twoCalls; rw [h]; exact Nat.zero_add n
  intro w hw
  simp only [ways, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show (search none7 0 n).looked = n; rw [h]
  · exact h2
  · show (match search none7 0 n with | ⟨b, l⟩ => b + l) = n; rw [h]; exact Nat.zero_add n
  · exact h2
  · exact h2
  · show searchK none7 0 n (fun b l => b + l) = n; rw [searchK_eq]; exact h2
  · exact h2
  · exact h2
  · exact h2
  · exact (provedTest_eq n).trans h2
  · show (List.range 3).foldl (fun s _ => s + (search none7 0 n).best) 0 + n = n; rw [h]; exact Nat.zero_add n
  · show (search none7 0 n).looked = n; rw [h]
  · show pick (search none7 0 n) (search none7 1 n) = n; rw [h]; rfl
  · show (bif Nat.beq (search none7 0 n).best 0 then (search none7 0 n).looked else (search none7 1 n).looked) = n; rw [h]; rfl

end Cleap.Bridge.M111Share
