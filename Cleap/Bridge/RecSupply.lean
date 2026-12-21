import Cleap.Bridge.PairRec
library_module bridge

/-!
# Cleap.Bridge.RecSupply: the reference recursion over a supply, and regions by suffix

Moved, unchanged, from the example module `Cleap.Bridge.AllocRec` (step V8) in step V10, so that
the reusable bridge (`Cleap.Bridge.RecLSLift`, `Cleap.Bridge.Regions`, `Cleap.Bridge.ReachSupp`)
and the generator's proof of `IsRecLS` (`Cleap.Meta.PairTarget`) can name them without importing
an example. The declarations keep their names, in `Cleap.Bridge.AllocRec`.

* `StepS`, `recGS`, `recLS` and their equations: `recG`/`recL` of `Cleap.Bridge.PairRec` with a
  supply. The successor branch passes `0 :: s` to the recursive call and `s` to the step; a
  narrowed hole continues at `s` (the generated `addC.G`'s layout).
* `Fresh`, `suffix_disjoint`: regions by path suffix.
* `deep k s`: the path `0 … 0 :: s` with `k` zeros, the supply of the recursion `k` levels down.
-/

namespace Cleap.Bridge

namespace AllocRec

open KicsLean (ID Supply)

/-! ## The reference recursion over a supply -/

/-- A step at fuel `n` and supply `s`, over the predecessor and the recursive result. -/
abbrev StepS := Nat → Supply → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L

/-- One fuel level of the recursion over a supply: the successor branch passes `0 :: s` to the
recursive call and `s` to the step; a narrowed hole continues at `s` (`addC.G`'s layout). -/
def recGS (k : Supply → KicsLean.N.L → KicsLean.N.L) (z : KicsLean.N.L)
    (st : Supply → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L) :
    Supply → KicsLean.N.L → KicsLean.N.L
  | _, .zero => z
  | s, .succ p => st s p (recGS k z st (0 :: s) p)
  | s, .choice i ars alts => .choice i ars fun j => recGS k z st s (alts j)
  | _, .fail => .fail
  | s, .hole i => KicsLean.N.L.narrow i (k s)
  | s, .guard g c x => .guard g c (recGS k z st s x)
  | _, .cut => .cut

/-- The recursion over a supply at fuel `n`. -/
def recLS (z : Nat → KicsLean.N.L) (st : StepS) : Nat → Supply → KicsLean.N.L → KicsLean.N.L
  | 0 => recGS (fun _ _ => .cut) (z 0) (st 0)
  | n + 1 => recGS (recLS z st n) (z (n + 1)) (st (n + 1))

section Eqns

variable (tz : Nat → KicsLean.N.L) (st : StepS)

theorem recLS_zero (n : Nat) (s : Supply) : recLS tz st n s .zero = tz n := by cases n <;> rfl

theorem recLS_succ (n : Nat) (s : Supply) (p : KicsLean.N.L) :
    recLS tz st n s (.succ p) = st n s p (recLS tz st n (0 :: s) p) := by cases n <;> rfl

theorem recLS_choice (n : Nat) (s : Supply) (i : ID) (ars : List Nat) (alts : Nat → KicsLean.N.L) :
    recLS tz st n s (.choice i ars alts) =
      KicsLean.NonDet.choice i ars fun j => recLS tz st n s (alts j) := by cases n <;> rfl

theorem recLS_guard (n : Nat) (s : Supply) (g : ID) (c : KicsLean.Constraint) (x : KicsLean.N.L) :
    recLS tz st n s (.guard g c x) = .guard g c (recLS tz st n s x) := by cases n <;> rfl

theorem recLS_hole (n : Nat) (s : Supply) (i : ID) :
    recLS tz st (n + 1) s (.hole i) = KicsLean.NonDet.choice i [0, 1] fun
      | 0 => recLS tz st n s .zero
      | 1 => recLS tz st n s (.succ (.hole (.arg 0 i)))
      | _ => KicsLean.NonDet.fail := rfl

end Eqns

/-! ## Regions -/

/-- No path of `L` lies in the region of supply `s`. -/
def Fresh (s : Supply) (L : List (List Nat)) : Prop := ∀ c, c ∈ L → ¬ s <:+ c

theorem Fresh.below {s s' : Supply} {L : List (List Nat)} (hs : s <:+ s') (h : Fresh s L) :
    Fresh s' L :=
  fun c hc h' => h c hc (hs.trans h')

/-- **Sibling regions are disjoint**: nothing lies below both `0 :: s` and `1 :: s`. -/
theorem suffix_disjoint {s c : List Nat} (h₀ : (0 :: s) <:+ c) (h₁ : (1 :: s) <:+ c) : False := by
  rw [List.suffix_iff_eq_drop] at h₀ h₁
  have e : (0 :: s : List Nat) = 1 :: s := by rw [h₀, h₁]; rfl
  exact nomatch e

/-- The path `0 … 0 :: s` with `k` zeros. -/
def deep : Nat → Supply → Supply
  | 0, s => s
  | k + 1, s => deep k (0 :: s)

theorem deep_length : ∀ (k : Nat) (s : Supply), (deep k s).length = k + s.length
  | 0, _ => (Nat.zero_add _).symm
  | k + 1, s => by rw [deep, deep_length k (0 :: s), List.length_cons]; omega
end AllocRec

end Cleap.Bridge
