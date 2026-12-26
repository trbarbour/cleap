import Cleap.Tests.REP53Six

/-!
# Cleap.Tests.REP63Seven: a list of tails for seven shared fields gives a theorem about clients (step REP63)

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP63.md. The tails are written as numbers: the digits `1` to
`7` are the fields, and a zero is between two tails. The empty tail isn't written, `read` adds it.

* `line`, `join`, `Written`: the tails in a number and back. That each number comes back is checked for each list, so no
  digit is dropped or misread.
* `withSeven`: these tails for seven fields that are left, and those of steps REP46 and REP53 for fewer.
* **`client_iff`**: if the list passes REP53's check `quick`, the orders decide every client, for up to seven bits in any
  nesting. **`count`**: there are 4,439 orders more than tails in the list.
* `explicit`: a list that passes has the empty tail and each field.

The converse isn't claimed: a family that fails the check may decide.
-/

namespace Cleap.Tests.REP63Seven

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Reading -/

/-- The tails in one number, in front of `acc`, from the last digit on. `w` is what was read of the present tail. -/
def split : Nat → Nat → List (Fin 7) → List (List (Fin 7)) → List (List (Fin 7))
  | 0, _, w, acc => w :: acc
  | f + 1, n, w, acc => bif Nat.beq n 0 then w :: acc else
    bif Nat.beq (Nat.mod n 10) 0 then split f (Nat.div n 10) [] (w :: acc)
    else split f (Nat.div n 10) (Fin.ofNat 7 (Nat.pred (Nat.mod n 10)) :: w) acc

/-- The tails in one number of at most 120 digits. -/
def line (n : Nat) : List (List (Fin 7)) := split 120 n [] []

/-- The digits of some tails after those of `n`, with a zero in front of each. -/
def join (n : Nat) (ws : List (List (Fin 7))) : Nat :=
  ws.foldl (fun n w => w.foldl (fun n x => Nat.succ (Nat.add (Nat.mul n 10) x.val)) (Nat.mul n 10)) n

/-- Each number is the one for its tails, and none of these is empty. So it has the digits 0 to 7 only, and no digit is
lost. -/
def Written (ns : List Nat) : Prop := ∀ n ∈ ns, join 0 (line n) = n ∧ [] ∉ line n

instance (ns : List Nat) : Decidable (Written ns) := inferInstanceAs (Decidable (∀ n ∈ ns, _))

/-- The tails in some numbers, and the empty tail. -/
def read (ns : List Nat) : List (List (Fin 7)) := [] :: ns.flatMap line

/-- An example, and texts that are noticed: another digit, two zeros, and a zero at the end. -/
theorem noticed : line 120305671 = [[0, 1], [2], [4, 5, 6, 0]] ∧ Written [120305671] ∧
    ¬ Written [1238] ∧ ¬ Written [12003] ∧ ¬ Written [120] := by decide +kernel

/-! ## The theorem about clients -/

/-- A list of different fields that isn't all seven is one of the targets. -/
theorem mem_targets {t : List (Fin 7)} (hn : t.Nodup) (hl : t.length < 7) : t ∈ targets 7 :=
  List.mem_filter.mpr ⟨mem_seqs_of hn (fun x _ => List.mem_finRange x) (Nat.le_of_lt hl), by
    rw [decide_eq_true hl, Bool.or_true]⟩

/-- The tails for each number of fields that are left. -/
def withSeven (ws : List (List (Fin 7))) : Patterns
  | 7 => ws
  | k => REP53Six.candidate k

theorem withSeven_passes {ws : List (List (Fin 7))} (h : quick ws (digits 7) = true) :
    ∀ k ≤ 7, passes (withSeven ws k) (targets k) (digits k) = true := fun k hk => by
  rcases Nat.lt_or_eq_of_le hk with h' | rfl
  · match k, h' with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact REP53Six.candidate_passes _ (by decide)
  · exact passes_iff.mpr (quick_passes h fun t ht => (List.mem_filter.mp ht).1)

section Clients

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit} {ws : List (List (Fin 7))}

/-- **The orders decide every client** that shares the result of a piece, for up to seven bits in any nesting, if the
tails for seven fields pass the check. -/
theorem client_iff (h : quick ws (digits 7) = true) (hc : (Leaf.all c).length ≤ 7) :
    (∀ o ∈ family (withSeven ws) c, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  enough (family_meets fun k hk => withSeven_passes h k (Nat.le_trans hk hc))

/-- **How many orders**: 7 × 326 + 21 × 65 + 35 × 16 + 35 × 5 + 21 × 2 + 7 × 2 + 1 = 4,439 for fewer fields that are left,
and the tails for seven. -/
theorem count (hc : (Leaf.all c).length = 7) : (family (withSeven ws) c).length = ws.length + 4439 := by
  have h : ∀ n : Fin 7, (withSeven ws n).length = low n := by
    intro n
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | 6 => exact REP53Six.six_length.1.trans REP53Six.six_length.2.symm
  have split : sizes 7 = 0 :: (sizes 7).tail ∧ (∀ j ∈ (sizes 7).tail, 7 - j < 7) ∧
      ((sizes 7).tail.map fun j => low (7 - j)).sum = 4439 := by decide +kernel
  rw [family_length, hc, total, split.1, List.map_cons, List.sum_cons, ← split.2.2]
  exact congrArg (ws.length + ·) (congrArg List.sum (List.map_congr_left fun j hj => h ⟨7 - j, split.2.1 j hj⟩))

end Clients

/-- A list that passes has the empty tail, and each field is in some tail. -/
theorem explicit {ws : List (List (Fin 7))} (h : quick ws (digits 7) = true) :
    [] ∈ ws ∧ ∀ m : Fin 7, ∃ w ∈ ws, m ∈ w := by
  have H : Passes ws [[0], [1], [2], [3], [4], [5], [6]] (digits 7) := quick_passes h (by decide +kernel)
  refine ⟨H.1, fun m => (H.2 m (List.mem_finRange m) [m] ?_).2 List.mem_cons_self⟩
  exact (by decide : ∀ m : Fin 7, [m] ∈ ([[0], [1], [2], [3], [4], [5], [6]] : List (List (Fin 7)))) m

end Cleap.Tests.REP63Seven
