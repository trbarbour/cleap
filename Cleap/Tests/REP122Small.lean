import Cleap.Bridge.REP122Runs
import Cleap.Tests.REP113Two

/-!
# Cleap.Tests.REP122Small: all small environments (step REP122)

Brief REP122 of the work packages after #1147 (#1203); results in doc/reports/REPORT-REP122.md. Step REP103 lists
1,161 environments in which `x₁` settles `x₂`, all choices have one place, and neither of its two conditions holds.
Step REP113 settles 917 of them and leaves 244. Here the same list is written again, and the kernel checks each one.

* `Field`, `env`: a field as a decision tree over at most six shared draws, and the program that has two such fields.
* `list`: the environments. **`covered`**: each of the 244 is of one of the two new kinds.
-/

namespace Cleap.Tests.REP122Small

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Kinds Full₂ Weighed₂ More)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (toss)

/-! ## Fields over shared draws -/

/-- A value, or a draw with the field on each side. -/
inductive Field where
  | val (b : Bool)
  | on (draw : Nat) (l r : Field)

abbrev Six : Ctx := [.shared .bit, .shared .bit, .shared .bit, .shared .bit, .shared .bit, .shared .bit]

def draw : Nat → Tm Six .bit
  | 0 => .var .here
  | 1 => .var (.there .here)
  | 2 => .var (.there (.there .here))
  | 3 => .var (.there (.there (.there .here)))
  | 4 => .var (.there (.there (.there (.there .here))))
  | _ => .var (.there (.there (.there (.there (.there .here)))))

def Field.tm : Field → Tm Six .bit
  | .val b => .lit b
  | .on k l r => .ite (draw k) l.tm r.tm

/-- The environment with these two fields. -/
def env (f : Field × Field) : Tm [] Bits :=
  .letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.pair f.1.tm f.2.tm))))))

/-! ## The list -/

/-- `x₂` with three runs, or with four in four ways. The draws of `x₂` are `0` to `2`. -/
def shapes : List (Nat × (List Field → Field)) :=
  let at_ := fun (l : List Field) i => l.getD i (.val false)
  [(3, fun l => .on 0 (at_ l 0) (.on 1 (at_ l 1) (at_ l 2))),
   (4, fun l => .on 0 (.on 1 (at_ l 0) (at_ l 1)) (.on 1 (at_ l 2) (at_ l 3))),
   (4, fun l => .on 0 (.on 1 (at_ l 0) (at_ l 1)) (.on 2 (at_ l 2) (at_ l 3))),
   (4, fun l => .on 0 (at_ l 0) (.on 1 (at_ l 1) (.on 2 (at_ l 2) (at_ l 3)))),
   (4, fun l => .on 0 (at_ l 0) (.on 1 (.on 2 (at_ l 1) (at_ l 2)) (at_ l 3)))]

/-- All lists of `n` elements. -/
def words {α : Type} (as : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => as.flatMap fun a => (words as n).map (a :: ·)

/-- A field that waits for some draws, from the number `k` on. -/
def waiting (k : Nat) : Nat → Field
  | 0 => .val false
  | n + 1 => .on k (.val false) (waiting (k + 1) n)

/-- What `x₁` waits for after each run of `x₂`. Its own draws are `3` to `5`. -/
def rests (k : Nat) : List Nat → List Field
  | [] => []
  | n :: ns => waiting k n :: rests (k + n) ns

/-- Step REP103's second condition: runs with the same value leave equally much. -/
def even (vs : List Bool) (ns : List Nat) : Bool :=
  (vs.zip ns).all fun a => (vs.zip ns).all fun b => a.1 != b.1 || a.2 == b.2

/-- **The environments of step REP103's program.** With four runs over two draws, `x₁` may read them in the other
order. -/
def list : List (Field × Field) :=
  (shapes.zip (List.range 5)).flatMap fun ((n, shape), i) => (words [false, true] n).flatMap fun vs =>
    (words [0, 1, 2] n).flatMap fun ns =>
      if vs.headD true || even vs ns || 3 < ns.sum then [] else
        let r := rests 3 ns
        let at_ := fun i => r.getD i (.val false)
        (shape r, shape (vs.map .val)) ::
          if i = 1 then [(.on 1 (.on 0 (at_ 0) (at_ 2)) (.on 0 (at_ 1) (at_ 3)), shape (vs.map .val))] else []

/-! ## Each one is settled -/

/-- Six weights are enough for all of them: `x` for the first side, `y` for the second one, and the run whose rest is
counted. -/
def scales : List (Nat × Nat × Nat) := [(1, 6, 0), (6, 1, 3), (1, 4, 1), (6, 1, 2), (1, 3, 2), (6, 1, 1)]

/-- `0`: step REP113 settles it. `1`: no way to cover the start has too few ends. `2`: weights settle it. -/
def kind (f : Field × Field) : Nat :=
  if Kinds (env f) then 0 else if Full₂ (env f) then 1 else
    if scales.any fun (x, y, i) => decide (Weighed₂ (env f) x y i) then 2 else 3

theorem kind_more {f : Field × Field} (h : kind f ≤ 2) : More (env f) := by
  unfold kind at h
  split at h
  · rename_i k; exact .inl k
  split at h
  · rename_i k; exact .inr (.inl k)
  split at h
  · rename_i k
    obtain ⟨⟨x, y, i⟩, _, k⟩ := List.any_eq_true.mp k
    exact .inr (.inr ⟨x, y, i, of_decide_eq_true k⟩)
  · exact absurd h (by decide)

/-- **The interpreter counts them**: 917 as in step REP113, then 187 and 57, and nothing is left. The kernel does so
in `scripts/rep122/Kernel.lean`, which takes some minutes and is no part of the build. -/
def counts : List Nat := let ks := list.map kind; [0, 1, 2, 3].map fun k => ks.count k
#guard counts = [917, 187, 57, 0]

end Cleap.Tests.REP122Small
