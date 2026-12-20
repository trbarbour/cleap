import Cleap.Tests.Sharing
import Cleap.Tests.Boundaries
open Cleap.Std (N)

/-!
# Cleap.Tests.SearchDiff: the sharing regressions through the real search (TASK-3i I6)

Y1.1–Y1.12 (`Cleap/Tests/Sharing.lean`) and B1–B7 (`Cleap/Tests/Boundaries.lean`) were
checked with the test enumerator `Cleap.Tests.answers`. Here every one of them also runs
through `KicsLean.searchAt`, the verified search, and the two must agree: the search reports
exhaustive, every answer is ground, and the multiset of answers is the enumerator's. This
checks the enumerator against the search, and the generated probes of unconnected types
(`Prod.L`, `List.L`; `Cleap/Meta/Connect.lean`) against the hand-written ones of `N.L`.

Values are collapsed to user values with the enumerator's own `Collapse` under no decisions:
a search answer is a probed value, so it is ground exactly when it has no choice, hole,
guard or cut left.
-/

namespace Cleap.Tests.SearchDiff

open Cleap.Tests

/-- The answers of `P` at fuel `n` from the search, collapsed to user values (`none` for an
answer that isn't ground), and whether the search reports exhaustive. -/
def searched {α β : Type} [KicsLean.Normalize α] [Collapse α β] (P : KicsLean.Program α)
    (n : Nat) : List (Option β) × Bool :=
  let r := KicsLean.searchAt P n
  (r.answers.map fun a => match Collapse.run [] a.value with
    | .done b => some b
    | _ => none,
   r.flags.exhaustive)

/-- The search and the enumerator agree on `P` at fuel `n`: exhaustive, and the same multiset
of answers. -/
def agree {α β : Type} [KicsLean.Normalize α] [Collapse α β] [BEq β]
    (P : KicsLean.Program α) (n : Nat) : Bool :=
  let (s, ex) := searched P n
  ex && s.isPerm (answers 32 (P n KicsLean.Supply.root))

/-- And the agreed answers are `expected`, so that a change to both sides is caught too. -/
def agreeOn {α β : Type} [KicsLean.Normalize α] [Collapse α β] [BEq β]
    (P : KicsLean.Program α) (n : Nat) (expected : List β) : Bool :=
  agree P n && (searched P n).1.isPerm (expected.map some)

/-! ## Y1: the sharing table -/

section Y1
open Cleap.Tests.Sharing

#guard agreeOn y1.L 4 [n 0, n 2]
#guard agreeOn y2.L 4 [(n 0, n 0), (n 1, n 1)]
#guard agreeOn y3.L 4 [(n 0, n 0), (n 1, n 1)]
#guard agreeOn y4.L 4 [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]
#guard agreeOn y5.L 4 [(n 0, n 0), (n 1, n 1)]
#guard agreeOn y6.L 4 [n 1]
#guard agreeOn y7.L 4 [(n 0, n 0), (n 1, n 1)]
#guard agreeOn y8.L 4 [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]
#guard agreeOn y7l.L 4 [(n 0, n 0), (n 1, n 1)]
#guard agreeOn y8l.L 4 [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]
#guard agreeOn y9.L 4 [(n 0, n 0), (n 1, n 1)]
#guard agreeOn y10.L 4 [n 0, n 1, n 1, n 2]
#guard agreeOn y11.L 4 [[n 0, n 0], [n 1, n 1]]
#guard agreeOn y12.L 4 [[n 0, n 0], [n 0, n 1], [n 1, n 0], [n 1, n 1]]

end Y1

/-! ## B1–B7: alias and forwarding boundaries -/

section B
open Cleap.Tests.Boundaries

def shared : List (N × N) := [(n 0, n 0), (n 1, n 1)]
def separate : List (N × N) := [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]

#guard agreeOn sharedAlias.L 4 shared
#guard agreeOn separateAlias.L 4 separate
#guard agreeOn sharedAlias2.L 4 shared
#guard agreeOn sharedForward.L 4 shared
#guard agreeOn separateForward.L 4 separate
#guard agreeOn sharedH0.L 4 shared
#guard agreeOn sharedOneLeft.L 4 shared
#guard agreeOn separateOneLeft.L 4 separate
#guard agreeOn sharedOneLeftP.L 4 shared
#guard agreeOn separateOneLeftP.L 4 separate

end B

/-! ## Controls: the comparison can fail -/

/-- A free variable narrowed by `add`: infinitely many answers, so every round meets a
narrowing cut, the search is not exhaustive, and `agree` rejects it. -/
@[logic] def open1 : N := let x : N := free; Sharing.add x .zero
#guard (searched open1.L 4).2 == false
#guard !agree open1.L 4

-- A wrong expectation is rejected even when both sides agree.
#guard agree Sharing.y1.L 4
#guard !agreeOn Sharing.y1.L 4 [n 0, n 1, n 2]

end Cleap.Tests.SearchDiff
