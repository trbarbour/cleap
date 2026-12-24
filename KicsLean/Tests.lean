import KicsLean.Proofs
import KicsLean.Completeness
import KicsLean.SearchExamples

/-!
# KicsLean.Tests: regression tests T1–T8 (doc/TASK.md)

Every test is a `#guard`, so `lake build` fails if one breaks. T1–T4 are the design's
regression tests (prototype plan, step 2); T5–T7 cover the step 1 functions; T8 checks
once-only reporting across rounds (D23). Extra tests (X*) cover aliasing, the missing
occurs check, `Bool.L` unification and `append`.

Step 2b (doc/TASK-2.md) adds U1–U11 (unification), P1–P3 (pairs), L1–L3 (laziness of
failure) and checks the early stop of `Refining.search` (C5). T1–T8 and X1–X6 are R1:
unchanged answers, flags translated to C4 (`exhaustive` is `Flags.none`, `cut` is
`Flags.cut`).
-/

namespace KicsLean.Tests

open KicsLean
-- The unifiers for lists and pairs have no proved laws: tests only (KicsLean/Lifted.lean).
open scoped KicsLean.Unverified

/-! ## Programs -/

/-- T1: `double coin`. -/
def T1 : Program N.L := fun n s => double.L n (coin s)

/-- T2: `add coin coin`, two separate coins. -/
def T2 : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  add.L n (coin s₁) (coin s₂)

/-- T3: `add free coin`, the ID-collision regression. -/
def T3 : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  add.L n (free s₁) (coin s₂)

/-- T4: `let x := free; guard (add x x =:= 4); x`. -/
def T4 : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (unify s₂ (add.L n x x) (N.L.ofNat 4)) x

/-- T5a: `half coin`. -/
def T5a : Program N.L := fun n s => half.L n (coin s)

/-- T5b: `let x := free; guard (half x =:= 1); x`. -/
def T5b : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (unify s₂ (half.L n x) (N.L.ofNat 1)) x

/-- T6: `let x := free; let y := free; guard (isZeroSum x y =:= true); x`. -/
def T6 : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s₃) := Supply.split s'
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (unify s₃ (isZeroSum.L n x y) .true) x

/-- T7: `not (choice i true false)`, written with `choice` directly. -/
def T7 : Program Bool.L := fun n s =>
  not.L n (.choice s.id [0, 0] fun | 0 => .true | 1 => .false | _ => .fail)

/-! ## Helpers -/

/-- The answers of a round as sorted naturals; `none` if one is not ground. -/
def nats (as : List (Answer N.L)) : Option (List Nat) :=
  (as.mapM (fun (a : Answer N.L) => a.value.toNat?)).map (·.mergeSort)

/-- The answers of a round as sorted booleans (`false` first). -/
def bools (as : List (Answer Bool.L)) : Option (List Bool) :=
  (as.mapM (fun (a : Answer Bool.L) => a.value.toBool?)).map (·.mergeSort (fun a b => !a || b))

/-- `searchAt P n` gives exactly `expected` (as a multiset) and flags `flags`. -/
def roundIs (P : Program N.L) (n : Nat) (expected : List Nat) (flags : Flags) : Bool :=
  let r := searchAt P n
  nats r.answers == some expected && r.flags == flags

/-! ## T1–T4: the design's regression tests -/

-- T1: `double coin` gives 0, 2, exhaustive, at any fuel (call-time choice, L5).
#guard (List.range 9).all fun n => roundIs T1 n [0, 2] .none

-- T2: `add coin coin` gives 0, 1, 1, 2, exhaustive, at any fuel.
#guard (List.range 9).all fun n => roundIs T2 n [0, 1, 1, 2] .none

-- T3: `add free coin` at fuel 3 gives 0, 1, 1, 2, 2, 3 with flag cut.
#guard roundIs T3 3 [0, 1, 1, 2, 2, 3] Flags.cut

-- T4: no answer at fuel 0–2 (cut); 2 with cut at 3–4; 2 exhaustive from 5.
#guard [0, 1, 2].all fun n => roundIs T4 n [] Flags.cut
#guard [3, 4].all fun n => roundIs T4 n [2] Flags.cut
#guard (List.range' 5 12).all fun n => roundIs T4 n [2] .none

/-! ## T5–T7: the step 1 functions -/

-- T5a: `half coin` gives 0, 0, exhaustive, at any fuel.
#guard (List.range 9).all fun n => roundIs T5a n [0, 0] .none

-- T5b: `guard (half x =:= 1); x` gives 2, 3, exhaustive from fuel 4.
-- Below: nothing (cut) at fuel 0–2, only 2 (cut) at fuel 3.
#guard [0, 1, 2].all fun n => roundIs T5b n [] Flags.cut
#guard roundIs T5b 3 [2] Flags.cut
#guard (List.range' 4 12).all fun n => roundIs T5b n [2, 3] .none

-- T6: `guard (isZeroSum x y =:= true); x` gives 0, exhaustive from fuel 1; cut at 0.
#guard roundIs T6 0 [] Flags.cut
#guard (List.range' 1 12).all fun n => roundIs T6 n [0] .none

-- T7: `not (choice i true false)` gives false, true, exhaustive, at any fuel.
#guard (List.range 9).all fun n =>
  let r := searchAt T7 n
  bools r.answers == some [false, true] && r.flags == .none

/-! ## T8: rounds report each answer once (B13, D23)

Step 2d (H4) moved this test to the public iterative search, `Refining.search`, which
needs T3's refinement proof: `add` is argument-monotone (`add_mono`). -/

/-- T3 with its refinement proof. -/
def T3R : Refining N.L :=
  ⟨T3, fun _ h => add_mono h (N.L.Approx.refl _) (N.L.Approx.refl _)⟩

-- `Refining.search 8` on T3 runs rounds 1, 2, 4, 8 (T3 is never exhaustive) …
#guard ((T3R.search 8).perRound.map (·.1)) == [1, 2, 4, 8]

-- … reports exactly the answers of `searchAt 8`, each decision path once, flag cut.
#guard
  let s := T3R.search 8
  let r := searchAt T3 8
  s.answers.length == r.answers.length &&
  r.answers.all (fun a => (s.answers.filter (fun b => a.map.sameAs b.map)).length == 1) &&
  nats s.answers == nats r.answers && s.flags == Flags.cut

/-! ## C4: the flags are independent

A round can be cut by fuel and by the node budget at once; the old single flag could not
say so. -/

-- T3 at fuel 3 with a budget of 2 nodes: work is left, no `cut` met yet.
#guard (searchAt T3 3 2).flags == ⟨false, true, false⟩
-- T3 at fuel 0 with a budget of 2 nodes: the second node is a `cut`, and work is left.
#guard (searchAt T3 0 2).flags == ⟨true, true, false⟩
-- T3 at fuel 3 with the default budget: only `narrowingCut`.
#guard (searchAt T3 3).flags == ⟨true, false, false⟩

/-! ## The early stop (C5)

`guardedDoubleR 4` is T4 with its refinement proof (`Proofs.lean`). T4 is exhaustive from
fuel 5, so `Refining.search 64` runs rounds 1, 2, 4, 8 and stops; the all-rounds
reference `searchAllRounds 64` runs all seven rounds and reports the same answers and
flags (`Refining.search_eq`). -/

#guard
  let e := (guardedDoubleR (N.L.ofNat 4)).search 64
  let s := searchAllRounds (guardedDoubleR (N.L.ofNat 4)).run 64
  e.perRound.map (·.1) == [1, 2, 4, 8] && s.perRound.map (·.1) == [1, 2, 4, 8, 16, 32, 64] &&
  nats e.answers == some [2] && nats s.answers == some [2] && e.flags == .none && s.flags == .none

-- Without a proof there is no early stop: the all-rounds reference runs every round.
#guard ((searchAllRounds T4 64).perRound.map (·.1)) == [1, 2, 4, 8, 16, 32, 64]

/-! ## R2: why the public iterative search needs a refining program (H4)

A program that returns `zero` at fuel 1 and `succ zero` at fuel 2, both under the empty
map, does not refine with fuel. Deduplicating across rounds by decision path drops its
second value (REVIEW-2C-3X 2.6). -/

/-- R2: `zero` at fuel 0 and 1, `succ zero` from fuel 2: not refining. -/
def R2 : Program N.L := fun n _ => if n ≤ 1 then .zero else .succ .zero

-- The all-rounds search reports only 0: round 2's answer has the same (empty) map as
-- round 1's, so it is suppressed. Pinned as the record of why `search` was withdrawn.
#guard
  let s := searchAllRounds R2 2
  s.perRound.map (·.1) == [1, 2] && nats s.answers == some [0] &&
  s.perRound.map (·.2.2) == [1, 0]
-- One round at fuel 2 gives 1.
#guard nats (searchAt R2 2).answers == some [1]

/-! ## Extra tests -/

/-- X1: `let x, y := free; guard (x =:= y); guard (y =:= 1); x` (aliasing, D10). -/
def X1 : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s'') := Supply.split s'
  let (s₃, s₄) := Supply.split s''
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (unify s₃ x y) (ensure.L n (unify s₄ y (N.L.ofNat 1)) x)

-- X1: the alias carries the binding of `y` to `x`, including the argument hole of `y`.
#guard roundIs X1 2 [1] .none

/-- X2: like X1, but `x` is bound after the alias: `x =:= y; x =:= 1; y`. -/
def X2 : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s'') := Supply.split s'
  let (s₃, s₄) := Supply.split s''
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (unify s₃ x y) (ensure.L n (unify s₄ x (N.L.ofNat 1)) y)

#guard roundIs X2 2 [1] .none

/-- X3: `let x := free; guard (x =:= succ x); x`, which needs an occurs check. -/
def X3 : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (unify s₂ x (.succ x)) x

-- X3: the occurs check (C3) rejects the cyclic binding, so no answer.
#guard roundIs X3 2 [] .none

/-- X4: an open answer: `free` alone is reported as its hole `_p` (B12). -/
def X4 : Program N.L := fun _ s => free s

#guard
  let r := searchAt X4 3
  r.answers.map (·.value.render) == ["_"] && r.flags == .none

/-- X5: `Bool.L` unification: `let b := free; guard (not b =:= true); b`. -/
def X5 : Program Bool.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let b : Bool.L := free s₁
  ensure.L n (unify s₂ (not.L n b) .true) b

#guard
  let r := searchAt X5 1
  bools r.answers == some [false] && r.flags == .none

/-- X6: `append [coin] (free)` on `List.L N.L`; the result's length is fixed. -/
def X6 : Program (List.L N.L) := fun n s =>
  let (s₁, s₂) := Supply.split s
  append.L n (.cons (coin s₁) .nil) (.cons (.zero) .nil) |> fun xs =>
  append.L n xs (free s₂)

/-- The ground elements of a list answer, if the spine is closed. -/
def listNats : List.L N.L → Option (List Nat)
  | .nil => some []
  | .cons h t => do pure ((← h.toNat?) :: (← listNats t))
  | _ => none

#guard
  let r := searchAt X6 2
  r.answers.length == 2 && r.flags == .none &&
  (r.answers.map (fun a => match a.value with
    | .cons h (.cons _ (.hole _)) => h.toNat?
    | _ => none)) == [some 0, some 1]

-- Lifted definitions reduce in the kernel (they are structural, D3): `rfl` proofs.
example : add.L 3 (N.L.ofNat 2) (N.L.ofNat 1) = N.L.ofNat 3 := rfl
example : half.L 4 (N.L.ofNat 5) = N.L.ofNat 2 := rfl
example : not.L 0 .true = .false := rfl
example : isZeroSum.L 1 .zero .zero = .true := rfl


/-! ## Step 2b: helpers

A query has variables, drawn from disjoint supplies, and a list of constraints, each a
`Bool.L` that still waits for its guard's supply; the program asserts the constraints in
order with `ensure` and then returns its result. U10 reorders the constraints. -/

/-- The `k`-th supply of a family: `0 :: s`, `0 :: 1 :: s`, …: disjoint subtrees. -/
def nth (s : Supply) : Nat → Supply
  | 0 => (Supply.split s).1
  | k + 1 => nth (Supply.split s).2 k

/-- `c₁ &> c₂ &> … &> x`. -/
def guards {α : Type} [NonDet α] (n : Nat) : List Bool.L → α → α
  | [], x => x
  | c :: cs, x => ensure.L n c (guards n cs x)

/-- A query: constraints and result, given fuel and the variables' supplies. -/
structure Query (α : Type) where
  cs : Nat → (Nat → Supply) → List (Supply → Bool.L)
  res : Nat → (Nat → Supply) → α

/-- The program of a query, with its constraints in the order `perm` (indices into the
constraint list; `[]` keeps the written order). Guard supplies follow the written order. -/
def Query.prog {α : Type} [NonDet α] (q : Query α) (perm : List Nat := []) : Program α :=
  fun n s =>
    let (sv, sg) := Supply.split s
    let v := nth sv
    let cs := (q.cs n v).zipIdx.map (fun (c, k) => c (nth sg k))
    let cs' := if perm.isEmpty then cs else perm.filterMap (cs[·]?)
    guards n cs' (q.res n v)

/-- A variable of type `N.L`. -/
def vN (v : Nat → Supply) (k : Nat) : N.L := free (v k)

/-- A variable of type `List.L N.L`. -/
def vL (v : Nat → Supply) (k : Nat) : List.L N.L := free (v k)

/-- Numerals. -/
def num (k : Nat) : N.L := N.L.ofNat k

/-- A list of numerals. -/
def nums : List Nat → List.L N.L
  | [] => .nil
  | k :: ks => .cons (num k) (nums ks)

/-- Display a list answer. -/
def renderL : List.L N.L → String
  | .nil => "[]"
  | .cons h t => h.render ++ " :: " ++ renderL t
  | .hole i => toString i
  | _ => "?"

/-- The rendered answers of a round, sorted, and its flags. -/
def shape (r : Result N.L) : List String × Flags :=
  ((r.answers.map (·.value.render)).mergeSort, r.flags)

/-- The six orders of three constraints. -/
def perms3 : List (List Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-! ## U1–U9: unification -/

/-- U1: `x =:= 1; y =:= 1; x =:= y; x` (the bug: two decided variables aliased, C2). -/
def U1 : Query N.L where
  cs _ v := [(unify · (vN v 0) (num 1)), (unify · (vN v 1) (num 1)), (unify · (vN v 0) (vN v 1))]
  res _ v := vN v 0

-- U1: 1, exhaustive, at any fuel (no narrowing).
#guard (List.range 6).all fun n => roundIs U1.prog n [1] .none

/-- U2: `add x 0 =:= 1; y =:= 1; x =:= y; x` (`x` decided by narrowing, `y` by binding). -/
def U2 : Query N.L where
  cs n v := [(unify · (add.L n (vN v 0) .zero) (num 1)), (unify · (vN v 1) (num 1)),
    (unify · (vN v 0) (vN v 1))]
  res _ v := vN v 0

-- U2: nothing, cut, at fuel 0–1; 1, exhaustive, from fuel 2 ("enough fuel" = 2).
#guard [0, 1].all fun n => roundIs U2.prog n [] Flags.cut
#guard (List.range' 2 10).all fun n => roundIs U2.prog n [1] .none

/-- U3: `x =:= x; x`. -/
def U3 : Query N.L where
  cs _ v := [(unify · (vN v 0) (vN v 0))]
  res _ v := vN v 0

-- U3: one open answer, exhaustive, at any fuel, and no enumeration: one search node, and
-- `=:=` emits no binding at all.
#guard (List.range 6).all fun n =>
  let r := searchAt U3.prog n
  (r.answers.map (·.value.render)) == ["_0.0"] && r.flags == .none && r.nodes == 1
#guard unify [] (vN (nth []) 0) (vN (nth []) 0) matches .true

/-- U4: `x =:= y; y =:= x; x`. -/
def U4 : Query N.L where
  cs _ v := [(unify · (vN v 0) (vN v 1)), (unify · (vN v 1) (vN v 0))]
  res _ v := vN v 0

-- U4: one open answer (`x`'s representative is `y`), exhaustive.
#guard (List.range 6).all fun n =>
  let r := searchAt U4.prog n
  (r.answers.map (·.value.render)) == ["_0.1.0"] && r.flags == .none

/-- U5: `x =:= [1]; y =:= [2]; x =:= y` (lists; reconciliation of two decided terms). -/
def U5 : Query (List.L N.L) where
  cs _ v := [(unify · (vL v 0) (nums [1])), (unify · (vL v 1) (nums [2])),
    (unify · (vL v 0) (vL v 1))]
  res _ v := vL v 0

/-- U6: `x =:= y; x =:= [1]; y =:= [2]` (alias first). -/
def U6 : Query (List.L N.L) where
  cs _ v := [(unify · (vL v 0) (vL v 1)), (unify · (vL v 0) (nums [1])),
    (unify · (vL v 1) (nums [2]))]
  res _ v := vL v 0

-- U5, U6: no answer, exhaustive, at any fuel.
#guard (List.range 6).all fun n =>
  let r := searchAt U5.prog n
  r.answers.isEmpty && r.flags == .none
#guard (List.range 6).all fun n =>
  let r := searchAt U6.prog n
  r.answers.isEmpty && r.flags == .none

/-- U7: `x =:= succ x; x`. -/
def U7 : Query N.L where
  cs _ v := [(unify · (vN v 0) (.succ (vN v 0)))]
  res _ v := vN v 0

-- U7: no answer, exhaustive.
#guard (List.range 6).all fun n => roundIs U7.prog n [] .none

/-- The bindings of a plain `=:=`, read off its guard. -/
def bindsOf : Bool.L → Option Binds
  | .true => some []
  | .guard _ (.bind bs) .true => some bs
  | _ => none

/-- The map after a list of plain unifications from the empty map, if they succeed. -/
def mapAfter : List Bool.L → Option DecisionMap
  | [] => some []
  | u :: us => do
    let D ← mapAfter us
    D.addBinds (← bindsOf u)

-- U7 fails by the occurs check, not by `resolve` running out of fuel: the bindings are
-- `x ↦ succ _`, `arg 0 x ↦ alias x`; the second is rejected by `addBinds` itself (the
-- `ctor` binding alone is accepted), and at that point `occurs` reports the cycle.
#guard
  let x : N.L := free [7]
  match bindsOf (unify [] x (.succ x)) with
  | some [b₁, b₂] => match DecisionMap.addBinds [] [b₁] with
    | some D => D.addBinds [b₂] == none && D.occurs (D.canon (.arg 0 (.prog [7]))) (.prog [7])
    | none => false
  | _ => false

/-- U8: `xs =:= 1 :: xs`. -/
def U8 : Query (List.L N.L) where
  cs _ v := [(unify · (vL v 0) (.cons (num 1) (vL v 0)))]
  res _ v := vL v 0

-- U8: no answer, exhaustive; rejected by `addBinds` (occurs check).
#guard (List.range 6).all fun n =>
  let r := searchAt U8.prog n
  r.answers.isEmpty && r.flags == .none
#guard
  let xs : List.L N.L := free [7]
  mapAfter [unify [] xs (.cons (num 1) xs)] == none

/-- U9a: `x =:= succ y; y =:= x`. -/
def U9a : Query N.L where
  cs _ v := [(unify · (vN v 0) (.succ (vN v 1))), (unify · (vN v 1) (vN v 0))]
  res _ v := vN v 0

/-- U9b: `x =:= succ y; y =:= succ x`. -/
def U9b : Query N.L where
  cs _ v := [(unify · (vN v 0) (.succ (vN v 1))), (unify · (vN v 1) (.succ (vN v 0)))]
  res _ v := vN v 0

-- U9: no answer, exhaustive, by the occurs check (`addBinds` rejects the second
-- constraint on the map built by the first).
#guard (List.range 6).all fun n => roundIs U9a.prog n [] .none && roundIs U9b.prog n [] .none
#guard
  let x : N.L := free [7]
  let y : N.L := free [8]
  mapAfter [unify [] y x, unify [] x (.succ y)] == none &&
  mapAfter [unify [] y (.succ x), unify [] x (.succ y)] == none &&
  (mapAfter [unify [] x (.succ y)]).isSome

/-! ## U10: the order of constraints does not matter -/

-- Every order of U1, U2, U5 and U6 gives the same answers and flags as the written one.
#guard [0, 1, 2, 4].all fun n => perms3.all fun p =>
  shape (searchAt (U1.prog p) n) == shape (searchAt U1.prog n)
#guard [0, 1, 2, 4].all fun n => perms3.all fun p =>
  shape (searchAt (U2.prog p) n) == shape (searchAt U2.prog n)
#guard [0, 2].all fun n => perms3.all fun p =>
  let r := searchAt (U5.prog p) n
  let r₀ := searchAt U5.prog n
  r.answers.length == r₀.answers.length && r.flags == r₀.flags
#guard [0, 2].all fun n => perms3.all fun p =>
  let r := searchAt (U6.prog p) n
  let r₀ := searchAt U6.prog n
  r.answers.length == r₀.answers.length && r.flags == r₀.flags
-- … and the orders that make U2 succeed only after narrowing agree at every fuel.
#guard (List.range 6).all fun n => perms3.all fun p =>
  shape (searchAt (U2.prog p) n) == shape (searchAt U2.prog n)

/-! ## U11: comparison with the reference unifier

All terms up to size 4 (constructors plus variables) over three `N.L` variables, and over
three list variables with those as elements. For every equation `a =:= b` between two such
terms of the same type, from the empty map, the real unifier (`unify`, then `addBinds`)
and the reference (`Reference.unifyRef`) agree on success, and on the solution: the six
variables resolve to the same terms up to renaming. The same is checked for every
sequence of two `N.L` equations up to size 3, and for a fixed pseudo-random sample of
sequences of three mixed equations, which are needed to alias two decided variables. -/

/-- The six variables. -/
def varIDs : List ID := [.prog [100], .prog [101], .prog [102], .prog [103], .prog [104], .prog [105]]

/-- `N.L` terms of size exactly `k` over the first three variables. -/
def nTerms : Nat → List N.L
  | 0 => []
  | 1 => .zero :: ([100, 101, 102].map fun p => .hole (.prog [p]))
  | k + 2 => (nTerms (k + 1)).map .succ

/-- `N.L` terms up to size `k`. -/
def nTermsUpTo (k : Nat) : List N.L := (List.range (k + 1)).flatMap nTerms

/-- List terms by size, sizes `0 … k`: a table, so that each size is built from smaller ones
by structural recursion. A `cons` of size `S` has a head of size `i + 1` and a tail of size
`S - 2 - i`. -/
def lTable : Nat → Array (List (List.L N.L))
  | 0 => #[[]]
  | k + 1 =>
    let t := lTable k
    let new : List (List.L N.L) :=
      if k = 0 then .nil :: ([103, 104, 105].map fun p => .hole (.prog [p]))
      else (List.range k).flatMap fun i =>
        (nTerms (i + 1)).flatMap fun h => (t[k - 1 - i]!).map fun tl => .cons h tl
    t.push new

/-- List terms of size exactly `k`. -/
def lTerms (k : Nat) : List (List.L N.L) := (lTable k)[k]!

/-- An equation, as the real unifier sees it and as the reference does. -/
structure Eqn where
  real : Bool.L
  ref : Reference.Term × Reference.Term

instance : Inhabited Eqn := ⟨⟨.true, (default, default)⟩⟩

/-- The equation `a =:= b` on `N.L`. -/
def eqN (a b : N.L) : Option Eqn := do
  pure ⟨unify [99] a b, (← Reference.N.toTerm a, ← Reference.N.toTerm b)⟩

/-- The equation `a =:= b` on lists. -/
def eqL (a b : List.L N.L) : Option Eqn := do
  pure ⟨unify [99] a b, (← Reference.L.toTerm a, ← Reference.L.toTerm b)⟩

/-- The six variables resolved through a real map, as terms. -/
def realSolution (D : DecisionMap) : Option (List Reference.Term) := do
  let ns ← [100, 101, 102].mapM fun p => match N.L.probe D (.hole (.prog [p])) with
    | .value v => Reference.N.toTerm v
    | _ => none
  let ls ← [103, 104, 105].mapM fun p => match List.L.probe D (.hole (.prog [p]) : List.L N.L) with
    | .value v => Reference.L.toTerm v
    | _ => none
  pure (ns ++ ls)

/-- The six variables under a reference substitution. -/
def refSolution (σ : Reference.Subst) : List Reference.Term :=
  varIDs.map fun v => (Reference.Term.var v).subst σ

/-- Real and reference agree on a sequence of equations: same success, and the same
solution up to renaming. `false` also if the reference runs out of fuel or a real
resolution does not produce a plain value (it would, if `resolve`'s fuel ran out). -/
def agree (eqs : List Eqn) : Bool :=
  let real := mapAfter (eqs.map (·.real)).reverse
  let ref := eqs.foldl (fun acc e => match acc with
    | some (some σ) => Reference.unifyRef σ e.ref.1 e.ref.2
    | other => other) (some (some []))
  match real, ref with
  | none, some none => true
  | some D, some (some σ) => match realSolution D with
    | some ts => Reference.canonicalNames ts == Reference.canonicalNames (refSolution σ)
    | none => false
  | _, _ => false

/-- All `N.L` equations with sides up to size `k`. -/
def eqnsN (k : Nat) : List Eqn :=
  (nTermsUpTo k).flatMap fun a => (nTermsUpTo k).filterMap fun b => eqN a b

/-- All list equations with sides up to size `k`. -/
def eqnsL (k : Nat) : List Eqn :=
  let ts := (List.range (k + 1)).flatMap lTerms
  ts.flatMap fun a => ts.filterMap fun b => eqL a b

-- The term counts, so that the comparison cannot pass vacuously.
#guard (nTermsUpTo 4).length == 16
#guard ((List.range 5).flatMap lTerms).length == 36
#guard (eqnsN 4).length == 256 && (eqnsL 4).length == 1296

-- U11: single equations up to size 4.
#guard (eqnsN 4).all fun e => agree [e]
#guard (eqnsL 4).all fun e => agree [e]

-- Sequences of two `N.L` equations up to size 3.
#guard (eqnsN 3).all fun e₁ => (eqnsN 3).all fun e₂ => agree [e₁, e₂]

/-- A linear congruential generator, for a fixed sample. -/
def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- `count` sequences of three equations drawn from `pool`, deterministically. -/
def sample (pool : Array Eqn) (count : Nat) : List (List Eqn) :=
  ((List.range count).foldl (fun (acc : List (List Eqn) × Nat) _ =>
    let x₁ := lcg acc.2
    let x₂ := lcg x₁
    let x₃ := lcg x₂
    let pick (x : Nat) := pool[(x / 65536) % pool.size]!
    ([pick x₁, pick x₂, pick x₃] :: acc.1, x₃)) ([], 1)).1

/-- Equations that the sample draws from: the list equations up to size 4 and the
`N.L` equations up to size 3. -/
def pool : Array Eqn := ((eqnsL 4) ++ (eqnsN 3)).toArray

-- Sequences of three, sampled.
#guard (sample pool 4000).all agree

/-- Ordered pairs of distinct variables among `ps`. -/
def varPairs (ps : List Nat) : List (Nat × Nat) :=
  ps.flatMap fun p => (ps.filter (· ≠ p)).map fun q => (p, q)

-- Systematic merges (C2): `x =:= t₁; y =:= t₂; x =:= y` for all distinct variables `x`,
-- `y` and all terms `t₁`, `t₂` up to size 3, so that both are decided when aliased
-- (unless `t₁` or `t₂` is a variable, or the occurs check bites first).
#guard (varPairs [100, 101, 102]).all fun (p, q) =>
  let x : N.L := .hole (.prog [p])
  let y : N.L := .hole (.prog [q])
  (nTermsUpTo 3).all fun t₁ => (nTermsUpTo 3).all fun t₂ =>
    match eqN x t₁, eqN y t₂, eqN x y with
    | some e₁, some e₂, some e₃ => agree [e₁, e₂, e₃]
    | _, _, _ => false
#guard (varPairs [103, 104, 105]).all fun (p, q) =>
  let x : List.L N.L := .hole (.prog [p])
  let y : List.L N.L := .hole (.prog [q])
  let ts := (List.range 4).flatMap lTerms
  ts.all fun t₁ => ts.all fun t₂ =>
    match eqL x t₁, eqL y t₂, eqL x y with
    | some e₁, some e₂, some e₃ => agree [e₁, e₂, e₃]
    | _, _, _ => false

/-! ## P1–P3: pairs (C7) -/

/-- A pair answer of two numerals. -/
def pairNats : Pair.L N.L N.L → Option (Nat × Nat)
  | .mk a b => do pure (← a.toNat?, ← b.toNat?)
  | _ => none

/-- The answers of a pair round, sorted, if all are pairs of numerals. -/
def pairs (r : Result (Pair.L N.L N.L)) : Option (List (Nat × Nat)) :=
  (r.answers.mapM (fun a => pairNats a.value)).map
    (·.mergeSort (fun p q => p.1 < q.1 || (p.1 = q.1 && p.2 ≤ q.2)))

/-- P1: `let x := coin; (x, x)`. -/
def P1 : Program (Pair.L N.L N.L) := fun _ s =>
  let x := coin s
  .mk x x

/-- P2: `x =:= coin; (x, x)`. -/
def P2 : Program (Pair.L N.L N.L) := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s₃) := Supply.split s'
  let x : N.L := free s₁
  ensure.L n (unify s₃ x (coin s₂)) (.mk x x)

/-- P3: `(coin, coin)`. -/
def P3 : Program (Pair.L N.L N.L) := fun _ s =>
  let (s₁, s₂) := Supply.split s
  .mk (coin s₁) (coin s₂)

-- P1, P2: only equal pairs; P3: all four. Exhaustive at any fuel (no narrowing).
#guard (List.range 6).all fun n =>
  let r := searchAt P1 n
  pairs r == some [(0, 0), (1, 1)] && r.flags == .none
#guard (List.range 6).all fun n =>
  let r := searchAt P2 n
  pairs r == some [(0, 0), (1, 1)] && r.flags == .none
#guard (List.range 6).all fun n =>
  let r := searchAt P3 n
  pairs r == some [(0, 0), (0, 1), (1, 0), (1, 1)] && r.flags == .none

-- `=:=` on pairs: `(x, 1) =:= (0, y); (x, y)` gives `(0, 1)`.
#guard
  let P : Program (Pair.L N.L N.L) := fun n s =>
    let (s₁, s') := Supply.split s
    let (s₂, s₃) := Supply.split s'
    let x : N.L := free s₁
    let y : N.L := free s₂
    ensure.L n (unify s₃ (Pair.L.mk x (num 1)) (.mk (num 0) y)) (.mk x y)
  let r := searchAt P 0
  pairs r == some [(0, 1)] && r.flags == .none

/-! ## L1–L3: failure is a value (DESIGN, "Strict evaluation doesn't change the meaning") -/

/-- L1: `ignore failed`. -/
def L1 : Program N.L := fun n _ => ignore.L n (NonDet.fail : N.L)

/-- L2: `ignore free`. -/
def L2 : Program N.L := fun n s => ignore.L n (free s : N.L)

/-- L3: `first (1 :: failed)`. -/
def L3 : Program N.L := fun n _ => first.L n (.cons (num 1) .fail)

#guard (List.range 4).all fun n => roundIs L1 n [1] .none
#guard (List.range 4).all fun n => roundIs L2 n [1] .none
#guard (List.range 4).all fun n => roundIs L3 n [1] .none

-- `first` narrows a free list and fails on `[]`: `first free` at fuel 1 gives one open
-- answer, the head hole, exhaustively.
#guard
  let r := searchAt (fun n s => first.L n (free s : List.L N.L)) 1
  r.answers.length == 1 && r.flags == .none

/-! ## Step 2c (doc/TASK-2c.md): N1–N3, W4–W6, V1, U12 -/

/-- A colour answer. -/
def colorOf : Color.L → Option Color
  | .red => some .red
  | .green => some .green
  | .blue => some .blue
  | _ => none

/-- N1: `let c := free; guard (isRed c =:= false); c` on the three-constructor `Color.L`. -/
def N1 : Program Color.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let c : Color.L := free s₁
  ensure.L n (unify s₂ (isRed.L n c) .false) c

-- N1: green and blue, exhaustive, from fuel 1 (one narrowing); cut at fuel 0.
#guard (List.range' 1 5).all fun n =>
  let r := searchAt N1 n
  r.answers.map (colorOf ·.value) == [some .green, some .blue] && r.flags == .none
#guard (searchAt N1 0).answers.isEmpty && (searchAt N1 0).flags == Flags.cut

/-- N2: `let p := free; guard (fst p =:= 1); p` on `Pair.L N.L N.L`. -/
def N2 : Program (Pair.L N.L N.L) := fun n s =>
  let (s₁, s₂) := Supply.split s
  let p : Pair.L N.L N.L := free s₁
  ensure.L n (unify s₂ (fst.L n p) (num 1)) p

-- N2: one answer `(1, _)`, exhaustive, from fuel 1 (one-branch narrowing of the pair).
#guard (List.range' 1 5).all fun n =>
  let r := searchAt N2 n
  r.flags == .none && match r.answers with
    | [a] => match a.value with
      | .mk x (.hole _) => x.toNat? == some 1
      | _ => false
    | _ => false

-- N3: P1 `let x := coin; (x, x)` and P3 `(coin, coin)` after G1, as before.
#guard (List.range 6).all fun n =>
  pairs (searchAt P1 n) == some [(0, 0), (1, 1)] &&
  pairs (searchAt P3 n) == some [(0, 0), (0, 1), (1, 0), (1, 1)]

/-! ### W4–W6: well-scoped maps -/

/-- Two root variables. -/
def wx : ID := .prog [7]
/-- Two root variables. -/
def wy : ID := .prog [8]

-- W4: the three ill-scoped maps of the brief are rejected.
#guard !DecisionMap.wellScoped [(.arg 0 wx, .ctor 0 0)]
#guard !DecisionMap.wellScoped [(.arg 0 wx, .ctor 0 0), (wx, .alias wy), (wy, .ctor 1 1),
  (.arg 0 wy, .ctor 1 1), (.arg 0 (.arg 0 wy), .ctor 0 0)]
#guard !DecisionMap.wellScoped [(wx, .alias (.arg 0 wx))]
-- … and so are aliases to the argument of an undecided or nullary variable, out-of-range
-- arguments, and entries below an alias (REVIEW-2B, 5.1).
#guard !DecisionMap.wellScoped [(wx, .alias (.arg 0 wy))]
#guard !DecisionMap.wellScoped [(wy, .ctor 0 0), (wx, .alias (.arg 0 wy))]
#guard !DecisionMap.wellScoped [(wy, .ctor 1 1), (wx, .alias (.arg 1 wy))]
#guard !DecisionMap.wellScoped [(.arg 0 wx, .ctor 0 0), (wx, .alias wy), (wy, .ctor 1 1)]
-- A cycle through an argument edge, and duplicate keys.
#guard !DecisionMap.wellScoped [(.arg 0 wx, .alias wx), (wx, .ctor 1 1)]
#guard !DecisionMap.wellScoped [(wx, .ctor 0 0), (wx, .ctor 1 1)]
-- Legitimate maps: a decided variable with a decided argument, aliases into in-scope
-- arguments, and a merge (`x`, `y` decided, arguments aliased).
#guard DecisionMap.wellScoped [(.arg 0 wx, .ctor 0 0), (wx, .ctor 1 1)]
#guard DecisionMap.wellScoped [(.prog [9], .alias (.arg 0 wx)), (wx, .ctor 1 1)]
#guard DecisionMap.wellScoped [(.arg 0 wx, .alias (.arg 0 wy)), (wy, .ctor 1 1),
  (wx, .ctor 1 1)]

/-- Every answer map of a round is well-scoped. -/
def allScoped {α : Type} (r : Result α) : Bool := r.answers.all (·.map.wellScoped)

-- W5: every answer map of every other test is well-scoped.
#guard (List.range 9).all fun n =>
  [T1, T2, T3, T4, T5a, T5b, T6, X1, X2, X3, X4, U1.prog, U2.prog, U3.prog, U4.prog,
    U7.prog, U9a.prog, U9b.prog, L1, L2, L3].all fun P => allScoped (searchAt P n)
#guard (List.range 6).all fun n =>
  allScoped (searchAt T7 n) && allScoped (searchAt X5 n) && allScoped (searchAt X6 n) &&
  allScoped (searchAt U5.prog n) && allScoped (searchAt U6.prog n) &&
  allScoped (searchAt U8.prog n) && allScoped (searchAt P1 n) && allScoped (searchAt P2 n) &&
  allScoped (searchAt P3 n) && allScoped (searchAt N1 n) && allScoped (searchAt N2 n)
#guard [0, 1, 2, 4].all fun n => perms3.all fun p =>
  allScoped (searchAt (U1.prog p) n) && allScoped (searchAt (U2.prog p) n) &&
  allScoped (searchAt (U5.prog p) n) && allScoped (searchAt (U6.prog p) n)

-- W6: the counterexample to `UnifySpec`. `[(arg 0 x, ctor 0 0)]` is not well-scoped, and
-- binding `x` to 2 on it fails. The bindings themselves are parent-first, hence
-- well-scoped by G9 (the earlier binding decides `x`): it is the map that is ill-scoped.
#guard
  let D : DecisionMap := [(.arg 0 wx, .ctor 0 0)]
  match Reference.bindsOf (.hole wx) (num 2) with
  | some bs => D.addBinds bs == none && !D.wellScoped && D.bindsWSB [] bs
  | none => false

/-! ### V1: `eval` agrees with `sem` on valuations satisfying the answer maps -/

/-- A valuation built from a map: each ID gets the term its canonical ID is decided to,
with argument terms built the same way, and the nullary constructor `fill` where nothing
is decided. Coherent on well-scoped maps. -/
def buildF (D : DecisionMap) (fill : Nat) : Nat → ID → GTerm
  | 0, _ => .app fill []
  | f + 1, i =>
    let c := D.canon i
    match D.lookup c with
    | some (.ctor k a) => .app k ((List.range a).map fun t => buildF D fill f (.arg t c))
    | _ => .app fill []

/-- The valuation of `buildF`. -/
def valOf (D : DecisionMap) (fill : Nat) : Valuation := buildF D fill (D.length + 2)

/-- V1 on one round: for every reported `(a, D)` and the valuations with fill 0 and 1,
`σ ⊨ D` and `sem σ (P n s₀) = sem σ a`; with fill 0 the instance exists. -/
def agreesAt {α β : Type} [Normalize α] [Semantics α β] [DecidableEq β] (P : Program α)
    (n : Nat) : Bool :=
  (searchAt P n).answers.all fun a =>
    [0, 1].all (fun fill =>
      let σ := valOf a.map fill
      satB σ a.map &&
        decide (Semantics.sem σ (P n Supply.root) = Semantics.sem σ a.value)) &&
    match Semantics.sem (valOf a.map 0) a.value with
    | .value _ => true
    | _ => false

#guard (List.range 7).all fun n =>
  [T1, T2, T3, T4, U1.prog, U2.prog, U3.prog, U4.prog, U7.prog, U9a.prog, U9b.prog].all
    fun P => agreesAt P n
#guard (List.range 5).all fun n =>
  agreesAt U5.prog n && agreesAt U6.prog n && agreesAt U8.prog n && agreesAt T7 n &&
  agreesAt N1 n && agreesAt N2 n && agreesAt X6 n
-- The non-vacuity of V1: T4 at fuel 5 reports `2`, and under its map `sem` gives 2.
#guard (searchAt T4 5).answers.all fun a =>
  N.L.sem (valOf a.map 0) (T4 5 Supply.root) == .value 2

/-! ### U12: ill-scoped binding sequences are negative cases -/

/-- Ill-scoped binding sequences: an argument bound before (or without) its parent, an
alias into an undecided variable's argument, and the step 2b counterexamples. -/
def illScoped : List Binds :=
  let xs := [100, 101, 102].map fun p => ID.prog [p]
  (xs.flatMap fun x => xs.flatMap fun y =>
    [[(.arg 0 x, .ctor 0 0)],
     [(.arg 0 x, .ctor 0 0), (x, .ctor 1 1)],
     [(.arg 0 x, .ctor 1 1), (x, .alias y)],
     [(x, .alias (.arg 0 y))],
     [(y, .ctor 0 0), (x, .alias (.arg 0 y))],
     [(x, .ctor 1 1), (.arg 1 x, .ctor 0 0)]]) ++
  [Reference.illScopedBinds, [(wx, .alias (.arg 0 wx))]]

-- U12: `bindsWSB` flags every ill-scoped sequence (so the reference comparison, which
-- assumes scoped input, is not run on them) …
#guard illScoped.length == 56
#guard illScoped.all fun bs => !DecisionMap.bindsWSB [] [] bs
-- … where `addBinds` accepts one and its result is ill-scoped, `wellScoped` flags that
-- too, except when a later binding happens to decide the parent first used (as in
-- `arg 0 x ↦ 0; x ↦ succ _`), which leaves a legitimate map.
#guard illScoped.all fun bs => match DecisionMap.addBinds [] bs with
  | some D => !D.wellScoped || (bs.length == 2 && bs.any (·.2 == .ctor 1 1))
  | none => true
/-! ## Step 2d (doc/TASK-2d.md): B1–B4

The binding-list test of H1 (`DecisionMap.bindingTest`) runs a list one binding at a
time and tells an ill-scoped binding from an inconsistent one. It replaces step 2c's
comparison of success patterns (`stepsScoped`, REVIEW-2C-3X 2.4). -/

/-- Whether a test result is `illScoped` at position `n`. -/
def isIllAt (n : Nat) : DecisionMap.BindingTestResult → Bool
  | .illScoped m => m == n
  | _ => false

/-- Whether a test result is `inconsistent` at position `n`. -/
def isBadAt (n : Nat) : DecisionMap.BindingTestResult → Bool
  | .inconsistent m => m == n
  | _ => false

/-- Whether a test result is `illScoped` anywhere. -/
def isIll : DecisionMap.BindingTestResult → Bool
  | .illScoped _ => true
  | _ => false

/-- The map of a successful test. -/
def successMap? : DecisionMap.BindingTestResult → Option DecisionMap
  | .success D => some D
  | _ => none

/-- The outcomes of a sequence of plain unifications, in order, each tested with H1 on the
map the earlier ones built: `none` if one was ill-scoped, otherwise how many were tested
and whether the sequence ended in an inconsistency (or a failure found by `=:=` itself). -/
def testEqns (us : List Bool.L) : Option (Nat × Bool) :=
  go [] 0 us
where
  go (D : DecisionMap) (n : Nat) : List Bool.L → Option (Nat × Bool)
    | [] => some (n, false)
    | u :: us => match bindsOf u with
      | none => some (n + 1, true)
      | some bs => match D.bindingTest bs with
        | .illScoped _ => none
        | .inconsistent _ => some (n + 1, true)
        | .success D' => go D' (n + 1) us

-- B1: H1 never reports `illScoped` on the U11 families: single equations up to size 4 …
#guard (eqnsN 4).all fun e => (testEqns [e.real]).isSome
#guard (eqnsL 4).all fun e => (testEqns [e.real]).isSome
-- … pairs of `N.L` equations up to size 3, and the sampled triples.
#guard (eqnsN 3).all fun e₁ => (eqnsN 3).all fun e₂ => (testEqns [e₁.real, e₂.real]).isSome
#guard (sample pool 4000).all fun es => (testEqns (es.map (·.real))).isSome
-- Non-vacuity: among the triples, some end inconsistent (the unsatisfiable ones) and some
-- succeed throughout.
#guard (sample pool 4000).any fun es => testEqns (es.map (·.real)) == some (3, false)
#guard (sample pool 4000).any fun es => match testEqns (es.map (·.real)) with
  | some (_, true) => true
  | _ => false
-- Non-vacuity of the inconsistent branch of H1 itself, not only `=:=`'s own failure:
-- `x =:= 1` then `x =:= 2`.
#guard
  let x : ID := .prog [100]
  match bindsOf (unify [99] (.hole x : N.L) (num 1)), bindsOf (unify [99] (.hole x : N.L) (num 2)) with
  | some b₁, some b₂ => match DecisionMap.bindingTest [] b₁ with
    | .success D => isBadAt 1 (D.bindingTest b₂)
    | _ => false
  | _, _ => false

/-- U12's ill-scoped sequences with the position of their first ill-scoped binding. -/
def illScopedAt : List (Binds × Nat) :=
  let xs := [100, 101, 102].map fun p => ID.prog [p]
  (xs.flatMap fun x => xs.flatMap fun y =>
    [([(.arg 0 x, .ctor 0 0)], 0),
     ([(.arg 0 x, .ctor 0 0), (x, .ctor 1 1)], 0),
     ([(.arg 0 x, .ctor 1 1), (x, .alias y)], 0),
     ([(x, .alias (.arg 0 y))], 0),
     ([(y, .ctor 0 0), (x, .alias (.arg 0 y))], 1),
     ([(x, .ctor 1 1), (.arg 1 x, .ctor 0 0)], 1)]) ++
  [(Reference.illScopedBinds, 0), ([(wx, .alias (.arg 0 wx))], 0)]

-- B2: the three ill-scoped maps of W4, read as binding sequences, …
#guard isIllAt 0 (DecisionMap.bindingTest [] [(.arg 0 wx, .ctor 0 0)])
#guard isIllAt 0 (DecisionMap.bindingTest [] Reference.illScopedBinds)
#guard isIllAt 0 (DecisionMap.bindingTest [] [(wx, .alias (.arg 0 wx))])
-- … and read newest first, as the map lists them, the second fails at its first entry too.
#guard isIllAt 0 (DecisionMap.bindingTest [] Reference.illScopedBinds.reverse)
-- … and U12's negative cases, at the right position.
#guard illScopedAt.map (·.1) == illScoped
#guard illScopedAt.all fun (bs, n) => isIllAt n (DecisionMap.bindingTest [] bs)

-- B3: an inconsistent but well-scoped list: `x := 0` then `x := 1`.
#guard isBadAt 1 (DecisionMap.bindingTest [] [(wx, .ctor 0 0), (wx, .ctor 1 1)])
-- and its mirror on a decided argument: `x := succ _`, `arg 0 x := 0`, `arg 0 x := succ _`.
#guard isBadAt 2 (DecisionMap.bindingTest []
  [(wx, .ctor 1 1), (.arg 0 wx, .ctor 0 0), (.arg 0 wx, .ctor 1 1)])

/-- `x := 2` and `y := 3`, as bindings, then `x := y`: the merge fails at depth 2. -/
def mergeFail : Binds :=
  [(wx, .ctor 1 1), (.arg 0 wx, .ctor 1 1), (.arg 0 (.arg 0 wx), .ctor 0 0),
   (wy, .ctor 1 1), (.arg 0 wy, .ctor 1 1), (.arg 0 (.arg 0 wy), .ctor 1 1),
   (wx, .alias wy)]

/-- `x := succ (succ _a)`, `y := succ (succ _b)`, then `x := y`: the merge succeeds and
aliases the nested holes `_a` and `_b`. -/
def mergeNested : Binds :=
  [(wx, .ctor 1 1), (.arg 0 wx, .ctor 1 1), (wy, .ctor 1 1), (.arg 0 wy, .ctor 1 1),
   (wx, .alias wy)]

/-- Lists: `x := succ _ :: _`, `y := _ :: (_ :: _)`, then `x := y`. The merge aliases the
undecided head of `y` to the decided head of `x`, and the undecided tail of `x` to the
decided tail of `y`. -/
def mergeList : Binds :=
  [(wx, .ctor 1 2), (.arg 0 wx, .ctor 1 1), (wy, .ctor 1 2), (.arg 1 wy, .ctor 1 2),
   (wx, .alias wy)]

/-- The oracle for a successful merge: the map is well-scoped, and the valuations built
from it (fill 0 and 1) satisfy every binding. -/
def mergeOracle (bs : Binds) (D : DecisionMap) : Bool :=
  D.wellScoped && [0, 1].all fun fill => satB (valOf D fill) bs

-- B4: the failing merge is inconsistent at the alias (position 6), not ill-scoped …
#guard isBadAt 6 (DecisionMap.bindingTest [] mergeFail)
-- … and no valuation in the oracle's family satisfies it: the first six bindings are
-- satisfiable, the alias is not.
#guard match DecisionMap.bindingTest [] (mergeFail.take 6) with
  | .success D => mergeOracle (mergeFail.take 6) D &&
      [0, 1].all fun fill => !satB (valOf D fill) mergeFail
  | _ => false
-- The nested merge succeeds, aliases `_a` and `_b`, and satisfies the oracle.
#guard match DecisionMap.bindingTest [] mergeNested with
  | .success D => mergeOracle mergeNested D &&
      D.canon (.arg 0 (.arg 0 wx)) == D.canon (.arg 0 (.arg 0 wy)) &&
      (D.canon (.arg 0 (.arg 0 wx)) != .arg 0 (.arg 0 wx) ||
       D.canon (.arg 0 (.arg 0 wy)) != .arg 0 (.arg 0 wy))
  | _ => false
-- After the nested merge, `x` and `y` resolve to the same open term `S(S(_))`.
#guard match DecisionMap.bindingTest [] mergeNested with
  | .success D => match N.L.probe D (.hole wx), N.L.probe D (.hole wy) with
    | .value (.succ (.succ (.hole a))), .value (.succ (.succ (.hole b))) => a == b
    | _, _ => false
  | _ => false
-- The list merge succeeds in both directions of aliasing argument holes.
#guard match DecisionMap.bindingTest [] mergeList with
  | .success D => mergeOracle mergeList D &&
      D.canon (.arg 0 wx) == D.canon (.arg 0 wy) && D.canon (.arg 1 wx) == D.canon (.arg 1 wy) &&
      D.lookup (D.canon (.arg 0 wy)) == some (.ctor 1 1) &&
      D.lookup (D.canon (.arg 1 wx)) == some (.ctor 1 2)
  | _ => false
-- A merge whose second argument pair conflicts after the first succeeded: pairs
-- `x := (0, 0)`, `y := (_, 1)`, then `x := y`.
#guard isBadAt 5 (DecisionMap.bindingTest []
  [(wx, .ctor 0 2), (.arg 0 wx, .ctor 0 0), (.arg 1 wx, .ctor 0 0), (wy, .ctor 0 2),
   (.arg 1 wy, .ctor 1 1), (wx, .alias wy)])


/-! ## R1: differential tests of H1 against the valuation oracle (H6)

A deterministic generator (a linear congruential sequence, no randomness at build time)
draws binding lists over three `N.L` variables and their argument holes up to depth 2.
Lists that H1 runs successfully from the empty map give the base maps `D`, which are
checked to be well-scoped. Each case is a base map and a second list `bs`; H1 runs `bs`
on `D`. The oracle is the family of coherent valuations that give the three variables
the numerals 0–3 (64 valuations), plus the valuations built from the maps of the case
(`valOf`), which satisfy them when they are well-scoped (U3):

* `success D'`: for each valuation, `σ ⊨ D'` exactly when `σ ⊨ D` and `σ ⊨ bs`, and some
  valuation of the family satisfies `D'` (a witness, so no case passes vacuously);
* `inconsistent p`: no valuation of the family satisfies `D` and the first `p + 1`
  bindings;
* `illScoped p`: no oracle; such cases are counted, not checked.

The numeral valuations alone missed the witness in 38 of the cases (terms of depth up to
5, after aliasing); the map-built valuations supply it. -/

/-- The three variables of R1. -/
def rVars : List ID := [.prog [200], .prog [201], .prog [202]]

/-- The IDs bindings may name: the variables and their argument holes to depth 2. -/
def rPool : Array ID :=
  (rVars.flatMap fun x => [x, .arg 0 x, .arg 0 (.arg 0 x)]).toArray

/-- A numeral as a ground term. -/
def gnum : Nat → GTerm
  | 0 => .app 0 []
  | k + 1 => .app 1 [gnum k]

/-- The valuation giving the variables the numerals `vs`, extended coherently. -/
def rVal (vs : List Nat) : Valuation
  | .prog p => match rVars.idxOf? (.prog p) with
    | some k => gnum (vs.getD k 0)
    | none => .app 0 []
  | .arg t i => match rVal vs i with
    | .app _ (g :: _) => if t = 0 then g else .app 0 []
    | _ => .app 0 []

/-- The oracle's family: all `vs` with values 0–3. -/
def rFamily : List Valuation :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b => (List.range 4).map fun c =>
    rVal [a, b, c]

-- The family is coherent: every argument of a valuation's term is the valuation at the
-- argument hole (checked on the pool).
#guard rFamily.all fun σ => rPool.all fun i =>
  (List.range (σ i).arity).all fun t => (σ i).args[t]? == some (σ (.arg t i))

/-- The bindings that decide every ancestor of `i` as `succ`, root first. -/
def parentsFirst : ID → Binds
  | .prog _ => []
  | .arg _ p => parentsFirst p ++ [(p, .ctor 1 1)]

/-- The next generated binding list, of 1 to 3 drawn bindings, and the next seed. Three
times in four a drawn binding is preceded by bindings that decide its ancestors (and its
alias target's), so most lists are well-scoped; the rest test `illScoped`. -/
def rBinds (seed : Nat) : Binds × Nat :=
  let x₀ := lcg seed
  let len := (x₀ / 65536) % 3 + 1
  (List.range len).foldl (fun (acc : Binds × Nat) _ =>
    let x₁ := lcg acc.2
    let x₂ := lcg x₁
    let x₃ := lcg x₂
    let x₄ := lcg x₃
    let i := rPool[(x₁ / 65536) % rPool.size]!
    let j := rPool[(x₃ / 65536) % rPool.size]!
    let d : Decision := match (x₂ / 65536) % 4 with
      | 0 => .ctor 0 0
      | 1 => .ctor 1 1
      | _ => .alias j
    let pre : Binds := if (x₄ / 65536) % 4 == 0 then [] else
      parentsFirst i ++ (match d with
        | .alias j => parentsFirst j
        | .ctor _ _ => [])
    (acc.1 ++ pre ++ [(i, d)], x₄)) ([], x₀)

/-- `count` generated binding lists. -/
def rLists (seed count : Nat) : List Binds :=
  ((List.range count).foldl (fun (acc : List Binds × Nat) _ =>
    let (bs, s) := rBinds acc.2
    (bs :: acc.1, s)) ([], seed)).1

/-- Base maps: the generated lists H1 runs successfully from the empty map. -/
def rBases : List DecisionMap :=
  [] :: (rLists 7 200).filterMap fun bs => successMap? (DecisionMap.bindingTest [] bs)

/-- The oracle's family for a case: the 64 numeral valuations, plus the valuations built
from the maps involved (`valOf`, fill 0 and 1), which satisfy them. -/
def rFamilyFor (Ds : List DecisionMap) : List Valuation :=
  rFamily ++ Ds.flatMap fun D => [valOf D 0, valOf D 1]

/-- The verdict of one case: `some true` if it agrees with the oracle, `some false` if
not, `none` if it is ill-scoped. -/
def rCase (D : DecisionMap) (bs : Binds) : Option Bool :=
  match D.bindingTest bs with
  | .illScoped _ => none
  | .success D' =>
    let fam := rFamilyFor [D, D']
    some (fam.all (fun σ => satB σ D' == (satB σ D && satB σ bs)) &&
      fam.any (fun σ => satB σ D'))
  | .inconsistent p =>
    some ((rFamilyFor [D]).all fun σ => !(satB σ D && satB σ (bs.take (p + 1))))

/-- The cases: every base map with each of `count` generated lists. -/
def rCases (count : Nat) : List (DecisionMap × Binds) :=
  rBases.flatMap fun D => (rLists (D.length + 11) count).map fun bs => (D, bs)

-- The base maps are well-scoped, and there are enough of them.
#guard rBases.all DecisionMap.wellScoped
#guard rBases.length ≥ 80
-- R1: every well-scoped case agrees with the oracle …
#guard (rCases 12).all fun (D, bs) => (rCase D bs).getD true
-- … and there are a few hundred of them, with both successes and inconsistencies.
#guard ((rCases 12).filter fun (D, bs) => (rCase D bs).isSome).length ≥ 800
#guard (rCases 12).any fun (D, bs) => match D.bindingTest bs with
  | .inconsistent _ => true
  | _ => false
#guard (rCases 12).any fun (D, bs) => match D.bindingTest bs with
  | .success D' => D'.length > D.length + 1
  | _ => false

end KicsLean.Tests
