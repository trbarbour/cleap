import KicsLean.Search

/-!
# KicsLean.Tests: regression tests T1–T8 (doc/TASK.md)

Every test is a `#guard`, so `lake build` fails if one breaks. T1–T4 are the design's
regression tests (prototype plan, step 2); T5–T7 cover the step 1 functions; T8 checks
once-only reporting across rounds (D23). Extra tests (X*) cover aliasing, the missing
occurs check, `Bool.L` unification and `append`.
-/

namespace KicsLean.Tests

open KicsLean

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
  ensure.L n (N.L.unify s₂ (add.L n x x) (N.L.ofNat 4)) x

/-- T5a: `half coin`. -/
def T5a : Program N.L := fun n s => half.L n (coin s)

/-- T5b: `let x := free; guard (half x =:= 1); x`. -/
def T5b : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (N.L.unify s₂ (half.L n x) (N.L.ofNat 1)) x

/-- T6: `let x := free; let y := free; guard (isZeroSum x y =:= true); x`. -/
def T6 : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s₃) := Supply.split s'
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (Bool.L.unify s₃ (isZeroSum.L n x y) .true) x

/-- T7: `not (choice i true false)`, written with `choice` directly. -/
def T7 : Program Bool.L := fun n s =>
  not.L n (.choice s.id (fun _ => .true) (fun _ => .false))

/-! ## Helpers -/

/-- The answers of a round as sorted naturals; `none` if one is not ground. -/
def nats (as : List (Answer N.L)) : Option (List Nat) :=
  (as.mapM (fun (a : Answer N.L) => a.value.toNat?)).map (·.mergeSort)

/-- The answers of a round as sorted booleans (`false` first). -/
def bools (as : List (Answer Bool.L)) : Option (List Bool) :=
  (as.mapM (fun (a : Answer Bool.L) => a.value.toBool?)).map (·.mergeSort (fun a b => !a || b))

/-- `searchAt P n` gives exactly `expected` (as a multiset) and flag `flag`. -/
def roundIs (P : Program N.L) (n : Nat) (expected : List Nat) (flag : Flag) : Bool :=
  let r := searchAt P n
  nats r.answers == some expected && r.flag == flag

/-! ## T1–T4: the design's regression tests -/

-- T1: `double coin` gives 0, 2, exhaustive, at any fuel (call-time choice, L5).
#guard (List.range 9).all fun n => roundIs T1 n [0, 2] .exhaustive

-- T2: `add coin coin` gives 0, 1, 1, 2, exhaustive, at any fuel.
#guard (List.range 9).all fun n => roundIs T2 n [0, 1, 1, 2] .exhaustive

-- T3: `add free coin` at fuel 3 gives 0, 1, 1, 2, 2, 3 with flag cut.
#guard roundIs T3 3 [0, 1, 1, 2, 2, 3] .cut

-- T4: no answer at fuel 0–2 (cut); 2 with cut at 3–4; 2 exhaustive from 5.
#guard [0, 1, 2].all fun n => roundIs T4 n [] .cut
#guard [3, 4].all fun n => roundIs T4 n [2] .cut
#guard (List.range' 5 12).all fun n => roundIs T4 n [2] .exhaustive

/-! ## T5–T7: the step 1 functions -/

-- T5a: `half coin` gives 0, 0, exhaustive, at any fuel.
#guard (List.range 9).all fun n => roundIs T5a n [0, 0] .exhaustive

-- T5b: `guard (half x =:= 1); x` gives 2, 3, exhaustive from fuel 4.
-- Below: nothing (cut) at fuel 0–2, only 2 (cut) at fuel 3.
#guard [0, 1, 2].all fun n => roundIs T5b n [] .cut
#guard roundIs T5b 3 [2] .cut
#guard (List.range' 4 12).all fun n => roundIs T5b n [2, 3] .exhaustive

-- T6: `guard (isZeroSum x y =:= true); x` gives 0, exhaustive from fuel 1; cut at 0.
#guard roundIs T6 0 [] .cut
#guard (List.range' 1 12).all fun n => roundIs T6 n [0] .exhaustive

-- T7: `not (choice i true false)` gives false, true, exhaustive, at any fuel.
#guard (List.range 9).all fun n =>
  let r := searchAt T7 n
  bools r.answers == some [false, true] && r.flag == .exhaustive

/-! ## T8: rounds report each answer once (B13, D23) -/

-- `search 8` on T3 runs rounds 1, 2, 4, 8 …
#guard ((search T3 8).perRound.map (·.1)) == [1, 2, 4, 8]

-- … reports exactly the answers of `searchAt 8`, each decision path once, flag cut.
#guard
  let s := search T3 8
  let r := searchAt T3 8
  s.answers.length == r.answers.length &&
  r.answers.all (fun a => (s.answers.filter (fun b => a.map.sameAs b.map)).length == 1) &&
  nats s.answers == nats r.answers && s.flag == .cut

/-! ## Extra tests -/

/-- X1: `let x, y := free; guard (x =:= y); guard (y =:= 1); x` (aliasing, D10). -/
def X1 : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s'') := Supply.split s'
  let (s₃, s₄) := Supply.split s''
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (N.L.unify s₃ x y) (ensure.L n (N.L.unify s₄ y (N.L.ofNat 1)) x)

-- X1: the alias carries the binding of `y` to `x`, including the argument hole of `y`.
#guard roundIs X1 2 [1] .exhaustive

/-- X2: like X1, but `x` is bound after the alias: `x =:= y; x =:= 1; y`. -/
def X2 : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s'') := Supply.split s'
  let (s₃, s₄) := Supply.split s''
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (N.L.unify s₃ x y) (ensure.L n (N.L.unify s₄ x (N.L.ofNat 1)) y)

#guard roundIs X2 2 [1] .exhaustive

/-- X3: `let x := free; guard (x =:= succ x); x`, which needs an occurs check. -/
def X3 : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (N.L.unify s₂ x (.succ x)) x

-- X3: without an occurs check the binding is cyclic; resolving it fails, so no answer.
#guard roundIs X3 2 [] .exhaustive

/-- X4: an open answer: `free` alone is reported as its hole `_p` (B12). -/
def X4 : Program N.L := fun _ s => free s

#guard
  let r := searchAt X4 3
  r.answers.map (·.value.render) == ["_"] && r.flag == .exhaustive

/-- X5: `Bool.L` unification: `let b := free; guard (not b =:= true); b`. -/
def X5 : Program Bool.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let b : Bool.L := free s₁
  ensure.L n (Bool.L.unify s₂ (not.L n b) .true) b

#guard
  let r := searchAt X5 1
  bools r.answers == some [false] && r.flag == .exhaustive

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
  r.answers.length == 2 && r.flag == .exhaustive &&
  (r.answers.map (fun a => match a.value with
    | .cons h (.cons _ (.hole _)) => h.toNat?
    | _ => none)) == [some 0, some 1]

-- Lifted definitions reduce in the kernel (they are structural, D3): `rfl` proofs.
example : add.L 3 (N.L.ofNat 2) (N.L.ofNat 1) = N.L.ofNat 3 := rfl
example : half.L 4 (N.L.ofNat 5) = N.L.ofNat 2 := rfl
example : not.L 0 .true = .false := rfl
example : isZeroSum.L 1 .zero .zero = .true := rfl

end KicsLean.Tests
