import Cleap.Tests.OpenAnswer
import Cleap.Tests.ExactStore
import KicsLean.BranchPar
import KicsLean.BranchRounds

/-!
# Tests of the `atom!` surface (step C3d, part 1)

`atom!(lhs rel rhs)` in `@[logic]` code, lifted to `KicsLean.linAtom` and run through `toRef`
by the pruned search `searchP` with `combSolver` (credit 40, slice 5). Each row shows, per
candidate, the atom log and the witness model; then exhaustive, refused keys and nodes. The
exact answers are checked against the joint meaning `semA` on a grid of valuations
(`sems`, `semsC`).

The validation cases of Fable's design review (slice C3.4 of `doc/REVIEW-55-61.md`):

* **Shared operand**: both atoms of `between` name the same ID; the answers are exactly 1 and 2.
  A shared atom (`let c := atom!(…); c &> c &> x`) is posted once.
* **Repeated coefficient**: `x + x` keeps two terms in the payload; answers exactly 0 and 1;
  `2 * x + 3 * x` too.
* **Nonstandard comparison instance**: with a reversed `LE N` in scope, `atom!(x ≤ 2)` lifts to
  the same term (`rev_same`); a plain `decide (x ≤ 0)` in logic code is not an atom and is
  refused (pinned message).
* **Invalid type code**: an operand of type `Bool` is refused at compile time; a non-numeral
  coefficient is refused by the macro (pinned messages).
* **Private child**: (a) the predecessor bound by a `match` is the child ID `arg 0 x`, under the
  successor decision; answers exactly 2. (b) `atom!(x = 2 * y)` keeps `y` in the log; the
  answers are exactly the evens. (c) A hand-built atom on the child of a root decided `zero`
  is refused.
* **Astra's two branches**: `(atom!(x ≤ 0) &> x) <|> (atom!(x = 1) &> succ (succ x))` answers
  exactly 0 and 3; the crossed values 1 and 2 are rejected; the same under `searchPStages`
  and `parP`.
* `>` and `≥` normalise to `≤` with the sides swapped (`gt`).
-/

namespace Cleap.Tests.AtomSurface

-- The rows need a larger instance search for their decidable equality.
set_option synthInstance.maxSize 512

open Cleap.Tests
open KicsLean (searchP Valuation GTerm LinAtom LinRel ID)
open Cleap.Tests.ExactStore (natCtx combSolver)

/-! ## Reading results -/

/-- The ground term of a number. -/
def gn : Nat → GTerm
  | 0 => .app 0 []
  | n + 1 => .app 1 [gn n]

/-- A coherent valuation from its values at the roots. -/
def val (r : List Nat → GTerm) : ID → GTerm
  | .prog p => r p
  | .arg t i => ((val r i).args[t]?).getD (gn 0)

/-- `x` (path `[0]`) is `n`, `y` (path `[1]`) is `m`. -/
def σ2 (n m : Nat) : Valuation :=
  val fun p => if p = [0] then gn n else if p = [1] then gn m else gn 0

/-- `x` is `n`; every other root, a program choice among them, picks branch `c`. -/
def σc (n c : Nat) : Valuation := val fun p => if p = [0] then gn n else .app c []

/-- What a round shows. -/
def run (t : KicsLean.N.L) : List (KicsLean.AtomLog × List Int) × Bool × List KicsLean.Refusal × Nat :=
  let r := searchP natCtx combSolver 40 5 t 30
  (r.candidates.map fun c => (c.answer.branch.log, match c.label with
      | .witnessed m => m
      | .unresolved => []),
    r.exhaustive, r.refused, r.nodes)

/-- The pairs `(x, y)` below `b` for which the program gives `x`. -/
def sems (t : KicsLean.N.L) (b : Nat) : List (Nat × Nat) :=
  (List.range b).flatMap fun n => (List.range b).filterMap fun m =>
    if KicsLean.N.L.semA (σ2 n m) t = .value n then some (n, m) else none

/-- The values the program gives for `x` below `b` and the two program branches. -/
def semsC (t : KicsLean.N.L) (b : Nat) : List (Nat × Nat × Nat) :=
  (List.range b).flatMap fun n => (List.range 2).filterMap fun c =>
    match KicsLean.N.L.semA (σc n c) t with
    | .value v => some (n, c, v)
    | _ => none

/-- The IDs of `x` and `y` and the first guard sites. -/
abbrev x0 : ID := .prog [0]
abbrev y0 : ID := .prog [1]

/-! ## Shared operand -/

@[logic] def between : N :=
  let x : N := free
  atom!(x ≤ 2) &> atom!(1 ≤ x) &> x

theorem between_row : run (between.L 3 .root).toRef =
    ([([(.prog [2], ⟨[(x0, -1)], 1, .le⟩), (.prog [1], ⟨[(x0, 1)], -2, .le⟩)], [1])],
      true, [], 3) := by
  decide +kernel

theorem between_exact : sems (between.L 3 .root).toRef 6 =
    [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5)] := by
  decide +kernel

/-- A shared atom: guarded twice, posted once. -/
@[logic] def sharedAtom : N :=
  let x : N := free
  let c := atom!(x ≤ 1)
  c &> c &> x

theorem shared_row : run (sharedAtom.L 3 .root).toRef =
    ([([(.prog [1], ⟨[(x0, 1)], -1, .le⟩)], [0])], true, [], 2) := by
  decide +kernel

/-! ## Repeated coefficient -/

@[logic] def rep1 : N := let x : N := free; atom!(x + x ≤ 2) &> x
@[logic] def rep2 : N := let x : N := free; atom!(2 * x + 3 * x ≤ 5) &> x

theorem rep1_row : run (rep1.L 3 .root).toRef =
    ([([(.prog [1], ⟨[(x0, 1), (x0, 1)], -2, .le⟩)], [0])], true, [], 2) := by
  decide +kernel

theorem rep1_exact : ((sems (rep1.L 3 .root).toRef 6).map (·.1)).eraseDups = [0, 1] := by
  decide +kernel

theorem rep2_row : run (rep2.L 3 .root).toRef =
    ([([(.prog [1], ⟨[(x0, 2), (x0, 3)], -5, .le⟩)], [0])], true, [], 2) := by
  decide +kernel

theorem rep2_exact : ((sems (rep2.L 3 .root).toRef 6).map (·.1)).eraseDups = [0, 1] := by
  decide +kernel

/-! ## Nonstandard comparison instance -/

/-- A reversed order on `N`. -/
def revLE : LE N := ⟨fun a b => b = a⟩

section Reversed

attribute [local instance] revLE

/-- `atom!` reads `≤` as a token: the reversed instance changes nothing. -/
@[logic] def withRev : N :=
  let x : N := free
  atom!(x ≤ 2) &> atom!(1 ≤ x) &> x

theorem rev_same : (withRev.L 3 .root).toRef = (between.L 3 .root).toRef := rfl

instance : DecidableRel (fun a b : N => @LE.le N revLE a b) := fun a b => by
  unfold LE.le revLE; exact inferInstanceAs (Decidable (b = a))

-- A plain comparison is not an atom: it is refused.
/--
error: logic: `Decidable.decide` is called rigidly (tier 2), but it has an explicit type argument
-/
#guard_msgs (whitespace := lax) in
@[logic] def plainLe : N := let x : N := free; (decide (x ≤ N.zero)) &> x

end Reversed

/-! ## Invalid type code and coefficient -/

/-- error: logic: `atom!` operand at type `Bool` needs a Peano-shaped type connected to the runtime -/
#guard_msgs (whitespace := lax) in
@[logic] def badType : N := let b : Bool := free; atom!(b ≤ 1) &> N.zero

/-- error: atom!: a coefficient must be a numeral -/
#guard_msgs (whitespace := lax) in
@[logic] def badCoef : N := let x : N := free; atom!(x * x ≤ 1) &> x

/-! ## Private child -/

/-- (a) The predecessor bound by a `match`. -/
@[logic] def predAtom : N :=
  let x : N := free
  let p : N := match x with
    | .succ p => p
    | .zero => .zero
  atom!(p = 1) &> x

theorem pred_row : run (predAtom.L 3 .root).toRef =
    ([([(.prog [1], ⟨[(.arg 0 x0, 1)], -1, .eq⟩)], [1])], true, [], 4) := by
  decide +kernel

theorem pred_exact : ((sems (predAtom.L 3 .root).toRef 6).map (·.1)).eraseDups = [2] := by
  decide +kernel

/-- (b) A private unknown kept in the log. -/
@[logic] def evens : N := let x : N := free; let y : N := free; atom!(x = 2 * y) &> x

theorem evens_row : run (evens.L 3 .root).toRef =
    ([([(.prog [2], ⟨[(x0, 1), (y0, -2)], 0, .eq⟩)], [0, 0])], true, [], 2) := by
  decide +kernel

theorem evens_exact : sems (evens.L 3 .root).toRef 7 = [(0, 0), (2, 1), (4, 2), (6, 3)] := by
  decide +kernel

/-- (c) An atom on the child of a root decided `zero`: the child is not live, so the atom is
refused. -/
def deadChild : KicsLean.N.L :=
  .guard (.prog [5]) (.bind [(x0, .ctor 0 0)])
    (.guard (.prog [6]) (.atom ⟨[(.arg 0 x0, 1)], -1, .eq⟩) (.hole x0))

theorem dead_row : run deadChild = ([], false, [⟨.prog [6], .deadField⟩], 2) := by
  decide +kernel

/-! ## Astra's two branches -/

@[logic] def twoGuards : N :=
  let x : N := free
  (atom!(x ≤ 0) &> x) <|> (atom!(x = 1) &> N.succ (N.succ x))

theorem two_row : run (twoGuards.L 3 .root).toRef =
    ([([(.prog [1], ⟨[(x0, 1)], 0, .le⟩)], [0]), ([(.prog [2], ⟨[(x0, 1)], -1, .eq⟩)], [1])],
      true, [], 5) := by
  decide +kernel

/-- Exactly 0 (branch 0, `x = 0`) and 3 (branch 1, `x = 1`); never 1 or 2. -/
theorem two_exact : semsC (twoGuards.L 3 .root).toRef 6 = [(0, 0, 0), (1, 1, 3)] := by
  decide +kernel

theorem two_rounds :
    let r := KicsLean.searchPStages natCtx combSolver 5 true (fun n s => (twoGuards.L n s).toRef)
      (KicsLean.fairPStages 5 10 3) KicsLean.PRounds.start
    (r.last.candidates.map fun c => c.label, r.last.exhaustive) =
      ([.witnessed [0], .witnessed [1]], true) := by
  decide +kernel

theorem two_par :
    let r := KicsLean.parP natCtx combSolver 5 40 (twoGuards.L 3 .root).toRef 1 30 .reversed
    (r.candidates.map (fun c => match c.label with | .witnessed m => m | .unresolved => []),
      r.exhaustive) = ([[0], [1]], true) := by
  decide +kernel

/-! ## Atoms over parameters (Codex on PR 72)

A helper whose only ID-demanding operation is an atom gets a supply (`bounded`), and atoms over
parameters get generated monotonicity and goodness evidence (`linAtom_le`, `linAtom_sw`), so a
query calling them is evidenced too (`useBounded.R`, `useBounded.good`). -/

@[logic] def bounded (x : N) : Bool := atom!(x ≤ 2)
@[logic] def check (x : N) : Bool := atom!(x ≤ 2) <|> false
@[logic] def twoOps (x y : N) : Bool := atom!(x + 2 * y ≤ 4) <|> atom!(x = y)
@[logic] def useBounded : N := let x : N := free; bounded x &> x

/-- info: Cleap.Tests.AtomSurface.bounded.L is monotone: Cleap.Tests.AtomSurface.bounded.L.mono -/
#guard_msgs in #logic_evidence bounded.L
/-- info: Cleap.Tests.AtomSurface.check.L is monotone: Cleap.Tests.AtomSurface.check.L.mono -/
#guard_msgs in #logic_evidence check.L
/-- info: Cleap.Tests.AtomSurface.twoOps.L is monotone: Cleap.Tests.AtomSurface.twoOps.L.mono -/
#guard_msgs in #logic_evidence twoOps.L
/-- info: Cleap.Tests.AtomSurface.useBounded.L is monotone: Cleap.Tests.AtomSurface.useBounded.L.mono -/
#guard_msgs in #logic_evidence useBounded.L

example : ∀ (lvl : Nat) (s : KicsLean.Supply) (x y : N.L) (Γ : KicsLean.Scope),
    KicsLean.GoodS Γ x → KicsLean.GoodS Γ y → KicsLean.GoodS Γ (twoOps.L lvl s x y) :=
  twoOps.L.good
example : KicsLean.Capability.GoodAtEveryFuel useBounded.L := useBounded.good
example : KicsLean.Refining N.L := useBounded.R

theorem bounded_row : run (useBounded.L 3 .root).toRef =
    ([([(.prog [0, 1], ⟨[(x0, 1)], -2, .le⟩)], [0])], true, [], 2) := by
  decide +kernel

theorem bounded_exact : sems (useBounded.L 3 .root).toRef 3 =
    [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)] := by
  decide +kernel

/-! ## Generated contexts and the generated type (step N1)

Each lifted definition gets its typing context (`f.ctx`), and the generated `N.L` gets the
well-typed and branch instances by transport, so the search runs on the generated type under the
generated context, with no `toRef` and no hand context. A context that gives `x` the wrong type code
is refused. -/

/-- What a round on the generated type shows. -/
def runG (S : KicsLean.TypingCtx) (t : N.L) :
    List (KicsLean.AtomLog × List Int) × Bool × List KicsLean.Refusal × Nat :=
  let r := searchP S combSolver 40 5 t 30
  (r.candidates.map fun c => (c.answer.branch.log, match c.label with
      | .witnessed m => m
      | .unresolved => []),
    r.exhaustive, r.refused, r.nodes)

/-- The same row as `two_row` (through `toRef`, everything a number), here on the generated
type under its generated context. -/
theorem two_row_gen : runG twoGuards.ctx (twoGuards.L 3 .root) =
    ([([(.prog [1], ⟨[(x0, 1)], 0, .le⟩)], [0]), ([(.prog [2], ⟨[(x0, 1)], -1, .eq⟩)], [1])],
      true, [], 5) := by
  decide +kernel

/-- A wrong-typing context: `x` a Boolean. Both atoms are refused; the round is not exhaustive. -/
def boolX : KicsLean.TypingCtx := fun p =>
  if p = [0] then some (.data .bool) else if p = [3] then some .branch else none

theorem two_row_badType : runG boolX (twoGuards.L 3 .root) =
    ([], false, [⟨.prog [2], .wrongType⟩, ⟨.prog [1], .wrongType⟩], 3) := by
  decide +kernel

/-! The generated contexts of a few logic variables: Peano, Boolean, a product and a nested
product, and a call (`useBounded` continues in `bounded`'s context at its call site 1). -/

@[logic] def freeB : Bool := free
@[logic] def freeP : N × Bool := free
@[logic] def freeNP : N × (Bool × N) := free

example : twoGuards.ctx [0] = some (.data .nat) := rfl
example : twoGuards.ctx [3] = some .branch := rfl
example : twoGuards.ctx [1] = none := rfl
example : freeB.ctx [0] = some (.data .bool) := rfl
example : freeP.ctx [0] = some (.data (.prod .nat .bool)) := rfl
example : freeNP.ctx [0] = some (.data (.prod .nat (.prod .bool .nat))) := rfl
example : useBounded.ctx [0] = some (.data .nat) := rfl
example : useBounded.ctx [5, 1] = bounded.ctx [5] := rfl

/-! A definition that applies a function value has no static context (its sites hang off each
application's supply, D27), and neither has a caller. -/

@[logic] def twice (f : N → N) (x : N) : N := f (f x)
@[logic] def useTwice : N := twice N.succ free

/-- error: Unknown identifier `twice.ctx` -/
#guard_msgs in #check twice.ctx
/-- error: Unknown identifier `useTwice.ctx` -/
#guard_msgs in #check useTwice.ctx

/-! ## `>` and `≥` -/

@[logic] def gt : N := let x : N := free; atom!(x > 2) &> atom!(4 ≥ x + 1) &> x

theorem gt_row : run (gt.L 3 .root).toRef =
    ([([(.prog [2], ⟨[(x0, 1)], -3, .le⟩), (.prog [1], ⟨[(x0, -1)], 3, .le⟩)], [3])],
      true, [], 3) := by
  decide +kernel

end Cleap.Tests.AtomSurface
