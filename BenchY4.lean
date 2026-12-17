/-
Y4 of doc/TASK-K2.md (step K2, part A5): what the prefix of a pruned parallel round evaluates.

A round's prefix (`gprefix`) used to name the level it expands twice, as
`(glevel visit l r).1` and `(glevel visit l r).2`; it now binds the level once. This benchmark
counts, in compiled code, what each version evaluates, against the logical counts the round
reports:

* probe entries: evaluations of the visit function (one probe of the term each), instrumented;
* solver calls: evaluations of the solver, at guard checks and at leaf checks, instrumented;
* guard checks: the checks the evaluated visits report (`calls`), a logical count.

Store builds are not instrumented directly: the store is built inside the engine
(`exactStore`, called by `prune` and `leafLabel`), which this benchmark does not edit. In this
benchmark every check builds its store (all columns are numbers) and hands it to the solver
with fuel, and the solver answers the store `x = 0` in one call, so each store build feeds
exactly one solver call, at guards and at leaves alike: the solver calls count the store builds
that reach the solver. A store built twice for one check and used twice would show as a second
solver call.

Counting is by `dbgTrace` on stderr: each instrumented evaluation prints one line, which the
driver counts. Nothing here is a timing; no speed-up is claimed.

Usage: `lake exe bench-y4 <once|twice> <branching> <depth> <fork depth> [node budget]` prints the logical
counts on stdout and one stderr line per evaluation; `scripts/bench-y4.sh` tabulates.
-/
import KicsLean

open KicsLean KicsLean.Linear

namespace Bench.ParPrefix

/-- The prefix as it read before step K2: the level named twice. -/
def gprefixTwice {ν ρ : Type} (visit : ν → ρ → List ν × ρ) : Nat → Nat → List ν → ρ → List ν × ρ × Nat
  | 0, b, ns, r => (ns, r, b)
  | _ + 1, b, [], r => ([], r, b)
  | d + 1, b, n :: ns, r =>
    if (n :: ns).length ≤ b then
      gprefixTwice visit d (b - (n :: ns).length) (glevel visit (n :: ns) r).1 (glevel visit (n :: ns) r).2
    else (n :: ns, r, b)

def xId : ID := .prog [0]

/-- `x = 0`. -/
def eqX0 : LinAtom := ⟨[(xId, 1)], 0, .eq⟩

/-- The choice at level `i`. -/
def cid (i : Nat) : ID := .prog [20 + i]

/-- The guard of child `j` at level `i`. -/
def gid (i j : Nat) : ID := .prog [1000 + 100 * i + j]

/-- A tree of `n` levels of `k`-way choices, every child guarded by `x = 0`. -/
def tree (k : Nat) : Nat → Nat → N.L
  | 0, _ => .hole xId
  | n + 1, i => .choice (cid i) (List.replicate k 0) fun j => .guard (gid i j) (.atom eqX0) (tree k n (i + 1))

/-- Choice paths `[20]` to `[59]` are branch sites; the rest are numbers. -/
def ctx : TypingCtx := fun p =>
  match p with
  | [c] => if 20 ≤ c ∧ c < 60 then some .branch else some (.data .nat)
  | _ => some (.data .nat)

/-- The reference solver, radius 2, one stderr line per call. -/
def solverI (Γ : List Atom) : Verdict := dbgTrace "Y4 solve" fun _ => refSolver 2 Γ

/-- The visit of the pruned round, one stderr line per evaluation, with the checks it made. -/
def visitI (t : N.L) (n : Branch × Nat) (r : PResult N.L) : List (Branch × Nat) × PResult N.L :=
  let v := pvisit ctx solverI 5 t n r
  dbgTrace s!"Y4 visit {v.2.calls - r.calls}" fun _ => v

/-- A parallel round with the given prefix, workers in order. -/
def round (once : Bool) (t : N.L) (credit d budget : Nat) : PSearchResult N.L :=
  let pre := if once then gprefix (visitI t) d budget [(Branch.root, credit)] emptyP
    else gprefixTwice (visitI t) d budget [(Branch.root, credit)] emptyP
  let ws := (pworkers pre.1 pre.2.2).map fun w => gbfs (visitI t) pcut w.2 [w.1] [] emptyP
  finishP ctx solverI (pre.2.1.mergeAll ws)

/-- One run: the logical counts on stdout. -/
def run (once : Bool) (k depth d budget : Nat) : IO Unit := do
  let r := round once (tree k depth 0) 1000000 d budget
  IO.println s!"logical nodes {r.nodes} attempts {r.calls} spent {r.spent} candidates {r.candidates.length}"

end Bench.ParPrefix

def main (args : List String) : IO Unit := do
  match args with
  | [v, k, n, d] => Bench.ParPrefix.run (v == "once") k.toNat! n.toNat! d.toNat! 100000
  | [v, k, n, d, b] => Bench.ParPrefix.run (v == "once") k.toNat! n.toNat! d.toNat! b.toNat!
  | _ => IO.eprintln "usage: bench-y4 <once|twice> <branching> <depth> <fork depth> [node budget]"
