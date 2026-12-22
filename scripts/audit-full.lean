import Cleap.Meta.AuditChecks
import Cleap.Bridge.AuditAllImports

/-!
# The audit's memos against their reference walks, on every root (CM1 in doc/CHECKS.md)

Checks 1 and 2 of `#audit_generated` (`Cleap.Bridge.AuditAll`) share one memo across roots
(`structuralViolationsM`, `check2Set`). The reference walks (`structuralViolations`,
`check2Axioms`) visit each root on its own. CI compares the two on fixtures (`AuditSelfTest`,
`AuditCycle`) and on a sample; this file compares them on every recorded generated declaration
and proof that the audit job loads, in both orders. It is too slow for each pull request, so
`.github/workflows/audit-full.yml` runs it by hand, weekly, and on a change to it or the audit.

Since step I10.4 (doc/TASK-I10.md K7) the comparison is split. Nearly all its time is the reference
walks, one independent walk for each root; the shared walks over all roots take under a minute. So
each part runs the shared walks **whole, in both orders**, as before, and the reference walks of its own
roots only: root `j` of the list is in part `j mod n`. What is compared for a root doesn't depend on the
parts. Each part writes the names of the roots it compared; the cover check, a run of its own, compares
these files with the list of every root (each root in one part, once), so no part is trusted to
have divided the list rightly.

Not a module of the library: run after `lake build Cleap.Bridge.AuditAllImports` as
`lake env lean scripts/audit-full.lean`, with in the environment

* nothing: every root, in one process;
* `MEMO_PART=i/n` and `MEMO_OUT=FILE`: part `i` of `n` (from 0), its roots written to FILE;
* `MEMO_COVER=DIR`: the cover check over every file in DIR;
* `MEMO_SELF_TEST=1`: the self-test (T5), on synthetic roots and memos.

It prints counts; nothing pins them (integration rule I1).
-/

open Lean Elab Command Cleap.Meta

namespace AuditFull

/-- The roots of part `i` of `n`, with their positions in the list. -/
def partOf (roots : Array Name) (i n : Nat) : Array (Nat × Name) := Id.run do
  let mut out := #[]
  for h : j in [0:roots.size] do
    if j % n == i then out := out.push (j, roots[j])
  return out

/-- **The comparison**: the positions in `part` where the shared walk's result, in the list's order
(`fwd`) or in the reverse order (`bwd`, by position in the list), differs from the reference's.
The reference walks are independent and pure, so they run as tasks, `width` lots of roots. -/
def mismatches {α : Type} [BEq α] [Inhabited α] (fwd bwd : Array α) (reference : Name → α)
    (part : Array (Nat × Name)) (width : Nat) : Array Name :=
  let lots := (List.range width).map fun w => Task.spawn fun _ => Id.run do
    let mut bad := #[]
    for h : k in [0:part.size] do
      if k % width == w then
        let (j, r) := part[k]
        let ref := reference r
        unless fwd[j]! == ref && bwd[j]! == ref do bad := bad.push r
    return bad
  lots.foldl (fun out t => out ++ t.get) #[]

/-- **The cover check**: every root of `roots` is in exactly one part, as often as in the list, and no
part holds another name. Each difference is one message. -/
def coverErrors (roots : Array Name) (parts : Array (Array Name)) : Array String := Id.run do
  let count (ns : Array Name) : NameMap Nat :=
    ns.foldl (fun m n => m.insert n ((m.find? n).getD 0 + 1)) {}
  let want := count roots
  let got := count (parts.foldl (· ++ ·) #[])
  let mut out := #[]
  for (n, k) in want.toList do
    let k' := (got.find? n).getD 0
    unless k' == k do out := out.push s!"root {n} is compared {k'} times, expected {k}"
  for (n, _) in got.toList do
    unless want.contains n do out := out.push s!"{n} was compared, but is no root"
  return out

/-- Every root: the recorded generated declarations and proofs, as `#audit_struct_equal` takes them. -/
def allRoots (env : Environment) : Array Name :=
  generatedExt.getState env ++ generatedProofExt.getState env

/-- Check 1's shared results over all roots, by position: in order, and walked in reverse. The scope and
the keys are those of `Cleap.Meta.structMismatches`. -/
def sharedStruct (env : Environment) (generated : NameSet) (roots : Array Name) :
    Array (Array Name) × Array (Array Name) :=
  let lib := Cleap.Meta.Inventory.librarySetOf env
  let key := scopeKey generated lib
  let shared (ns : Array Name) : Array (Array Name) :=
    ((ns.mapM fun n => structuralViolationsM env generated n lib key).run ({}, {})).1
  (shared roots, (shared roots.reverse).reverse)

/-- Check 2's shared results over all roots, by position, as `Cleap.Meta.check2Mismatches` has them. -/
def sharedCheck2 (env : Environment) (roots : Array Name) : Array (Array Name) × Array (Array Name) :=
  let shared (ns : Array Name) : Array (Array Name) := ((ns.mapM fun n => check2Set env n).run {}).1
  (shared roots, (shared roots.reverse).reverse)

/-- `x`, and the milliseconds it took. -/
def timed {α : Type} (x : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure x
  return (r, (← IO.monoMsNow) - t0)

/-- Both comparisons on part `i` of `n`. -/
def runPart (i n : Nat) (out : Option System.FilePath) : CommandElabM Unit := do
  unless i < n do throwError "MEMO_PART: no part {i} of {n}"
  let env ← getEnv
  let roots := allRoots env
  if roots.isEmpty then throwError "no root: nothing would be compared"
  let part := partOf roots i n
  let generated : NameSet := roots.foldl (·.insert ·) {}
  let (s, t1) ← timed fun _ => sharedStruct env generated roots
  let (c, t2) ← timed fun _ => sharedCheck2 env roots
  unless #[s.1, s.2, c.1, c.2].all (·.size == roots.size) do throwError "a shared walk lost a root"
  let (badS, t3) ← timed fun _ =>
    mismatches s.1 s.2 (fun r => structuralViolations env (generated.insert r) r) part 4
  let (badC, t4) ← timed fun _ => mismatches c.1 c.2 (fun r => (check2Axioms env r).map (·.1)) part 4
  logInfo s!"part {i} of {n}: {part.size} of {roots.size} roots. Seconds: shared walks of check 1 \
    {t1 / 1000}, of check 2 {t2 / 1000}; reference walks of check 1 {t3 / 1000}, of check 2 {t4 / 1000}"
  unless badS.isEmpty do
    logError s!"audit check 1: the shared memo differs from the reference for {badS.toList}"
  unless badC.isEmpty do
    logError s!"audit check 2: the shared memo differs from the reference for {badC.toList}"
  if let some f := out then
    IO.FS.writeFile f (String.join (part.toList.map fun (_, r) => s!"{r}\n"))

/-- The cover check over the files of `dir`, against the roots this process reads itself. -/
def runCover (dir : System.FilePath) : CommandElabM Unit := do
  let roots := allRoots (← getEnv)
  if roots.isEmpty then throwError "no root: nothing was compared"
  let byText : Std.HashMap String Name := roots.foldl (fun m r => m.insert (toString r) r) {}
  let mut parts := #[]
  for e in ← dir.readDir do
    let lines := ((← IO.FS.readFile e.path).splitOn "\n").filter (· ≠ "")
    parts := parts.push (lines.map fun l => byText.getD l (.str .anonymous l)).toArray
  let errs := coverErrors roots parts
  unless errs.isEmpty do
    throwError "the parts do not cover the roots: {errs.size} differences:\n{"\n".intercalate (errs.toList.take 20)}"
  logInfo s!"{parts.size} parts cover {roots.size} roots, each once"

/-! ## The self-test (T5 of doc/TASK-I10.md) -/

private def rs : Array Name := #[`a, `b, `c, `d, `e, `b]
private def parts3 : Array (Array Name) := #[0, 1, 2].map fun i => (partOf rs i 3).map (·.2)

-- Every division covers the list, a name listed twice twice.
#guard (List.range 9).all fun n => coverErrors rs ((List.range (n + 1)).toArray.map fun i =>
  (partOf rs i (n + 1)).map (·.2)) == #[]
-- A root left out of the division; one in two parts; a part missing; a name that is no root.
#guard coverErrors rs (parts3.modify 1 (·.filter (· != `e))) == #["root e is compared 0 times, expected 1"]
#guard coverErrors rs (parts3.modify 0 (·.push `c)) == #["root c is compared 2 times, expected 1"]
#guard (coverErrors rs (parts3.extract 0 2)).size == 2
#guard coverErrors rs (parts3.modify 0 (·.push `z)) == #["z was compared, but is no root"]

/-- A walk's result by position. -/
private def good : Array Nat := rs.map fun n => n.toString.length
/-- The roots that the split comparison reports over all `n` parts. -/
private def found (fwd bwd : Array Nat) (n width : Nat) : List Name :=
  (List.range n).flatMap fun i => (mismatches fwd bwd (·.toString.length) (partOf rs i n) width).toList

-- The right memo passes; a wrong one is found, whichever order it is wrong in and whichever part has it.
#guard (List.range 4).all fun n => (List.range 4).all fun w => found good good (n + 1) (w + 1) == []
#guard (List.range 4).all fun n => (List.range 4).all fun w =>
  found (good.set! 3 9) good (n + 1) (w + 1) == [`d] && found good (good.set! 4 9) (n + 1) (w + 1) == [`e]

run_cmd do
  if (← IO.getEnv "MEMO_SELF_TEST").isSome then return
  if let some dir ← IO.getEnv "MEMO_COVER" then return ← runCover dir
  let (i, n) ← match (← IO.getEnv "MEMO_PART") with
    | none => pure (0, 1)
    | some s => match (s.splitOn "/").map String.toNat? with
      | [some i, some n] => pure (i, n)
      | _ => throwError "MEMO_PART={s}: expected i/n"
  runPart i n ((← IO.getEnv "MEMO_OUT").map (⟨·⟩))

end AuditFull
