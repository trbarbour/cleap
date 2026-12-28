import Cleap.Bridge.ExtractTests
import Cleap.Bridge.REP134Read
import Cleap.Bridge.REP145Copy
import Cleap.Tests.REP107Queries
import Cleap.Tests.REP115Queries
import Cleap.Tests.REP124Queries
import Cleap.Tests.REP134Queries
import Cleap.Tests.REP145Queries

/-!
# Cleap.Tests.REP145Client: annotations at the boundary of the reader (step REP145)

doc/TASK-LEAN-AFTER-1258.md, "REP145"; `Cleap/Bridge/REP145Copy.lean`; doc/reports/REPORT-REP145.md. Four ways to read a query are
compared: `source%` as it is, the wrapper `nested%` of step REP134, and the private copies `case%` (one case for an annotation)
and `entry%` (a definition is read without its annotations).

1. The seven nested queries of step REP134, and the one with a name in place of the nested term: one term, and the agreement with
   the generated program by step REP124's `late_agreement%`, unchanged.
2. **Where the ways differ**: a nested match in a definition that is called, in a recursion, and below a match on a pair.
3. **Every query of the imported modules**: what `source%` reads is read as before, and what it refuses is refused in the same
   words, unless the query has an annotation.
4. **Annotations at every place of a term**, and binders that are malformed.
5. Where a refusal is reported.
-/

namespace Cleap.Tests.REP145Client

open Lean Meta Elab
open Cleap.REP101 (LateFollows textOf)
open Cleap.REP145
open Cleap.Tests.REP115Queries Cleap.Tests.REP124Queries Cleap.Tests.REP134Queries Cleap.Tests.REP145Queries

/-! ## The nested queries -/

/-- **One term, whichever way it is read.** -/
theorem nested_terms : (case% nested) = nested% nested ∧ (case% shadow) = nested% shadow ∧ (case% apart) = nested% apart ∧
    (case% branchDraw) = nested% branchDraw ∧ (case% three) = nested% three ∧ (case% outsideIn) = nested% outsideIn ∧
    (case% leftOpen) = nested% leftOpen := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem entry_terms : (entry% nested) = nested% nested ∧ (entry% shadow) = nested% shadow ∧ (entry% apart) = nested% apart ∧
    (entry% branchDraw) = nested% branchDraw ∧ (entry% three) = nested% three ∧ (entry% outsideIn) = nested% outsideIn ∧
    (entry% leftOpen) = nested% leftOpen := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- **The named form**, which `source%` reads itself. -/
theorem named_terms : (case% named) = source% named ∧ (entry% named) = source% named ∧ (nested% named) = source% named :=
  ⟨rfl, rfl, rfl⟩

/-- **The generated programs follow these texts, with the generator's own labels.** The proofs are step REP124's, and the reader
is not trusted for them. -/
theorem nested_follows : LateFollows nested.L (textOf (entry% nested)) := late_agreement% nested for textOf (entry% nested)
theorem shadow_follows : LateFollows shadow.L (textOf (entry% shadow)) := late_agreement% shadow for textOf (entry% shadow)
theorem apart_follows : LateFollows apart.L (textOf (entry% apart)) := late_agreement% apart for textOf (entry% apart)
theorem branch_follows : LateFollows branchDraw.L (textOf (entry% branchDraw)) :=
  late_agreement% branchDraw for textOf (entry% branchDraw)
theorem three_follows : LateFollows three.L (textOf (entry% three)) := late_agreement% three for textOf (entry% three)
theorem open_follows : LateFollows leftOpen.L (textOf (entry% leftOpen)) := late_agreement% leftOpen for textOf (entry% leftOpen)
theorem named_follows : LateFollows named.L (textOf (entry% named)) := late_agreement% named for textOf (entry% named)

/-! ## The four ways -/

/-- A way to read a query. -/
abbrev Way := Name → MetaM (Expr × Array Expr)

def original : Way := Cleap.Bridge.Extract.ofDeclOpenWith
def wrapper : Way := fun q => return (← REP134.readBare q, #[])
def ways : List (String × Way) := [("source%", original), ("same%", Same.ofDeclOpenWith), ("case%", Case.ofDeclOpenWith),
  ("entry%", Entry.ofDeclOpenWith), ("nested%", wrapper)]

/-- What comes of it: a term, or the words of the refusal. -/
def read (w : Way) (q : Name) : MetaM (Except String Expr) := do
  try return .ok (← w q).1 catch e => return .error (← e.toMessageData.toString)

/-- The beginning of an outcome. -/
def short : Except String Expr → String
  | .ok _ => "read"
  | .error m =>
    let l := (m.splitOn "\n").head!
    if l.length ≤ 90 then l else (l.take 80).toString ++ "…"

/-- A query by the name of its program. -/
def at_ (l : Name) : Name := l.getPrefix

/-- A line for each outcome, with the ways that have it. -/
def table (q : Name) : MetaM MessageData := do
  let mut rows : Array (String × Array String) := #[]
  for (n, w) in ways do
    let o := short (← read w q)
    rows := match rows.findIdx? (·.1 == o) with
      | some i => rows.modify i fun (o, l) => (o, l.push n)
      | none => rows.push (o, #[n])
  return MessageData.joinSep (rows.toList.map fun (o, l) => m!"{", ".intercalate l.toList}: {o}") "\n"

/-- **A definition that is called.** The wrapper takes the annotations off the query alone. -/
theorem caller_term : (case% caller) = entry% caller := rfl
/--
info: source%, same%, nested%: source%: the call of `Cleap.Tests.REP145Queries.helper` is not in the fragment: …
case%, entry%: read
-/
#guard_msgs in
run_meta logInfo (← table (at_ ``caller.L))
/-- **A recursion that is called.** -/
theorem runner_term : (case% runner) = entry% runner := rfl
/--
info: source%, same%, nested%: source%: unsupported construct
case%, entry%: read
-/
#guard_msgs in
run_meta logInfo (← table (at_ ``runner.L))

/-- **Below a match on a pair.** The body looks at a field first, and the one case doesn't see it: the annotation hides the match
from the rule that decides this. So its reason is wrong. -/
theorem field_term : (entry% fieldFirst) = nested% fieldFirst := rfl
/--
info: source%, same%, case%: source%: a pair `match` whose body does not first inspect a field is not in the …
entry%, nested%: read
-/
#guard_msgs in
run_meta logInfo (← table (at_ ``fieldFirst.L))
-- **Where the body really looks elsewhere first**, all refuse.
/--
info: source%, same%, case%, entry%, nested%: source%: a pair `match` whose body does not first inspect a field is not in the …
-/
#guard_msgs in
run_meta logInfo (← table (at_ ``fieldLater.L))

/-! ## The queries that were read before -/

/-- The annotations of a term: their keys, with a count. -/
def marks (e : Expr) : Nat → Array String → Array String
  | 0, acc => acc
  | n + 1, acc => match e with
    | .mdata d b => marks b n (acc.push (",".intercalate (d.entries.map (·.1.toString))))
    | .app f a => marks a n (marks f n acc)
    | .lam _ t b _ | .forallE _ t b _ => marks b n (marks t n acc)
    | .letE _ t v b _ => marks b n (marks v n (marks t n acc))
    | .proj _ _ b => marks b n acc
    | _ => acc

/-- The annotations of the skeleton of `q`. -/
def marksOf (q : Name) : MetaM (Array String) := do
  let some v := ((← getEnv).find? (Cleap.Meta.skelRoot ++ q)).bind Cleap.Meta.valueOrProof? | throwError "no skeleton of `{q}`"
  return marks v (v.approxDepth.toNat + 1000) #[]

/-- Every `@[logic]` definition that has a skeleton here. -/
def queries : MetaM (Array Name) := do
  let env ← getEnv
  return env.constants.fold (init := #[]) fun acc n _ =>
    if Cleap.Meta.skelRoot.isPrefixOf n then
      let q := n.replacePrefix Cleap.Meta.skelRoot .anonymous
      if env.contains (q ++ `L) then acc.push q else acc
    else acc

/-- Whether two outcomes are the same, words included. -/
def alike : Except String Expr → Except String Expr → Bool
  | .ok e, .ok e' => e == e'
  | .error m, .error m' => m == m'
  | _, _ => false

/-- **A copy against the original, on every query**: how many `source%` reads and refuses, and the refused ones for which the copy
says something else. It fails if a query that was read is read differently now. -/
def sweep (w : Way) : MetaM (Nat × Nat × Array Name) := do
  let mut (yes, no, new) := (0, 0, #[])
  for q in ← queries do
    let o ← read original q
    if o matches .ok _ then yes := yes + 1 else no := no + 1
    unless alike o (← read w q) do
      if o matches .ok _ then throwError "`{q}` is read differently"
      new := new.push q
  return (yes, no, new)

/-- **`save_info` is the only annotation** that a declared query has here. Lean keeps it for the editor. -/
def survey : MetaM String := do
  let all ← queries
  let marked ← all.filterM fun q => return !(← marksOf q).isEmpty
  return s!"{all.size} queries, {marked.size} with an annotation: {(← all.flatMapM marksOf).toList.eraseDups}"

/-- info: "49 queries, 14 with an annotation: [save_info]" -/
#guard_msgs in
run_meta logInfo (repr (← survey))

/-- **What was read is read as before, by every way.** Of the 21 refused queries, `case%` says something new for 14, `entry%` for
15 and the wrapper for 14. -/
def sweeps : MetaM (List (String × Nat × Nat × Nat)) := ways.mapM fun (n, w) => do
  let (yes, no, new) ← sweep w
  return (n, yes, no, new.size)

/-- info: [("source%", 28, 21, 0), ("same%", 28, 21, 0), ("case%", 28, 21, 14), ("entry%", 28, 21, 15), ("nested%", 28, 21, 14)]
-/
#guard_msgs in
run_meta logInfo (repr (← sweeps))

-- **Nothing new without an annotation**, in the query or in what it calls. The wrapper isn't asked: see `hidden` below.
run_meta do
  for (n, w) in ways.take 4 do
    for q in (← sweep w).2.2 do
      let called := [``caller.L, ``runner.L].map at_
      if (← marksOf q).isEmpty && !called.contains q then throwError "{n} says something new about `{q}`"

/-! ## Annotations everywhere -/

/-- The key of an annotation that nobody knows. -/
def strange : MData := KVMap.empty.setString `strange "a label"

/-- **An annotation around every part of a term**, its functions, its types and its binders' bodies included. -/
def everywhere (e : Expr) : CoreM Expr := Core.transform e (post := fun e => return .done (.mdata strange e))

/-- Reads a skeleton that no query has, under the name `q`, and forgets it. -/
def readValue (w : Way) (q : Name) (type value : Expr) : MetaM (Except String Expr) := withoutModifyingEnv do
  let n := Cleap.Meta.skelRoot ++ q
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  read w q

/-- The text of a refusal, on one line. -/
def flat (o : Except String Expr) : Except String Expr := o.mapError fun m =>
  " ".intercalate ((m.split Char.isWhitespace).toStringList.filter (· ≠ ""))

/-- For every query that isn't a recursion: whether the reading of the annotated term, or the words of its refusal, are those of
`entry%` for the query itself. There are 47, and the refusal of `hidden` has its name in it. Lean's kernel says each time that the
two terms mean the same. -/
def annotated : MetaM (List (String × Nat)) := ways.mapM fun (n, w) => do
  let mut count := 0
  for q in ← queries do
    let some (.defnInfo d) := (← getEnv).find? (Cleap.Meta.skelRoot ++ q) | continue
    if (Structural.eqnInfoExt.find? (← getEnv) d.name).isSome then continue
    let v ← everywhere d.value
    let .ok true := Kernel.isDefEq (← getEnv) {} d.value v | throwError "`{q}` means something else now"
    if alike (flat (← read Entry.ofDeclOpenWith q)) (flat (← readValue w `strange d.type v)) then count := count + 1
  return (n, count)

/-- info: [("source%", 0), ("same%", 0), ("case%", 1), ("entry%", 46), ("nested%", 44)] -/
#guard_msgs in
run_meta logInfo (repr (← annotated))

/-! ## Malformed binders -/

def bitT : Expr := mkConst ``Bool
def yes : Expr := mkConst ``Bool.true
/-- `b`, in words that use the variable `#0`. -/
def usesIt (ty b : Expr) : Expr := mkApp (.lam `u ty b .default) (.bvar 0)

/-- Skeletons by hand. A suspension and an alternative that use the variable that they must not use, a `let` of a function, a
function as the result, a constant that no reader knows, and an applied `fun`, which is right. -/
def byHand : MetaM (List (String × Expr)) := do
  let choice (b : Expr) := mkApp4 (mkConst ``Logic.choice [0]) bitT (mkNatLit 0) yes (.lam `u (mkConst ``Unit) b .default)
  let some plain := ((← getEnv).find? (Cleap.Meta.skelRoot ++ at_ ``onlyBit.L)).bind Cleap.Meta.valueOrProof? | throwError "no skeleton"
  let alternatives := plain.replace fun
    | .lam n t b bi => if t.isConstOf ``Unit then some (.lam n t (usesIt t b) bi) else none
    | _ => none
  return [("suspension", choice (usesIt (mkConst ``Unit) yes)), ("alternative", alternatives),
    ("function", .letE `f (← mkArrow bitT bitT) (.lam `x bitT (.bvar 0) .default) (mkApp (.bvar 0) yes) false),
    ("constant", mkApp (mkConst ``not) yes), ("redex", mkApp (.lam `x bitT (.bvar 0) .default) yes), ("well", choice yes)]

/-- What `source%` says of each, and the ways that say the same if there is an annotation around every part. -/
def byHands : MetaM MessageData := do
  let rows ← (← byHand).mapM fun (n, v) => do
    let o ← readValue original `byHand bitT v
    let v' ← everywhere v
    let same ← ways.filterM fun (_, w) => return alike (flat o) (flat (← readValue w `byHand bitT v'))
    return m!"{n}: {short o} | {", ".intercalate (same.map (·.1))}"
  return MessageData.joinSep rows "\n"

/--
info: suspension: source%: the right operand of `<|>` is not a suspension | entry%, nested%
alternative: source%: unsupported alternative | entry%, nested%
function: source%: unsupported type | case%, entry%, nested%
constant: source%: unsupported constant `Bool.not` (calls to other definitions are not in … | entry%, nested%
redex: read | entry%, nested%
well: read | entry%, nested%
-/
#guard_msgs in
run_meta logInfo (← byHands)

/-! ## Where a refusal is reported, and in what words -/

-- **The annotation hides the reason.** `source%` shows the outer match, which is fine, and `entry%` the inner one, which isn't.
/--
@ +1:11...28
error: source%: unsupported construct
  match
    have y := Logic.free;
    match x, y with
    | true, true => true
    | x, x_1 => false with
  | true => true
  | false => x
-/
#guard_msgs (positions := true) in
example := source% twoAtOnce
/--
@ +1:11...27
error: source%: only a `match` on one scrutinee is in the fragment
  match x, y with
  | true, true => true
  | x, x_1 => false
-/
#guard_msgs (positions := true) in
example := entry% twoAtOnce

-- **The place is that of the query's name or of the reading**, as before. The annotation `save_info` holds no place.
/--
@ +1:19...26
error: source%: `missing` is not a `@[logic]` definition (no `missing.L`)
-/
#guard_msgs (positions := true) in
example := source% missing
/--
@ +1:18...25
error: source%: `missing` is not a `@[logic]` definition (no `missing.L`)
-/
#guard_msgs (positions := true) in
example := entry% missing

/-- error: source%: `Cleap.Tests.REP145Queries.hidden` has an implicit or instance parameter (not in the fragment) -/
#guard_msgs in
example := entry% hidden
-- **The wrapper names a definition that nobody wrote.**
/-- error: source%: `Cleap.Tests.REP145Queries.hidden.bare` has an implicit or instance parameter (not in the fragment) -/
#guard_msgs in
example := nested% hidden

/-! ## Nothing new is trusted -/

/-- **The copies don't reach the commands**: those still ask the public reader, which refuses the query. -/
def hooked : MetaM Bool := do
  let some f := (← Cleap.Meta.sourceReaderHook.get) | return false
  return (← read (fun q => return ((← f q).1, #[])) (at_ ``shadow.L)) matches .error _

run_meta unless ← hooked do throwError "the public reader reads `shadow`"

/-- **A text with a wrong label or a captured name isn't accepted** for the program: here the text of another query with the same
unknowns. -/
example : True := by
  fail_if_success have := late_agreement% shadow for textOf (entry% nested)
  trivial

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP145Client.entry_terms' does not depend on any axioms -/
#guard_msgs in #print axioms entry_terms
/-- info: 'Cleap.Tests.REP145Client.branch_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms branch_follows

end Cleap.Tests.REP145Client
