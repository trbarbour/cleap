import Cleap.Bridge.REP6Follows
import Cleap.Bridge.REP34Assemble
import Cleap.Tests.REP30Tools

/-!
# Cleap.Tests.REP34Producer: the five observations of one text, with all their evidence (step REP34)

doc/TASK-LEAN-AFTER-625.md, REP34; doc/DESIGN.md D24, D29, Q22. **For tests.** No command is added: `produceFive` is
called by `run_cmd`. It uses the reader, the five definitions and the inspector of step REP30, and `#logic_follows_match`
of step REP6.

`run_cmd produceFive p text` declares, in the current namespace and in this order:

| Name | What | Says something about |
| --- | --- | --- |
| `p.whole` … `p.reverse` | the five queries, all with one piece of syntax | |
| `p.text` | the record: the string | the text |
| `p.written` | the text with its places, as the reader gives it | the text |
| `p.term` | its term, written out | |
| `p.read` | theorem: `p.term` is the candidate of `p.written` | the text |
| `p.place` | theorem: each entry of the term's table is an operator of `p.written` | the text |
| `p.whole.follows` … `p.reverse.follows` | the four theorems of step REP6, with their helpers | behaviour |
| `p.seen.tests` | theorem: the function of the constructor test has its five equations | behaviour |
| `p.five` | the bundle: `∀ n, Five p.term n` | behaviour |

**Then the inspector runs**, on what now stands in the environment and not on what the producer remembers. It answers for
what no theorem here states: that the string has this text, and that the lifts are the generator's for it. If it refuses,
or if anything before it fails, nothing stays. It isn't part of a proof: `p.five` is checked by the kernel with or
without it.
-/

namespace Cleap.Tests.REP34Producer

open Lean Meta Elab Command
open Cleap.Trace Cleap.Tests.REP30Tools
open Cleap.Bridge.GraphGen (addGenDef addGenDefT addGenClaim)

/-- The producer's name, as the origin of what it adds. -/
def producer : Name := .mkSimple "REP34.produceFive"

/-- The four observations that `#logic_follows_match` proves, with the term that each follows. `seen` isn't one. -/
def testOf (term : Ident) : Role → CommandElabM (Option Term)
  | .whole => some <$> `($term)
  | .first => some <$> `(Tm.fst $term)
  | .second => some <$> `(Tm.snd $term)
  | .reverse => some <$> `(Tm.letS $term Obs.backward)
  | .seen => return none

/-- The names that the producer adds beside the five queries. -/
def evidenceOf (root : Name) : List Name :=
  [`text, `written, `term, `read, `place, `five].map (root ++ ·) ++
    [.whole, .first, .second, .reverse].map (Family.of root · ++ `follows) ++
    [.first, .second].map (Family.of root · ++ `follows ++ `reads) ++ [Family.of root .seen ++ `tests]

/-- Lean's compiler is asked for the code of a definition, as it is after a `def`. `addGenDef` doesn't do it, and a client
that evaluates a definition without code, or defines something by it, gets an error or a panic of the compiler. -/
def compiled (n : Name) : CoreM Unit := do
  let some c := (← getEnv).find? n | throwError "internal: no `{n}`"
  let .defnInfo d := c | throwError "internal: `{n}` isn't a definition"
  compileDecl (.defnDecl d)

/-- **The text, its term, and what leads from one to the other.** `root` is a full name. -/
def addText (root : Name) (text : String) (w : Written) : TermElabM Unit := do
  let block := mkConst ``Block
  addGenDef producer (recordOf root) (mkConst ``String) (mkStrLit text)
  addGenDef producer (root ++ `written) block (Bridge.REP7Read.quoteBlock w.block)
  let candidate ← reduce (mkApp (mkConst ``Block.candidate) (mkConst (root ++ `written)))
  let some term := (candidate.app3? ``Except.ok).map (·.2.2) | throwError "internal: the text has no term"
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Trace.Bind)
  addGenDef producer (root ++ `term) (mkApp2 (mkConst ``Tm) nil (Bridge.REP7Read.quoteTy (.pair .bit .bit))) term
  for n in [recordOf root, root ++ `written, root ++ `term] do compiled n
  let (written, term) := (mkIdent (root ++ `written), mkIdent (root ++ `term))
  addGenClaim producer (root ++ `read) (← `(Block.candidate $written = .ok $term)) (← `(rfl))
  addGenClaim producer (root ++ `place)
    (← `(∀ (i : KicsLean.ID) (s : Nat), placeOf $term i = some s → ∃ p, Block.originOf $written s = some p))
    (← `(fun _ _ h => Block.candidate_place $written (by decide) $(mkIdent (root ++ `read)) h))

/-- **What the five programs do**: the four theorems of step REP6, the five equations of the constructor test, and the
bundle. No table is asked for or written: `Five.assemble` takes the term's own. `root` is a full name. -/
def addEvidence (root : Name) : CommandElabM Unit := do
  let f := Family.of root
  let term := mkIdent (root ++ `term)
  for r in Role.all do
    if let some e ← testOf term r then
      discard <| liftTermElabM (Bridge.REP6Follows.runMatch (f r) e `follows)
  -- A wildcard is lifted to a constant and has no function of its own (step REP17).
  unless (← getEnv).contains (f .seen ++ `M1.L) do throwError "evidence: `{f .seen}` tests no constructor"
  let seen := mkIdent (f .seen ++ `M1.L)
  let tests := f .seen ++ `tests
  let lift := fun r => mkIdent (f r ++ `L)
  let follows := fun r => mkIdent (f r ++ `follows)
  liftTermElabM do
    addGenClaim producer tests (← `(∀ n, Constructor.Tests ($seen n fun _ => _root_.Bool.L.false)))
      (← `(reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
        fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩))
    addGenDefT producer (root ++ `five) (← `(∀ n, Five.Five $term n))
      (← `(Five.assemble $term $(lift .whole) $(lift .first) $(lift .second) $(lift .reverse) $(lift .seen)
        $(follows .whole) $(follows .first) $(follows .second) $(follows .reverse) $(mkIdent tests) fun _ => rfl))
      (bundle := true)
    compiled (root ++ `five)

/-! **Two steps may be replaced by a test**: who declares the five queries, and who inspects at the end. With another
first step one sees what stops queries that aren't those of the text. They are arguments and no structure: Lean's own
theorems about a structure with a `CommandElabM` in it would bring `Classical.choice` into this module. -/

/-- Declares the five in the current namespace, under this name. -/
abbrev Declare := Written → Name → CommandElabM Unit
/-- Asked for the full name of the family, the text and the bundle. -/
abbrev Inspector := Name → String → Name → CommandElabM (Except REP30Tools.Refusal Unit)

/-- The five from the one text. -/
def declareFive : Declare := fun w root => define w.stx root
/-- Step REP30's inspector, on the bundle too. -/
def inspectFive : Inspector := fun root text five => inspect root text (some five)

/-- **The five observations of one text, with their evidence and the record; the inspector last.** All or nothing. -/
def produceFive (root : Name) (text : String) (declare : Declare := declareFive)
    (inspector : Inspector := inspectFive) : CommandElabM Unit :=
  Cleap.Meta.Atomic.atomically do
    let ok := fun (stage : String) (answer : Except REP30Tools.Refusal Unit) => do
      if let .error why := answer then throwError "{stage}: {repr why}"
    let w ← match read (← getEnv) text with
      | .ok w => pure w
      | .error why => throwError "reader: {repr why}"
    let full := (← getCurrNamespace) ++ root
    for n in Role.all.map (Family.of full · ++ `L) ++ evidenceOf full do
      if (← getEnv).contains n then
        throwError "names: `{n}` already exists; the producer does not overwrite or reuse it"
    let errors := Cleap.Meta.Atomic.errorCount (← get).messages
    declare w root
    -- An error that was logged and not thrown: what follows would only add noise to it.
    if Cleap.Meta.Atomic.errorCount (← get).messages > errors then return
    liftCoreM (Cleap.Meta.Atomic.checkpoint "queries")
    ok "meaning" (← liftCoreM (meaning (← getEnv) (Family.of full .whole) w))
    liftTermElabM (addText full text w)
    addEvidence full
    ok "inspector" (← inspector full text (full ++ `five))

end Cleap.Tests.REP34Producer
