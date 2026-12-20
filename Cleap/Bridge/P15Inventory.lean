import Cleap.Bridge.AuditAll
import Cleap.Bridge.P15Tests

/-!
# Cleap.Bridge.P15Inventory: the programs without keys, classified (step P15.1, T1, T4)

doc/TASK-P15.md P15.1 and T1, T4. Test module: the inventory over everything the audit job
imports (`Cleap.Bridge.AuditAll`) and the P15 tests, as a pinned table.

The three classes (X1): **inapplicable**, nothing is owed (a query without a supply has no root
region, so no `keyCons`); **missing proof**, the walk or a type's key lemmas don't reach it;
**dependent**, it fails only because a function it calls has no keys (its cause is its root's,
followed through the callees). A program of the second or third class is neither known
key-consistent nor known inconsistent (X2): the table says what proof is missing, nothing more.

Each cause also counts how many of its programs have each other kind of evidence
(monotonicity, legality, goodness, typing), and the missing proofs split by whether they have
other evidence (Fable's ruling on P15.3: key consistency is the specific gap only there).

**The label** (step E10.3, A5 of doc/TASK-E10.md): the experiment's name stays; the revision the table
was computed at, and the module's imports, are recorded beside it. The table at P15's own merge had 206
programs (87, 75, 44, REPORT-P15 T4); 6 more are step V16's test programs, merged after P15:
`Cleap.Bridge.V10Tests.twiceF` (missing proof, the walk fails), the four that call it (`lamCoins`,
`lamRec`, `usePartial`, `useTwice`, dependent) and `coinsAt` (dependent on `Cleap.Bridge.V7Tests.addC`,
so counted under V7Tests' cause); 3 more are step V17's (one more program dependent on `twiceF`, and a
failing walk with one dependent in `Cleap.Bridge.E5Registration`). Reconciled in doc/reports/REPORT-E10.md.
-/

/--
info: programs without keys, experiment P15 (main 359c486 + P15.3): 215
  computed at revision main 6141f49 + E10, over the imports [Cleap.Bridge.AuditAll, Cleap.Bridge.P15Tests]
  inapplicable 87, missing proof 77, dependent 51 (sum 215)
  missing proof: with other evidence 19, no other evidence 58
  cause: missing + dependent, of which with mono/legal/good/typed
    no key lemmas: type `List.L`: 21 + 16, 0/0/0/0
    no key lemmas: a type parameter (`α : Type`): 5 + 6, 0/0/0/0
    the walk fails, in `Cleap.Bridge.V10Tests`: 1 + 5, 6/3/3/2
    no key lemmas: a pair of types without key lemmas: 2 + 4, 0/0/0/0
    the walk fails, in `Cleap.Bridge.V2Regressions`: 1 + 4, 5/2/5/2
    no key lemmas: type `Cleap.Tests.Shapes.T.L`: 17 + 3, 0/0/0/0
    a group's proof incomplete, in `Cleap.Bridge.V7Tests`: 1 + 2, 3/0/0/0
    no key lemmas: type `Cleap.Tests.Review.Box.L`: 1 + 2, 0/0/0/0
    no key lemmas: a pair with a pair field: 7 + 1, 0/0/0/0
    a group's proof incomplete, in `Cleap.Bridge.V10Tests`: 3 + 1, 4/0/0/0
    no key lemmas: type `Ordering.L`: 3 + 1, 0/0/0/0
    the walk fails, in `Cleap.Bridge.Target`: 2 + 1, 3/0/0/2
    the walk fails, in `Cleap.Tests.AtomSurface`: 2 + 1, 3/1/3/1
    a group's proof incomplete, in `Cleap.Bridge.ExtractRecTests`: 1 + 1, 2/0/0/0
    a group's proof incomplete, in `Cleap.Bridge.S10Surface`: 1 + 1, 2/1/2/1
    a group's proof incomplete, in `Cleap.Tests.CapsuleCount`: 1 + 1, 2/0/2/0
    the walk fails, in `Cleap.Bridge.E5Registration`: 1 + 1, 2/2/2/1
    no key lemmas: type `Cleap.Tests.RegressTypes.Tree.L`: 2 + 0, 0/0/0/0
    a group's proof incomplete, in `Cleap.Bridge.E5Registration`: 1 + 0, 1/0/0/0
    a group's proof incomplete, in `Cleap.Tests.Capsule`: 1 + 0, 1/1/1/0
    the walk fails, in `Cleap.Bridge.P11Surface`: 1 + 0, 1/0/0/0
    the walk fails, in `Cleap.Tests.Q16`: 1 + 0, 1/0/1/0
    the walk fails, in `Cleap.Tests.Sharing`: 1 + 0, 1/0/0/0
-/
#guard_msgs in
#logic_keys_inventory "experiment P15 (main 359c486 + P15.3)" at "main 6141f49 + E10"
