# Step CA11J: the shared Agda changes, one at a time (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, "Joint review after landing", and `doc/REVIEW-AGDA-THROUGH-488.md`, sections 1, 3 and 4 with "Dispatch". Tim agreed to the four proposals of REPORT-CA10J section 7 on 24 December. He also chose CA11C's compressed trie as the second store, with the list and today's strict `join` kept as the reference. One owner makes the changes, each in a PR of its own, and the checks are repeated after each.

| Change | Taken from | Checked by |
| --- | --- | --- |
| 1. The strict control is frozen: CA10J's strict searches are CA11B's copy, which doesn't change with the runtime | `agda/ca11b/1-freeze.patch` | `check.sh`; `ca10j/joint.py check`; `ca11b/demand.py check` |
| 1. The strict engines of CA11C (compressed paths) and CA11F use CA11B's `join` and search too, and no longer the runtime's | `doc/REVIEW-AGDA-DURING-502.md`, section 3 | `agda/ca11j/frozen.py`; `ca11c/run.py check`; `ca11f/resume.py check` |
| 1. CA8's report and `agda/scripts/measure.py` say what their memory figures are | `agda/ca11i/proposed/` | The two patches applied as they stand |
| 1. Live-memory statements in the reports of CA10D, CA10F and CA10J | REPORT-CA11I, section 5; REPORT-CA11B, section 5 | `agda/ca11i/recorded/sampling.txt` |
| 1. Frequent collections are frequent: `-F0.01` in `ca10c/measure.py` and `ca10f/run.py`, whose options `ca10j`, `ca11f` and `ca11h` use | REPORT-CA11I, section 6 | |
| 1. The strict engines of CA12I use CA11B's `join` and search as well. That step landed on main after this change was first checked, and didn't compile beside it | The refresh with main at `dbe22815`: `CA12I.Agreement` equated its strict engine with CA10J's through the runtime's | Agda; `ca12i/run.py check`; `ca11j/frozen.py` |
| 2. The answer interface stands apart: `Kics.Outcome` holds the status and the outcome, and `CA9C.Lists` the scores of lists. `Kics.Runtime` and `CA9C.Observers` hand the names on | `agda/ca11a/proposed.patch`, as it stands | `check.sh`, with new `agda/expected/interface-imports.txt`; `ca11d/run.py`, whose requests `x i` and `y i` show labels; the scripts of CA10A, CA10B, CA10E and CA11E |
| 3. The inventory of audited modules covers all that has landed: 109 lines for the steps CA11A to CA11H and for change 2 | `agda/caf3/gate.py propose`; the classes are those that each step's report gives | `gate.py check --base origin/main`, with the audit |
| 3. CA11F's program is `CA11F.Program`, under `clients/`, since the audit looks for safe modules there | `agda/caf5/migrate.py move` of step CAF5, at `08727da` | `ca11f/resume.py check` and `support`; two controls below |
| 4. The waiting `join` can be chosen: `CA11J.Engines` names an engine by store and `join`, and `reference` is the list with the strict `join` | Tim's decision on REPORT-CA10J, section 7; `doc/REVIEW-AGDA-DURING-502.md`, section 3 | `CA11J.Certified`: one result, one certificate and a map that keeps derivations, for all engines; `test/refused/CA11J/OtherOccurrence`; `ca11j/engines.py` |
| 5. CA11C's store with compressed paths can be chosen too. The plain trie stays for comparison | Tim's choice of 24 December | The theorems of `CA11J.Certified` for it; `CA11J.Compressed`; `CA11J.Controls`; `ca11j/engines.py` |
| 6. One rule for a call with any number of arguments: `Link.Spine`, which `Link.Derive` uses for every call | REPORT-CA12F, section 8 | `Coverage`, whose translations are all derived with it; CA12F's `Cases`, `Faults`, `arity.py` |
| 6. The shared examples have a call with three arguments (`slots`, `slotted`) and a binding inside a binding that reads the outer or the inner variable (`outerOfTwo`, `innerOfTwo`), and bindings of plain parameters (`rebound`), each with a source term written by hand in `Agreement` | REPORT-CA12F, section 8; REPORT-CA12H, section 8; CA13F (#549) | `ca12f/faults.sh`, `ca12h/replay.sh faults`: faults that the library's evidence accepted are refused there |
| 8. A third search can be chosen, by rounds: `CA11J.Rounds`. A session gives the next k answers within a quota | Tim's decision of 25 December on REPORT-CA14G, section 8 | `CA11J.RoundsCertified`: the certificate of the engines, for any requests; `CA11J.RoundsControls`; `test/refused/CA11J/OtherRound`; `ca11j/engines.py`, part 4 |
| 9. The answers can be had as a stream that ends with the status: `CA11J.Streams`, with any of the three stores | Tim's decision of 25 December on the question that REPORT-CA11J left open; REPORT-CA13A, section 7 | `CA11J.StreamsCertified`; `CA11J.StreamsControls`; `test/refused/CA11J/CutUntold`; `ca11j/engines.py`, parts 1, 2 and 6 |
| 10. The search by rounds can keep its decisions in compressed paths: `CA11J.RoundsStores`. The list stays the reference | Tim's decision of 25 December on REPORT-CA17D, section 10; `doc/REVIEW-AGDA-THROUGH-621.md`, "What to optimise", 1 | `CA11J.RoundsStoresCertified`: reply for reply the same; `CA11J.RoundsStoresControls`; `test/refused/CA11J/OtherStore`; `ca11j/engines.py`, parts 4 and 5 |
| 11. The search by rounds reports its transitions, on either store: `CA11J.RoundsCounted`. A client can keep their sum alone and resume from it. `more` and `more-in` stay as they are | Tim's decision of 26 December on REPORT-CA22M, section 7 (PR 799); REPORT-CA20I and REPORT-CA21A for the request, REPORT-CA20J, CA21B and CA21C for the sum | `CA11J.RoundsCountedCertified`: the same replies, the same numbers on both stores, and resuming for all four pairs of stores; `CA11J.RoundsCountedControls`; `test/refused/CA11J/FromTheQuota`; `ca11j/counted.py` |

## Decisions, and what was rejected

**The separation is checked from now on.** `check.sh modules` asks Agda what `CA11A.Report`, a client without a provider, reaches, and compares that with a record. A search planted in `CA9C.Lists`, far below the client, must be noticed. An import that is allowed must not be. The record itself may not name a search.

**`ca11a/split.py` compares the study before the patch with the study after it**, so it is replayed at `3f7ca768`, and stops on later trees. The same holds for CA10A's trial extraction and its `extracted.txt`, which the patch removes: they are at `3f7ca768` too.

**Old figures stay in the reports, beside the corrections.** They were measured as described. A reader who follows a link to them should find both.

**What stays strict is measured, not read off.** All the joins are equal by `refl` and print the same. `agda/ca11j/frozen.py` compiles CA10J's, CA11B's, CA11C's, CA11F's and CA11H's programs with the runtime's `join` as it is and with one that waits, and compares what they allocate until the first answer.

**CA10C's engine `listed` still uses the runtime's `join`**, and so do the programs of CA10B, CA10D and CA10F. Their reports speak of the runtime of their day, and CA10C's profile names its functions. If the runtime's `join` ever changes, repeat their measurements at `fcaae8ca`. This change leaves the runtime alone.

**Trials that have done their work are replayed at a commit that still has the text they change.** `ca11b/demand.py trial` and `ca11i/run.sh proposed` apply patches that change 1 has now applied, so on this tree they stop and say so. Their recorded runs are on `c524fd6a` (REPORT-CA11B, section 9) and on CA11I's base `fed8504`. `ca10j/joint.py trial` needs the runtime's `join` as it was on CA10J's base `fcaae8ca`, and change 1 leaves that alone.

**The runtime's `join` stays as it is.** `agda/ca11b/2-join.patch` would make it wait for everyone. The review asks to defer that until Tim has accepted the memory that it can take (REPORT-CA11B: 67 MB against 34 on a full binary tree, when all answers are read before the status). A choice by name gives a client the early first answer now, and nothing changes for the others. To roll back, a client names `reference`, or the step's directory is removed.

**Tim has since decided that it stays strict**, "so long as we know it is safe" (24 December, 23:49 UTC). The evidence is in REPORT-CA11J, section 4, with `CA11J.Deep` and `ca11j/deep.py`.

**An engine is a value, and not a parameter of the library.** A client can then choose at run time, and one theorem covers all choices. `Search.Programs` doesn't take an engine, so CA8's clients keep the search that they had.

**The types can't say which `join` waits.** All are equal by `refl`. `ca11j/engines.py` compares what is allocated until the first answer with what the whole run's status needs.

**The compressed store has a reader of its own.** The certificate in `CA11J.Certified` is carried along an equation of outcomes, so it says nothing of how this search went. `CA11J.Compressed` reads a position by the walk that the search itself made, with its own store at each choice, and proves that both readers agree. The squares of CA11D (more fuel, the other order) follow for it. The proof is that of `CA11D.Operational` with the other store. I didn't make one proof for both: the two searches are separate recursive functions, so a common one would take each of their equations as a premise.

**The rule for calls is a module of its own.** CA12F proposed to put it into `Link.Places`. It needs the arithmetic of positions, which no reader of the other rules needs. `Link.Places` keeps its rules for none, one and two arguments: handwritten translations use them, and `Link.Spine` proves that they are its first three cases.

**The core proof reaches one module more.** `Search.Consumer` reaches the examples' translations, and so `Link.Spine`. It is in the verified core, and `agda/expected/core-imports.txt` names it.

**CA12F's macro and its refusal are gone.** `derive-any` was a copy of `derive` with the new case, and `LibraryArity` recorded that `derive` stopped at two arguments. `CA12F.Spine` hands the library's names on.

**CA12E's quiet rules stay where they are.** On a copy, a call of `slots` whose arguments are calls of `less`, `weigh` and `below`, with the translations that CA12E derives, is proved by `derive`. The other way round, a step that calls a function of three arguments, CA12E's producer still refuses, since it has its own case for arguments. That belongs to adopting the quiet rules, which its report proposes as a change of its own.

**The class of a module is what its step says, and not what it would pass.** `gate.py propose` calls each safe module core. Fourteen are support by their own reports, and most of these would pass as core too. They read requests, print or count for a measurement. As support they can't come to be under a proof.

**The search by rounds isn't an engine.** `CA11J.Certified.as-runtime` says that all engines return one list, and this search has another order. A common type would have to give up that theorem, or mix a fuel with a quota.

**A session holds no answers and no step.** CA14G's state has both. In a session the step is one, by `by-one`, and what was found has been handed over. So a client can't change the step half way, or stop with an answer still inside.

**A request names its two numbers** ([review after #564](../REVIEW-AGDA-AFTER-564.md), section 4). `more 1 0` did nothing, and the call didn't show why. `1 answers-within 0` does. Two types of their own, one for each number, would add conversions and tell a reader no more.

**`Session` stays public in the study.** The same review proposes to hide it, or to add a checked history, for wider use. That is among the limits in REPORT-CA11J, and not done here: `RoundsCertified` and the controls speak about states.

**`more` is opaque.** Without that, a client's `with more r s` ran the search three times when compiled: once for the answers and once for each field of the session. `serve` and `given` hand each result to a function, since a name in a `where` is computed again at each use. The alternative, a rule that clients must not use `with` here, can't be checked.

**The count of the work is made at `-O0`** (CA17F). At `-O` GHC can merge two searches, so a client that asks for both passes or fails by chance. The build at `-O0` counts what Agda wrote. The bound on bytes is still checked in the usual build.

**The store of a search by rounds is part of the session's type.** So a session can't go on with the other store, and a client that chooses at run time still writes one program for both. A single type that holds either kind of session would do too, but a function on it couldn't promise that the store stays the same.

**`CA11J.Rounds` stays as it is, and the choice stands in a module beside it.** CA17A's theorems speak about its `Session`, and CA18A is to continue from them. With a new parameter there, both would have to change. The cost is one more name for each operation.

**No plain trie for the search by rounds.** CA17D has none, and it would be for comparison only. So the choice has a type of its own, and a client can't ask for what isn't there.

**The report stands beside `more`, and not in its result.** 64 files import `CA11J.Rounds` and 24 import `CA11J.RoundsStores`. A third part in the result of `more` would change each of them and the statements of CA17A to CA22M, for a number that most don't read. The cost is one more name.

**CA20I's and CA21A's requests are offered as they stand.** A copy in CA11J would need their proofs again, and two definitions could drift apart. CA17D's machine is used in the same way since change 10.

**Each reply has its own number, and the session has no running total.** `Session` is public, and the proofs speak of its two fields. A client adds the numbers up in one line, and `adds-up-in` says that this is right.

**`counting-version` stands beside the rule.** CA20K found that a new rule makes stored numbers wrong without a sign of it. In the format of stored places (CA22B) the constant would be far from what it speaks of. No proof can say that it was raised in time. `RoundsCountedControls.version-1` has known counts, which fail when the rule changes, and says what to do then.

**`resume-at` refuses nothing.** It is for the client's own number. A number from outside needs a check in bounded calls and a word for "too large", which CA22M's client has. The stored text, what it belongs to and its refusals are a change of their own.

**`resume-at` is opaque.** A session is a record. In a client's `with`, Agda would take the transparent function apart and make the replay once for each field, as with `more`.

**The store never switches by itself.** The review rejects a cutoff by the number of keys, since the shape of their beginnings decides the memory. The module's opening comment says where each store is better.

**The stream takes a store and no `join`.** Nothing is joined in it. So a client can't name a combination that means nothing.

**One walk for all stores, and one proof.** `Walk` has the store's two operations as parameters. The other way, a copy of the walk for each store as the engines have it, would need a proof for each.

**`fold` in the core doesn't force its summary.** Forcing needs `Agda.Builtin.Strict`, which the core may not import. A program uses `fold!` of `CA13A.Demands`, which is executable support and is proved to give the same value.

## What was run

| Change | Command | Result |
| --- | --- | --- |
| 1, before it | `ca11b/demand.py trial` | Passed on `07b11079` merged with `fc30442` |
| 1 | `check.sh studies1 studies2` | Passed: 117 files of clients and refusals in the second part |
| 1 | `ca10j/joint.py check` | 3,024 runs, 12 counts of steps |
| 1 | `ca11b/demand.py check` | 8,280 runs, 384 cases of the model |
| 1 | `caf2/run.sh roots` on the core-mode modules of CA10J (without `Program`) and CA11B, and on CA11C's nine | Exit 0 |
| 1, merged with main at `dbe22815` | `ca12i/run.py check`; `ca11j/frozen.py` on CA11B and CA12I | 5,919 runs. CA12I's three strict engines allocate 73.02, 102.43 and 85.31 MB with either `join` of the runtime |
| 1 | `ca11c/run.py check` | 7,579 runs, 61 counts |
| 1 | `ca11f/resume.py check` | 19 requests written by hand and 1,593 others |
| 1 | `ca11j/frozen.py` | Ten strict engines allocate the same with either `join`. The two that use the runtime's fall from 20.76 and 73.03 MB to 0.14. On the tree before this change it fails, and names the eight engines of CA10J, CA11C, CA11F and CA11H |
| 2 | `check.sh`, all seven parts, on change 1's first part with the patch | Passed |
| 2 | `check.sh modules`, with the check of the interface | Passed: 65 sources |
| 2 | `ca11d/run.py` | 765 runs |
| 2 | `ca10a/run.sh`, `ca10b/check.sh`, `ca10e/check.sh`, `ca11e/prices.py record` | Passed. CA11E's `closure.txt` has four lines more, one `Kics.Outcome` for each root |
| 2 | `caf2/run.sh roots` on the moved modules, those of CA10A and CA11A that changed, and CA11D's six core modules | Exit 0, 18 roots |
| 2, merged with main | `ca12a/layers.py record` | Six lines more in its `closure.txt`, `Kics.Outcome` for each root. Codex found this on #553 |
| 3 | `gate.py check --base origin/main` | Passed: 128 core roots, 16 support roots, 198 modules reached. `Agda.Builtin.Strict` is used by `CA10F.Program` and `CA11F.Program` alone |
| 3 | Control: `Program` back in `ca11f/`, with its line | Refused: "an audited module lies under src/ or clients/" |
| 3 | Control: `CA11F.Meaning` imports `CA11F.Program` | Refused: "is core and imports CA11F.Program, which is executable support" |
| 3 | `ca11f/resume.py check`, `support` | 1,612 runs; the same imports as before the move, with `CA11B.Strict` from change 1 |
| 4 | `ca11j/engines.py` | 1,229 runs on five names for four engines. First answer of `triangle 128`: 20.76 MB (list) and 73.02 (trie) when strict, 0.13 when waiting |
| 5 | `ca11j/engines.py` | 1,719 runs on seven names for six engines. First answer of `triangle 128` with compressed paths: 76.27 MB when strict, 0.13 when waiting |
| 5, after [the review through #553](../REVIEW-AGDA-THROUGH-553.md), section 2 | `CA11J.Controls`: to the list and back, on a cut run that has found answers twice, with either `join` | Accepted. With the wrong copy named, Agda refuses it: UnequalTerms |
| 5 | `check.sh`, all seven parts; `gate.py check`; `ca11j/frozen.py` | All passed. The probe covers 14 strict engines, which are as strict as before |
| 6 | `Coverage`, `Agreement` and CA12F's modules, on change 5 merged with CA12E, CA12F and CA12H | Accepted |
| 6 | `ca12f/faults.sh` | Both faults accepted by replay, refused in `Coverage` at `slotted` |
| 6 | `ca12f/arity.py` | The counts of its formula at arities 1 to 16, with the library's `derive` |
| 6 | CA13F's fault `inlined` (at `21aac6d5`) on a copy | Accepted by replay, refused in `Agreement` at `rebound`. The whole check of #500 accepted it |
| 6 | `ca12h/replay.sh` | All four faults as recorded: both shifted uses are accepted by replay and refused in `Agreement` |
| 6 | `check.sh`, all seven parts, in four runs | Passed |
| 6 | `gate.py check`, with lines for CA12E, CA12F, CA12H and `Link.Spine` | Passed: 153 core roots, 17 support roots, 224 modules reached |
| 6 | `ca10a/run.sh`, `ca10b/check.sh`, `ca10e/check.sh`, `ca11e/prices.py record` | Passed. Their records of imports name `Link.Spine` for each root that reaches `Link.Derive` |
| 6, merged with CA13F (#549) | `ca13f/replay.sh` | All nine parts as expected, on the changed shared examples |
| 6, merged with CA13I (#537) | `ca13i/cache.py record` | Passed. Its `closure.txt` has four lines more, `Kics.Outcome` for each root, since change 2 landed after it |
| 6, on Tim's condition of 24 December that the strict `join` is safe | `ca11j/deep.py` | 52 requests. Paths of 10^4 choices with the list and 10^6 with the trie; at most 64 MB of stack. The one run that stops is the first answer of a full tree with 2^40 answers and the strict `join` |
| 7 | `gate.py check` on main at `8165e175` with changes 2 to 6 and lines for CA12A, B, C, D, G, I and CA13B, C, D, E, G, H, I | One finding: `CA13B.Controls`, which is core, imports `CA11C.Workloads`, listed as support. 225 core roots and 22 support roots, 301 modules reached |
| 7 | `CA11C.Workloads` is core now | It was support only because no proof used it (REPORT-CA11C), and it meets the core's rules. The next full audit passed: 226 core roots, 21 support roots, 301 modules |
| 7 | `check.sh roots` with an empty comparison base, and with one that doesn't exist | Exit 2, no verdict |
| 7 | `change_routes.py --self-test` | Passed. A change of the inventory alone runs the Agda jobs |
| 7 | Lines for CA13A and CA13F. CA13F's five probes are now part of their faults' patches | No kind fits them: they are safe modules that hold only on a copy with a fault. The gate's rules are unchanged. `ca13f/replay.sh`: all nine parts as expected |
| 7 | `gate.py check` on main with CA13A and CA13F, and all changes to here | Passed: 244 core roots, 22 support roots, 320 modules reached |
| 7, its first run on GitHub | Part `roots` ended with 2, no verdict: the collector's toolchain didn't build | `agda/caf2/` and `agda/caf3/toolchain.nix` told GHC to write to `/build`, which exists only in Nix's sandbox. Nix falls back to building without one where it may not make it, which I take to be the case on GitHub's machines. With the sandbox switched off and `/build` blocked, the two programs fail here as well. They write to `$NIX_BUILD_TOP` now, and build in both ways |
| 7 | `gate.py` prints the end of what a failed collector said | The run above quoted only its last line, which didn't name the cause |
| 8 | `CA11J.RoundsControls` and `test/refused/CA11J/OtherRound` | Accepted, and refused with UnequalTerms (`5 != 2`): the (2,0) of price 3 is the sixth answer of the engine and not the third |
| 8, first version | `ca11j/engines.py`, and GHC's profile of `triangle 96` | All results right, but 57,617,520 steps of comparing identifiers against 19,205,840 of the reference: each request ran three times |
| 8 | `ca11j/engines.py` | 1,719 runs of the engines as before. 563 runs by rounds gave what an account without a search expects. An answer of price 16 beside trees of 2^40 leaves: 158 ms, 473 bytes for each transition |
| 8 | Four faults put into a copy of `CA11J.Rounds`, one at a time | All noticed: a growing step, `exhausted` said too early, answers in the wrong order, and `more` no longer opaque (1,113 bytes) |
| 8, after the review of #584 | `CA11J.RoundsControls`: `idle`, `complete-but-cut`, `seen-to-be-complete` | Accepted. A quota of 0 leaves the session as it was, and a client with the only answer still reads `cut` |
| 8, after the review of #584 | `ca11j/engines.py`, new part 5: GHC counts the transitions of one request | 2,047 for a client of the answers, of the session, and of both, as the tree has. 6,141 with a copy of `more` that isn't opaque. The other parts as before |
| 9 | `CA11J.StreamsControls` and `test/refused/CA11J/CutUntold` | Accepted, and refused with UnequalTerms (`cut != exhausted`) |
| 9 | `ca11j/engines.py` | 3,244 runs on ten names, streams included, print what an account without a search expects. First answer of `triangle 128` with 0.13 MB allocated, with each store. Live data as in REPORT-CA11J, section 7 |
| 9, a first version of its last part | The answers of `triangle 256` were counted and not read | 43 MB live with the stream, 39 and 45 with the engines. The part now reads every number, as CA13A's measurement did |
| 9, merged with the last form of change 8 | `ca11j/engines.py` | All six parts passed |
| 8, after CA17F | `ca11j/engines.py`, part 5 at `-O0`, with exact numbers | 2,047 for the three right clients. 6,141 for the one without `opaque`, 4,094 for the one that names the result in a `let`. All other parts passed |
| 8, after CA17F | The same with the earlier flags | It fails, as it should: the client with a `let` shows 2,047, so the earlier count could not see it |
| 10 | `CA11J.RoundsStoresControls` and `test/refused/CA11J/OtherStore` | Accepted, and refused with UnequalTerms: a session with the list where one with compressed paths is due |
| 10, a first version of the controls | A closed `its-place`, as in `CA11J.RoundsControls`, for the compressed store | Agda used up the memory on it. It is left out: `to-engine-in` keeps the source derivation for every program, and by `CA11D.Maps` there is only one such map |
| 10 | `ca11j/engines.py` | All parts passed. 1,126 runs by rounds, half with each store, gave what an account without a search or a store expects. One request makes its 2,047 transitions once with either store. 473 and 854 bytes for each transition |
| 11 | `CA11J.RoundsCountedCertified`, `CA11J.RoundsCountedControls` | Accepted. All statements hold for every tree, first limit, store and list of requests |
| 11 | `test/refused/CA11J/FromTheQuota` | Refused with UnequalTerms: a client that saves its quota finds the search over, and an answer is lost |
| 11 | `ca11j/counted.py` | 725 runs gave the answers, numbers and status of a model without a store. GHC counts as many transitions for the counted request as for `more-in` (511 and 472), and the saved ones once more for each resumption, for all four pairs of stores |
