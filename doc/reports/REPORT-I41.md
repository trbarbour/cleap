# Report: step I41 (can the generated lists of several Lean changes be written together?)

25 December 2026 · Claude for Timothy Barbour · Brief: "I41" in `doc/TASK-LEAN-AFTER-625.md` · Scripts and data `scripts/i41/` · Trace `doc/trace/I41.md` · Base: `c353322ba229bb862f5ac0eda121e833d5f614bd`

Offline only. No rule, workflow, check or common script is changed, and nothing was landed or pushed to a queue. Every tree was made in a scratch clone.

## 1. Answer

**Yes, for exactly two files, and under the conditions of section 4.** Joining #632, #634, #636 and #639 on one base and writing the two lists once gives the same files, byte for byte, as merging them one after another with a run of the generator after each. That holds in all 24 orders. The joined tree passes the full build, the audit, the coverage check and all self-tests.

The anchor is real history. The joined tree of #632 and #634 is **the very tree that `main` had** when the two had landed one after the other, and CI passed on it.

| Question | Result |
| --- | --- |
| Smallest whitelist | `Audit/InventoryExamples.lean` and `Cleap/Bridge/AuditAllImports.lean`. Each pair of the four conflicts in both, and in nothing else. The brief names only the first |
| Can writing the lists again hide a loss? | **Yes.** A whole change can be dropped and the generator stays content. Only a comparison with the reviewed heads finds it (section 5) |
| Gain on the last two days | Queue time falls by 47 of 526 minutes on 24 December and by 24 of 805 on 25 December, beyond what batches of two save without it (section 6) |
| Extra cost for a batch | about 7 seconds: one run of the generator and one comparison |

**Recommendation: don't change the rule during the pilot.** It is safe to build, but on the newest day it would have saved 3% of the queue's time. Put it to Tim after the five batches that are left, as one change to `scripts/batch_pilot.py` with the seven conditions of section 7. It is worth more on days when many Lean changes wait together.

## 2. The four changes on one base

**Base:** `07edb7d1`, `main` just before #632 landed. **Heads:** the ones that were reviewed, before the queue refreshed them: `78290d2c` (#632), `2dba9e5d` (#634), `c13135cf` (#636), `5a86b22b` (#639). They are in the history, so nothing here is reconstructed by hand.

**Dependencies.** None of the four imports a module of another. #636 and #639 both import `M29Range` and `M21Client`, which stood in the base. In reality #635 landed between #634 and #636, and #637 and #633 between #636 and #639. None of the four needs those: they build without them.

Two constructions that share no merge step:

- **`union`**: each change's own files, laid on the base together, then one run of the generator. Each path has one owner, so there is no order to choose.
- **`serial`**: each exact head merged by git in turn, the generator run after each. These are the commits that a landing would have.

| Changes | Orders | Different trees | Equal to the union | Lines added to the lists, each with one owner |
| --- | ---: | ---: | --- | ---: |
| each of the six pairs | 2 | 1 | yes | 8 or 10 |
| all four | 24 | 1 | yes, `e0accfba19d4` | 18 |

**Whose line is it?** Each line that comes or goes must be caused by exactly one member by itself, and that member must bring the entry file that the line names. #632, #636 and #639 own two lines in each list, #634 three. Nothing is left over.

**A second run** of the generator changes nothing, in every tree above.

**Full checks on the joined tree of all four**, from an empty build directory on 4 cores with Lean 4.36.0. All passed: `lake build --wfail` (19 minutes), `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the import, source, forbidden-word, guard-order, classical, compatibility and trace scripts, and `scripts/test-checks.sh` a, b, c and d. For #632 with #634 the evidence is CI's own: [run 51802345843](https://github.com/trbarbour/cleap/actions/runs/51802345843) before the landing and 51803457384 after it. The other five pairs weren't compiled.

## 3. Why two files and no more

A path may be on the whitelist only if its whole text follows from other files.

| Generated file | On the list? | Reason |
| --- | --- | --- |
| `Audit/InventoryExamples.lean` | yes | the entry files, sorted |
| `Cleap/Bridge/AuditAllImports.lean` | yes | the entry files and the import graph |
| `Cleap/Bridge/E5Fixtures.lean` | no | also purely generated, but it changes only with a registration fixture, which is audit input. No pair of Lean changes in either day shared it |
| `E3CompanyV5.lean`, `E3CompanyV7.lean` | no | another generator writes them, from the hand-written `CleapTests.lean`. They kept 11 pairs apart in the two days |
| `Audit/Library.lean`, `CleapTests.lean` | no | written by hand |

**One catch: the generator reads the old lists' imports.** It takes the import graph from the tree before it writes, and the two lists are part of that graph. From the base's lists, one member's, both sides' lines unsorted, empty files, or git's conflict markers, it writes the right text at once. From lists that import something foreign (`Cleap.Bridge.AuditAll`), the first run writes a wrong `AuditAllImports` and says so. So the lists must be put back to the base's before the run, as `serial` does, and the run must be followed by a check.

## 4. What must stay apart

Each made-up change was refused for the reason in the table. The last column says whether today's text merge and a run of the generator would have shown anything by themselves.

| Change | Refused because | Git or the generator would say so |
| --- | --- | --- |
| an extra import written by hand into the list | its own lists aren't what the generator writes | no |
| a reason altered in the list only | the same | no |
| an entry whose lines were never generated | the same | no |
| a module without its entry | the generator complains of its own head | yes |
| an entry for a module of another category | the generator complains of its own head | yes |
| the same module and entry from two changes, byte for byte | two members change one path | no |
| the generator: `Audit/Inventory.lean` | it changes the generator | no |
| the generator: `Cleap/Category.lean` | it changes the generator | no |
| an audit policy: `Cleap/Bridge/AuditAll.lean` | rule 5 tests it alone | no |
| a new registration fixture | it changes a third generated list | no |
| two edits of one source, which git merges | two members change one path | no |
| an edit of a module that the other change imports | one rebuilds a module that the other changes | no |
| **#633**, as it was reviewed | it changes the generator, and rule 5 tests it alone: `Audit/Library.lean` | - |

- **An owner must be unique even where git sees no conflict.** Two changes that add the same bytes merge silently, and nobody can say whose entry it is.
- **The generator is wider than the audit's files.** Its program also imports `Cleap/Category.lean`, which rule 5 doesn't class as audit policy. The live tool lands such a change alone only because an edit there rebuilds 781 modules (the threshold is 250). So the study reads the generator's files from its imports and doesn't list them.
- **The base's own generator is run**, never a member's. No code of a change runs, which is sound because a change to the generator is refused.

## 5. A change that got lost

The generator only asks whether lists and files agree. Drop a module together with its entry, and they agree again.

| Missing or changed in the joined tree | Generator's complaints | Found by comparing |
| --- | ---: | --- |
| #639 dropped whole, with its entries | 0 | yes |
| #639's module and test dropped, with their entries | 0 | yes |
| one theorem renamed in #639's module | 0 | yes |
| the reason in #639's entry shortened | 0 | yes |
| one of #639's scripts dropped | 0 | yes |
| a file, or a module with its entry, that nobody adds | 0 | yes |

**The comparison (`faults`)** asks of the finished tree, however it was made:

1. Every path that a reviewed change alters, but for the two lists, holds that change's exact content and mode, as it lands on this base by itself. A deleted path is gone.
2. No other path differs from the base, but for the two lists.
3. The lists are what the generator writes, and each of their new lines has its one owner.

**The live tool doesn't have this check.** Its `exactly` compares the *names* of the changed paths. That is enough today, because git makes the whole tree. It answers "yes" to the joined tree in which a theorem was renamed. As soon as a program writes into the tree, contents must be compared.

## 6. How often it would help

Replayed with I36's scheduler and clock on two recorded days, with never Lean and Agda together. The two questions are kept apart: may the two lists be shared, and must four changes be ready or are two enough? Tim approved two for the pilot's last five batches at 20:07 UTC. The table assumes that a further member costs nothing, as the first batches showed, and that nothing fails.

| | 24 December: 73 changes, 33 Lean only | | | 25 December: 79 changes, 35 Lean only | | |
| --- | ---: | ---: | --- | ---: | ---: | --- |
| **Rule** | **Lean batches (changes)** | **Queue busy, min** | **Median wait, all / Lean** | **Lean batches (changes)** | **Queue busy, min** | **Median wait, all / Lean** |
| one at a time | 0 | 687 | 138 / 171 | 0 | 906 | 58 / 44 |
| four ready, lists apart | 3 (6) | 526 | 40 / 49 | 0 | 831 | 25 / 20 |
| two ready, lists apart | 3 (6) | 526 | 39 / 46 | 1 (2) | 805 | 25 / 20 |
| four ready, lists shared | 5 (14) | 495 | 30 / 37 | 1 (2) | 823 | 25 / 20 |
| two ready, lists shared | 5 (14) | 479 | 29 / 32 | 3 (7) | 781 | 24 / 19 |

- **Sharing the lists saves 47 and 24 minutes of queue time** when two are enough, and 31 and 8 when four must be ready.
- **The threshold alone** saves 0 and 26 minutes. On 25 December the queue was short, and there the two changes need each other: neither makes more than one Lean batch by itself.
- **21 Lean changes on each day needn't be tested alone.** The pairs of these that waited together and may share a run rise from 35 to 103, and from 12 to 26. The other 12 and 14 touch the audit, workflows or modules near the root, and sharing lists does nothing for them.
- What then still separates such Lean changes: on 24 December mostly the company list `E3CompanyV5.lean` (10 pairs of 13), on 25 December mostly that one builds on another's module (11 of 12).
- **At 60 seconds for each further member** the savings from sharing are 41 and 13 minutes. **At 2% failing changes** they are 44 and 22, at 10% 11 and 16 (means of 100 draws), and at 10% the median wait on 24 December no longer falls. All tables: `scripts/i41/opportunity.md`.

**Limits.** Arrivals are taken as they were; faster landings might bring the next ones sooner. A batch's run is modelled: the longest member's run and all of the others' extra building. No Lean batch with more than one list-changing member has run in CI.

**Costs.** One run of the generator with its checks and a second run takes 3.1 seconds, the comparison with four reviewed heads 3.6. Building the generator takes about 10 seconds, once for each version of it. A tree of a half that is tested again needs its own run.

## 7. What stands in the way of landing and of taking back

**Landing.** The merge itself stays as atomic as it is: one merge of one pull request with a pinned head, and one integrator, because GitHub documents no more. New would be that the tested commit holds bytes that no reviewed head has. For the live tool that means:

1. `build` calls every conflict final. It would have to accept one in exactly the two lists, and write them in the merge commit itself.
2. `why_apart` refuses a common file, and `why_alone` a conflict with `main` or a list that git leaves out of order. Both would exempt the two lists.
3. Each member's own lists must be the generator's. Its own green run shows that already (`lake exe inventory` in job `imports`).
4. A member that touches any file of the generator goes alone, read from the imports.
5. `exactly` must compare contents, as `faults` does.
6. The lists are written by `main`'s generator, from `main`'s lists, and checked by a second run. CI's job `imports` then checks them again in the batch's own run.
7. A half of a red batch is made anew from the unchanged heads. The same base and members always give the same commit (tested), so a restart finds its branch again.

The integrator's machine then needs Lean while it forms a batch. `integrate.py` needs it already for such refreshes. Each reviewed head stays an ancestor of the landing (tested), which is what lets GitHub show the members of today's batches as merged.

**Taking back**, on the trees alone:

| What is taken back | git's conflicts | After a run of the generator |
| --- | --- | --- |
| the whole landing, while it is `main`'s tip | none | exactly the base |
| the whole landing of three, after #639 landed on it | the two lists | exactly the base with #639 |
| #632, #634 or #636 alone out of the four | the two lists | exactly the other three joined |
| #639, the last member, alone | none | exactly the other three joined |

So any member can be taken back, but **GitHub's "Revert" button can't do it once another Lean change has landed**: somebody must run the generator. That isn't new. Taking back one Lean change that landed alone meets the same conflict today. A revert goes through the queue like any change, with CI on its own tree. The trees after a revert weren't compiled here.

## 8. To repeat

    export PATH=<Lean 4.36.0>/bin:$PATH
    python3 scripts/i41/test_i41.py              18 tests, five minutes
    python3 scripts/i41/reconstruct.py           sections 2 to 5 and 7, a quarter of an hour
    python3 scripts/i41/opportunity.py           section 6, a minute, no Lean and no network
    python3 scripts/i41/reconstruct.py --heads CLONE BRANCH      the joined commit, for a full build

The output is kept in `scripts/i41/tables.md` and `opportunity.md`.

**What is trusted:** git, the base's generator, I29's way of running it, I36's scheduler and clock, and GitHub's record of the two days. **What I didn't do:** no batch ran on GitHub, five pairs and the reverted trees weren't compiled, and only changes of one day were joined.
