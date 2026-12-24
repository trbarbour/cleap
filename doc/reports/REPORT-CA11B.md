# Report: step CA11B (what a demand costs, measured against a stable strict join)

24 December 2026 · Claude for Timothy Barbour · Brief [CA11B](../TASK-AGDA-AFTER-474.md#ca11b) · Trace [CA11B](../trace/CA11B.md) · Base `fed85041` · Sources [`agda/clients/CA11B/`](../../agda/clients/CA11B), [`agda/test/refused/CA11B/`](../../agda/test/refused/CA11B), [`agda/ca11b/`](../../agda/ca11b)

## 1. Answer

**The strict join now has a copy of its own, and it stays strict when the runtime's `join` is replaced.** Without it the control is lost silently: on a copy with only the runtime changed, all 3,024 runs of CA10J's check still pass, although both of its "strict" searches then wait.

**All searches return the same outcome,** proved for every finite tree, decision state and fuel, with both stores.

**The waiting join never enters more of the tree, and often far less.** What it saves depends on where the answer or the cut stands.

| The client asks for | Waiting join, against the strict one |
| --- | --- |
| The status, after a cheap cut on the left | 19 nodes in place of 262,179; 5 ms in place of 84 |
| The same with the sides exchanged | All but 17 nodes. It is still faster (50 ms against 87), since it builds no lists |
| The first answer, when it comes early | 2 nodes; 4 ms against 86 |
| The first answer after 2^17 failures, or none at all | Every node. Somewhat faster (50 against 62 ms) |
| All answers, and the status last | Every node. **On a branching tree it holds twice the memory** (section 5) |
| The status first, then all answers | Every node. About the same memory and time |

**One earlier conclusion needs a qualification.** CA10J reported that memory stays flat when answers are read first. That holds for its workload, which is a chain or close to one. On a full binary tree the statuses that nobody has asked for yet pile up: 67 MB against 34 at 2^18 leaves.

**Recommendation:** make the runtime's `join` wait, in two separate changes, with the strict reference first (section 6). Whether to do it is Tim's decision.

## 2. What is proved

| Fact | Name |
| --- | --- |
| The reference returns the runtime's outcome from every decision state, with the list | `Reference.strict-same` |
| The same with the trie, from related states | `Reference.strictᵗ-same` |
| Six combinations of store and join have one outcome: ordered answers and status, also after a cut | `Agreement.one-outcome` |
| So any function of an outcome is the same for any two | `Agreement.any-client` |
| In a model that counts nodes entered, neither the status nor the first k answers cost more than all | `Work.status-most`, `first-most` |
| An exhausted status costs all | `Work.exhausted-costs-all` |
| Asking for more answers than there are costs all, so showing that there is none does | `Work.none-left-costs-all` |
| At an open choice whose left side is cut, the status costs nothing on the right | `Work.cut-left-skips` |

[`Strict`](../../agda/clients/CA11B/Strict.agda) doesn't bring the runtime's `join` into scope. **To Agda the joins are equal by `refl`, so no type can say that one of them is strict.** That is why the rest of this report is about emitted code and observation.

**Two shortcuts that look right and aren't.** A join that stops at a cut on the left has the right status and loses answers. One with the sides exchanged has the right status and number. `HastyCut` and `CrossedSides` are refused for these, and `CutRightSaves` for the claim that a cut on the right saves work. Each file has an accepted twin.

## 3. What the compilers do

`demand.py check` reads both compilers' output and fails if they disagree.

| Join | Agda's Haskell | GHC's own demand signature |
| --- | --- | --- |
| Reference, and the runtime's of today | `case` on both outcomes | `<1!…><1!…>`: both always used |
| CA10C's `postpone` | no `case` | `<L…><L…>`: perhaps not used |

**The compiler does short-circuit.** `both cut _ = cut` compiles to a `case` on the first status alone. With the waiting join the right side is then never entered. With the strict one, the same `both` is reached only after both sides are finished.

**This was counted, not only read.** A second driver wraps each part of the tree with a note that it was entered. For 8,280 runs the output and the notes were those of a Python account that shares no code with the study. Its rule is short: every search walks the tree from left to right, the status needs the walk up to the first cut, and an answer needs it up to that answer. In the 8,064 small cases the order of the notes was compared too. The store changes none of the counts. The proved model agrees with the same account in 384 cases.

## 4. Measurements

**Trees.** Each shape puts a cheap side beside one with 2^17 leaves. All choices have fresh identifiers split from a supply as the generator does it, and exactly enough fuel for the expensive side. `triangle` and `upTo` are the generated programs of CA10F. The drivers print piece by piece, so the order of a client's demands is fixed by the output.

Elapsed medians in ms of seven interleaved samples after one warm-up, with ranges. Starting the program takes about 4 ms of each. CPU time is in the recorded file and differs little.

| Tree, demand | Nodes entered: strict / waiting | List, strict | List, waiting | Trie, strict | Trie, waiting |
| --- | --- | --- | --- | --- | --- |
| cut left 17, fuel 18, status | 262,179 / 19 | 84 (72–99) | 4.9 (3.9–5.1) | 66 (60–76) | 4.2 (4.1–5.1) |
| cut left 17, fuel 18, first 1 | 262,179 / 54 | 81 (72–104) | 4.6 (4.1–4.9) | 68 (65–86) | 4.6 (4.0–5.0) |
| cut left 17, fuel 18, values, then status | 262,179 / 262,179 | 162 (141–210) | 185 (154–219) | 155 (124–188) | 156 (130–199) |
| cut left 17, fuel 18, status, then rendering | 262,179 / 262,179 | 211 (193–256) | 157 (124–171) | 186 (159–244) | 138 (100–148) |
| cut right 17, fuel 18, status | 262,179 / 262,162 | 87 (77–97) | 50 (47–65) | 72 (60–88) | 31 (28–46) |
| cut right 17, fuel 18, first 1 | 262,179 / 19 | 92 (79–104) | 4.6 (4.1–7.2) | 67 (60–90) | 4.6 (4.0–5.5) |
| cut right 17, fuel 18, values, then status | 262,179 / 262,179 | 161 (144–195) | 188 (175–232) | 139 (127–178) | 166 (141–205) |
| cut right 17, fuel 18, status, then rendering | 262,179 / 262,179 | 202 (184–250) | 239 (208–251) | 208 (170–273) | 234 (180–272) |
| early 17, fuel 18, first 1 | 262,145 / 2 | 86 (74–103) | 4.1 (3.5–4.7) | 70 (61–94) | 4.2 (3.4–4.9) |
| early 17, fuel 18, first 1000 | 262,145 / 2,009 | 88 (78–108) | 6.5 (5.8–7.8) | 72 (61–78) | 6.4 (5.2–7.8) |
| late 17, fuel 18, first 1 | 262,145 / 262,145 | 62 (59–68) | 50 (45–60) | 44 (40–51) | 27 (24–37) |
| late 17, fuel 18, status | 262,145 / 262,145 | 63 (57–84) | 48 (44–65) | 44 (38–61) | 27 (24–34) |
| no answer 17, fuel 18, first 1 | 524,287 / 524,287 | 150 (113–157) | 92 (86–112) | 94 (75–100) | 53 (44–63) |
| full 17, fuel 18, status | 524,287 / 524,287 | 207 (171–247) | 98 (91–124) | 150 (124–166) | 55 (48–65) |
| full 17, fuel 18, values, then status | 524,287 / 524,287 | 338 (294–382) | 386 (324–452) | 295 (246–334) | 334 (278–420) |
| full 17, fuel 18, status, then rendering | 524,287 / 524,287 | 435 (383–489) | 430 (363–491) | 386 (318–430) | 411 (344–622) |
| triangle 128, fuel 129, status | 25,153 / 25,153 | 331 (275–354) | 306 (280–372) | 48 (39–64) | 36 (29–45) |
| triangle 128, fuel 129, first 1 | 25,153 / 4 | 310 (276–356) | 4.7 (3.9–5.4) | 48 (42–73) | 4.7 (4.0–7.1) |
| triangle 128, fuel 129, values, then status | 25,153 / 25,153 | 318 (302–402) | 290 (278–389) | 65 (51–115) | 35 (26–51) |
| triangle 128, fuel 129, status, then rendering | 25,153 / 25,153 | 374 (323–409) | 317 (296–423) | 68 (60–93) | 72 (61–89) |
| triangle 128, fuel 64, status | 6,241 / 129 | 35 (32–42) | 5.3 (4.1–5.7) | 19 (15–32) | 4.7 (3.9–5.9) |
| triangle 128, fuel 64, first 1 | 6,241 / 4 | 37 (32–45) | 5.0 (4.1–5.5) | 17 (15–22) | 4.9 (4.0–5.2) |
| triangle 128, fuel 64, values, then status | 6,241 / 6,241 | 45 (38–48) | 32 (26–35) | 27 (20–37) | 12 (9–14) |
| triangle 128, fuel 64, status, then rendering | 6,241 / 6,241 | 47 (40–60) | 26 (26–37) | 24 (21–35) | 13 (10–14) |
| upTo 1500, fuel 1500, status | 3,001 / 3,001 | 5509 (4905–6504) | 4929 (4760–6106) | 94 (85–156) | 38 (33–44) |
| upTo 1500, fuel 1500, first 1 | 3,001 / 2 | 4947 (4816–5639) | 4.1 (4.0–5.2) | 128 (83–137) | 4.5 (3.9–5.2) |
| upTo 1500, fuel 1500, values, then status | 3,001 / 3,001 | 5441 (4899–5699) | 4870 (4729–5116) | 160 (143–212) | 48 (42–65) |
| upTo 1500, fuel 1500, status, then rendering | 3,001 / 3,001 | 5575 (5212–5727) | 4964 (4856–5639) | 192 (148–237) | 200 (159–300) |

| Peak live memory, MB (allocated, MB) | List, strict | List, waiting | Trie, strict | Trie, waiting |
| --- | --- | --- | --- | --- |
| cut left 17, fuel 18, status | 15.08 (69.3) | 0.07 (0.1) | 15.52 (93.6) | 0.07 (0.1) |
| early 17, fuel 18, first 1 | 15.05 (69.3) | 0.05 (0.1) | 16.30 (93.6) | 0.05 (0.1) |
| full 17, fuel 18, status | 23.85 (138.5) | 0.07 (163.7) | 31.05 (187.1) | 0.08 (212.2) |
| full 17, fuel 18, values, then status | 34.37 (300.0) | 67.52 (331.5) | 32.28 (348.5) | 68.13 (380.0) |
| full 17, fuel 18, status, then rendering | 34.55 (960.5) | 38.09 (992.0) | 31.02 (1009.0) | 39.23 (1040.5) |
| triangle 128, fuel 129, values, then status | 10.46 (28.5) | 2.11 (29.5) | 8.99 (80.8) | 2.39 (81.8) |
| triangle 128, fuel 129, status, then rendering | 10.39 (51.5) | 9.87 (52.5) | 8.97 (103.7) | 9.67 (104.7) |
| upTo 1500, fuel 1500, values, then status | 27.20 (88.0) | 0.41 (86.9) | 27.20 (249.7) | 0.47 (248.7) |
| upTo 1500, fuel 1500, status, then rendering | 27.13 (91.3) | 27.16 (90.3) | 27.13 (253.1) | 27.16 (252.1) |

- **Every demand of the brief** is in [`measured.txt`](../../agda/ca11b/recorded/measured.txt), for all six shapes and four generated requests, with CPU, allocation and the memory held. Every sample is in [`samples.csv`](../../agda/ca11b/recorded/samples.csv). No run reached the limits of 60 s and 4 GB.
- **The status alone is cheaper even when every node is entered,** 1.3 to 2.8 times on the shapes. The strict join builds both lists on the way, and the waiting one never does.
- **The reference costs what today's runtime does.** The median ratio of the two in the same round is between 0.87 and 1.12 on ten requests with each store, with no direction. Allocation is equal.
- **Allocation** is up to 30% higher with the waiting join on the small shapes, and equal within 4% on the generated programs where both enter every node.

## 5. Space, and clients that ask for the status first

**Reading all answers and then the status costs more with the waiting join on branching trees.** I had predicted the opposite, in a commit before the first measurement. The peak on the full tree, as it doubles:

| Leaves | Status first: strict / waiting | Status last: strict / waiting | Status never asked: strict / waiting |
| --- | --- | --- | --- |
| 2^14 | 2.0 / 2.5 | 2.0 / 3.4 | 1.9 / 0.04 |
| 2^16 | 6.7 / 9.8 | 8.6 / 15.4 | 6.8 / 0.07 |
| 2^18 | 34.6 / 38.1 | 34.4 / 67.5 | 34.3 / 0.07 |

(MB, with the list. The trie is alike: [`memory.txt`](../../agda/ca11b/recorded/memory.txt).)

**The cause is the status that is still to be computed.** While the answers are read, each choice leaves behind a `both` whose two statuses nobody has asked for. The last column shows it: the same answers are read, the status isn't asked for, and memory stays flat. In time the median of the paired rounds is 10% to 22% worse for the shapes with answers on the bushy side, slower in 5 to 7 of 7 rounds. The ranges overlap.

**Chains don't show this.** They leave one status for each step, and there are few steps. For `upTo 1500` the peak falls from 27.2 to 0.4 MB, and for `triangle 128` from 10.5 to 2.1. That is what CA10J saw.

**Status first:** I found no regression that the clock can show. The medians of the paired rounds lie between 0.85 and 1.10 of the strict join's time where the search is exhausted or cut on the right. Memory is up to a quarter higher on the bushy trees and equal for `upTo`. CA10J's 10% and 16% are of the same size and stay unexplained. After a cut on the left this client gains: 157 against 211 ms, and 0.07 against 15 MB.

**What a client can do.** Ask for the status first if it is wanted at all, or not at all. A list that ends with its own status would let one pass give both without the pile. I haven't built or tested that.

## 6. The proposed migration

Two patches, to be applied under `agda/` in this order. Neither is applied here.

1. **[`1-freeze.patch`](../../agda/ca11b/1-freeze.patch)** makes CA10J's strict searches the reference. Behaviour is unchanged. Three files.
2. **[`2-join.patch`](../../agda/ca11b/2-join.patch)** changes the runtime's `join`, and 28 lines of CA10B's record of what compiled runs evaluate. I derived those lines from the walk of each tree, by a rule that first had to reproduce all 36 recorded lines of CA10B's own waiting search. The changed program then agreed with them.

**The store stays a separate choice.** Neither patch touches it, and CA10J's four-way driver keeps all combinations. To go back, reverse the second patch and keep the first.

**Which scripts assume the old join.** I ran the scripts of CA10B, C, D, E, F and J, `check.sh` and CAF2's audit on a copy with only the runtime changed, and those of CA9A, CA9B, CA10A and CA10G too on a copy with both patches. The timing modes I only read.

| Script | What happens | After both patches |
| --- | --- | --- |
| `ca10j/joint.py check`, `measure`, `printed`, `profile` | **Pass, with the strict control gone** | Control kept |
| `ca10b/check.sh` | Fails at the first record, `Lbs1` | Passes |
| `ca10j/joint.py trial` | Refuses to run: the old line isn't there | The same. `demand.py trial` replaces it; drop it |
| `ca10c/run.sh later`, `measure` | By reading: `later` would compare two waiting joins, and the recorded first answers can't be had again | The same. Replay them at `fcaae8ca` |
| `ca10d/measure.py`, `ca10f/run.py measure`, `scripts/measure.py` | By reading: both stores move together, so comparisons hold and old absolute figures don't | The same |
| `ca10c/run.sh check`, `profile`; `ca10d/run.sh`; `ca10e/check.sh`; `ca10f/run.py check`, `roots`; `ca10j/roots.txt` in CAF2 | Pass | Pass |
| `ca9a/run.sh`, `ca9b/check.sh`, `ca10a/run.sh`, `ca10g/closure.sh`, `ca10c/run.sh closure` | Not run | Pass |

**No proof assumes it.** `demand.py trial` applies the patches one at a time to a copy. After each, all 144 modules in the core's mode are accepted, the emitted code is read again, and 8,064 runs are compared: the reference is strict each time, and the runtime's searches change with the second patch.

**Order of replay:** the first patch, `check.sh`, `joint.py check`, the audit of the roots; then the second patch, `demand.py check`, `ca10b/check.sh`, and the same again. The trial needs the runtime as it is today, so run it before the first patch. `demand.py check` accepts either join in the runtime, reads which one it is, and prints it.

## 7. Trust and classes

Following the [audit classes](../ARCHITECTURE.md#agda-audit-classes-and-strictness) of PR 481, as listed in [`roots.txt`](../../agda/ca11b/roots.txt):

| Class | Modules | Checked by |
| --- | --- | --- |
| Verified core | `Strict`, `Engines`, `Reference`, `Agreement`, `Work`, `Trees`, `Controls` | `caf2/run.sh roots`: exit 0 |
| Executable support | `Demands`. It imports the core's `Engines`, `Trees`, `Work`, `CA10F.Workload`, `Kics.Base`, `Kics.Runtime` and `Meaning.Demand`, the client module `Asking`, and the builtins for characters, numbers and strings. **It doesn't use `Agda.Builtin.Strict`** | `check.sh`, and read by hand. It also passed CAF2's core check in an earlier run |
| Neither | The drivers `Main` and `Marked`, for their postulates of input, output and the note | Compiled and run |

No core module imports `Demands`. The proofs rest on Agda's core mode and assume nothing. **That a compiled program enters what the model counts is observed, not proved.** It also trusts Agda's backend, GHC, and the notes, which use `unsafePerformIO`.

## 8. Limits

- One shared virtual machine (Intel Xeon at 2.30 GHz, four cores), Agda 2.8.0.2, GHC 9.12.4 with Agda's `-O`. I claim no difference in time below about 30%.
- The six shapes are written by hand, with the generator's way of naming. In the generated programs a cut on the left occurs in `triangle 128` at fuel 64, where the status takes 129 nodes of 6,241.
- Demand and memory hold for this backend. Without GHC's optimiser they may differ, and I didn't try.
- Peak live memory is from one separate run with frequent collections, which samples and can miss a short peak.

## 9. To repeat it

```
agda/scripts/check.sh
agda/caf2/run.sh roots $(grep -v '^#' agda/ca11b/roots.txt)
nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py check'      # 2 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py trial'      # 4 to 8 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py memory'     # 1 minute
python3 agda/ca11b/demand.py work
nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py measure 7 samples.csv'     # 15 minutes, alone on the machine
```

Run on 24 December, on the base `fed85041` with these files:

| Command | Result |
| --- | --- |
| `check.sh`, all seven parts | Passed, on the real tree and on the copy with both patches |
| `caf2/run.sh roots`, the seven core modules | Exit 0. On the copy also with CA10J's 68 roots: exit 0 |
| `demand.py check` (as the first step of `measure`) | 8,280 runs, 384 cases of the model |
| `demand.py trial` | Passed; [`trial.txt`](../../agda/ca11b/recorded/trial.txt), with these modules on the base `c524fd6a`, whose Agda sources are the same |

I ran the parts of `check.sh` separately. In a first round four checks ran at once, and the machine stopped some compilers for lack of memory. That gave no verdict, so I ran every part that had been stopped again. CI runs `check.sh` alone.
