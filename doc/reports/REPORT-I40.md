# Report: step I40 (what a better grouping of the self-tests would save)

25 December 2026 · Claude for Timothy Barbour · Brief: "I40" in `doc/TASK-LEAN-AFTER-562.md` · Scripts and data `scripts/i40/` · Trace `doc/trace/I40.md` · Base: main `d99d033`

## 1. Answer

**About 11 s of a Lean landing's 440 s of checks, by moving two files.** The gain holds on landings that weren't used to choose the grouping. A complete new division gives 1 or 2 s more and changes 18 files, so I don't recommend that.

| File | from group | to group | Usual time |
| --- | --- | --- | --- |
| `064-E14-derived-twice.sh` | b | a | 25 s |
| `151-I15-hidden-bodies.sh` | a | d | 11 s |

The change is the first line of each file. No check is dropped, no workflow is edited and the machine time stays the same.

**These two moves are superseded.** Tim has approved I39's shorter registration test (25 December). With it, one move does better: `141-CB1-store.sh` from b to c, about 20 s together (section 6). The shorter test alone saves 7 s. Both changes are made by the package that repairs the test. This step changes no test file, and `064` and `151` stay where they are.

**A regrouping alone wouldn't have been worth a landing of its own.** A landing takes the queue about 10 minutes, which 11 s earn back after some 55 Lean landings.

**Why there isn't more to gain:** the longest group is only 25 s above an equal share of the tests. What is left is the difference between machines: within one landing the slowest runs the same work about a third slower than the fastest (0.28 to 0.34 of the usual speed, median). No fixed grouping can foresee which group gets it.

## 2. Data

- **Chosen on** the 27 landings of I37's data whose self-tests ran in four groups (24 and 25 December). They are in `scripts/i37/landings.json.gz`.
- **Judged on** the 18 landings with self-tests after I37's base, up to main `88ac8ed`: 15 of Lean code only, 3 of Lean and Agda. `later.json.gz` holds them. I37's `snapshot.py` wrote it from finished runs.
- **For comparison** the 39 earlier landings with three groups.

**The unit is a file of `scripts/checks.d/`.** Each runs in a process of its own and finds the default targets built. I read all 28. Only two build anything else (`020` the audit's fixtures, `155` the export checker), and each uses it alone. The files with fixed names in `/tmp` are read by the test that writes them. Four files moved between jobs before, with PR 504, and passed. So a file may stand in any group. Every grouping here is checked to hold each file exactly once.

## 3. Model

I37's graph of jobs gives a landing's length. A self-test job is taken as a machine with its own wait for a runner, overhead and speed. The speed is the time that its tests took over what they usually take. A test that moves gets its recorded time, rescaled to the new machine's speed.

Which group gets which machine is chance. So every figure is the mean over all 24 ways, for today's grouping as for the others, and each landing is compared with itself.

What supports it:

- With today's grouping and the machines as they were, it gives back the recorded end of every run (asserted).
- **Slow machines are real.** Two tests in one job are slow or fast together (correlation 0.84). Two in different jobs of one landing aren't (-0.32; it is below 0 because each landing is centred on its own mean).
- **A past change:** from the landings with three groups it foretells 216 s from the build to the last self-test for today's four. Recorded were 228 s, after 282 s with three. The machines were 6% slower in the second period, which explains most of the difference.

## 4. Result

Usual seconds of tests in each group:

| Grouping | a | b | c | d | Files changed |
| --- | --- | --- | --- | --- | --- |
| Today's | 125 | 171 | 156 | 130 | |
| One file moved (`064` b to a) | 150 | 146 | 156 | 130 | 1 |
| **Two files moved** | 139 | 146 | 156 | 141 | 2 |
| Longest first | 146 | 146 | 146 | 145 | 18 |
| Least mean time in training | 146 | 146 | 148 | 143 | 18 |

Seconds saved on the longest chain of a landing's checks:

| Grouping | Training, median | Later landings, median | Later, Lean only: median, mean (range) | Slower than today's in | Worst loss |
| --- | --- | --- | --- | --- | --- |
| One file moved | 8 | 9 | 10, 10.0 (6 to 15) | 12% of draws | 34 |
| **Two files moved** | 8 | 11 | 11, 11.8 (6 to 17) | 10% | 21 |
| Longest first | 9 | 11 | 12, 13.7 (6 to 23) | 15% | 34 |
| Least mean time in training | 9 | 11 | 11, 13.2 (6 to 22) | 14% | 34 |
| Best with hindsight | | 11 | | | 31 |

- A draw is one landing with one way to give the groups to its machines. "Slower" means by more than 1 s, on the same machines. The loss comes when a group that has grown gets the slow machine.
- On the average over the draws no later landing loses with any of the groupings.
- **Lean with Agda: 0 s** in all three, since a part of the Agda study ends last. Agda-only and documentation landings run no self-tests.
- **Machine minutes:** 10.3 for the tests of a landing, in every grouping.
- Checks took 439 s in those 15 landings (410 to 613).

**By the group that ended last** (later landings, two files moved): 13.5 s for b (8 landings), 11.1 s for c (5), 6.8 s for d (2).

**Other training sets.** "Longest first" chosen on the 39 landings with three groups saves 10 s at the median of the later ones. Chosen again before each landing from all before it, it saves 10 s (0 to 24, 40 landings, mixed ones included). So the choice doesn't hang on one period.

## 5. What if

Seconds saved, median, Lean-only landings:

| Change | One moved | Two moved | Longest first |
| --- | --- | --- | --- |
| As recorded | 10 | 11 | 12 |
| Build 72 s shorter (I37) | 10 | 11 | 12 |
| New test of 30 s in group a | -6 | 2 | 0 |
| ... in b | 20 | 21 | 22 |
| ... in c | 5 | 6 | 12 |
| ... in d | 7 | 3 | 1 |
| `050` takes 30 s more | 20 | 21 | 22 |
| `152` takes 30 s more | -6 | 2 | 0 |
| `070` takes 30 s more | 7 | 3 | 0 |
| `063` takes 30 s more | 5 | 6 | 14 |

- **A shorter build changes nothing here,** since the self-tests wait for the build in every grouping. For landings with Agda the gain stays 0.
- **Two moved keeps a gain** at the median in each of the 14 changes that `grouping.py` tries. One moved doesn't, because it fills group a.
- **The groups drift.** The tests that run `lake exe coverage` load the whole library and grow with it: `050` took 86, 96 and 107 s at the median of the three periods, `130` 37, 41 and 52 s, while `152` stayed at 88 to 90 s. Part of the last step is slower machines. They stand mostly in b and c, so today's imbalance will grow, and the two moves with it.

## 6. With I39's shorter registration test

Step I39 has a replacement for two cases of `060-E5-registration.sh`. Tim approved it after these figures were worked out; it wasn't in force when the times were recorded. It takes that file from 68 s to 7 s on a machine that isn't CI's, one run each. In CI the file takes 39 s at the median of the training landings and 46 s in the later ones (32 to 50). I assume the same share there, so 4 s are left of 39. The last column takes twice that share, 8 s.

Seconds saved against today, the 15 later Lean-only landings:

| Gate and grouping | Median, mean (range) | Slower than today in | Worst loss | Median if 8 s are left |
| --- | --- | --- | --- | --- |
| Shorter test alone | 7, 6.1 (0 to 11) | 0% of draws | 0 | 7 |
| **Shorter test, `141` from b to c** | 20, 19.7 (14 to 25) | 0% | 0 | 17 |
| Shorter test, the two moves of section 1 | 20, 21.4 (14 to 29) | 10% | 21 | 20 |
| Shorter test, longest first (16 files moved) | 22, 24.1 (14 to 34) | 8% | 18 | 21 |
| For comparison: today's test, the two moves | 11, 11.8 (6 to 17) | 10% | 21 | |

- **Alone it saves little,** since the file is in group c and group b is the longest. It frees 35 s in c, and `141` (26 s) fills that room. The groups then hold 125, 145, 147 and 130 s.
- **I recommend `141` from b to c,** not the two moves. It is one line, and no draw gets slower, since b shrinks and c stays below its old size.
- **It rests less on the model.** If no machine were slower than another, it would save 19 s at the median (17.9 on average), and the shorter test alone 3 s (8.0).
- **Machine minutes:** 0.6 less for each landing.
- **Lean with Agda:** 0 s, as before.
- These landings aren't the ones that chose the grouping, but the 4 s are an estimate. The first CI run with the replacement will show the real time.

## 7. What the figures can't say

- **If no machine were slower than another,** and each recorded time belonged to its test alone, the two moves would save 1 s at the median (mean 7.7) and longest first 15 s (18.0). The correlation of section 3 speaks against this reading, but it shows how much the size of the gain rests on the model.
- 18 landings are few, and all are of one night.
- No grouping was run. A test could take longer after other tests than before them. I saw no sign: `070` and `120` took 65 and 62 s in their old job and 66 and 64 s in their new one.
- GitHub gives whole seconds.

## 8. Recommendation

1. Move `141` from b to c together with I39's replacement. This is decided and in the hands of another package. Leave `064` and `151` where they are: their moves were for the longer test.
2. Don't divide the tests anew. The 2 s more aren't worth 18 changed files.
3. Put new tests in group a or d, not in b or c.
4. Larger savings lie elsewhere: I37's 72 s in the build job, which I38 examines.

## 9. Commands

```
python3 scripts/i40/grouping.py          # sections 3 to 7, 6 s
python3 scripts/i40/test_i40.py
python3 scripts/i37/snapshot.py 699aec0 88ac8ede scripts/i40/later.json.gz EMPTY.jsonl
MYPYPATH=scripts:scripts/i37:scripts/i40 python3 -m mypy --strict scripts/i40/*.py
```

An empty file stands for the queue's log, which this step doesn't use. The Lean jobs, and the self-tests themselves, are left to CI.
