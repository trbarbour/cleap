# Report: step CA18G (thresholds on trees that stay wide)

25 December 2026 · Claude for Timothy Barbour · Brief [CA18G](../TASK-AGDA-CA18.md#ca18g) · Builds on [CA17C](REPORT-CA17C.md) and [CA17D](REPORT-CA17D.md) · Trace [`doc/trace/CA18G.md`](../trace/CA18G.md) · Base `e246aad5` · Sources [`agda/clients/CA18G/`](../../agda/clients/CA18G), [`agda/test/refused/CA18G/`](../../agda/test/refused/CA18G), [`agda/ca18g/`](../../agda/ca18g)

## 1. Answer

**On a tree that stays wide, a threshold below the width makes the search much slower, and saves little memory.** CA17C warned of this and hadn't timed it. The policy there keeps the subtrees that wait, until more than a threshold wait. From then on it begins each round at the root.

- **With 64 tails of 96 choices** the full run took 715 ms with the threshold 63, and 52 ms with 64. The most that was live fell from 0.54 to 0.11 MB.
- **With 512 tails of 32 choices** it took 180 ms with the threshold 511, and 22 ms with 512. The most that was live fell from 1.40 to 0.26 MB.

**There is a cliff at the width, and nothing gradual.** At the width and above it, the search never changes over and costs about what the search that always keeps costs. One less, and it costs what restarting from the beginning costs.

**It gets worse with the length of the tails, and not with their number.** The visits repeated grow with the square of the length. Tails of 8, 32 and 96 choices made the search visit 5, 17 and 49 times as many nodes.

**In none of the six shapes was restarting measurably faster.** So CA17C's advice stands: an option for clients that must bound the number of subtrees, with the largest threshold that they can afford, and not a default. The answers, their order and the status were the same everywhere, as CA17C proves.

## 2. The smallest example

CA17C's four chains of six choices, side by side. I repeated its two figures on its own tree and on mine.

| Threshold | Transitions |
| ---: | ---: |
| 5 or 4 | 55 |
| 3 | 217 |
| 0 | 221 |

These are closed cases in Agda, by `refl` (`landed-kept`, `landed-again`, `four-chains`).

## 3. The trees

A shape has three numbers. A **stem** of `s` choices comes first. Then the tree **branches** fully for `w` levels. Then 2^w **tails** of `t` choices run side by side. In the stem and the tails, the left side of each choice fails at once.

So 2^w choices wait after every limit from `s + w` to the last but one, and every answer has the same price, `s + w + t`. An answer is the number of its tail. Either every tail has one, or only the last.

I varied the width from 1 to 512 with tails of 32, and the tails from 8 to 96 with the width 64. The stem has four choices. The trees are written by hand, and generated programs weren't measured here.

## 4. Time and visits

One host (Xeon, 2.3 GHz, four processors), one build, nothing else running. Medians of seven rounds after a warm-up, in alternating order, each run in a fresh process. Elapsed ms with the range. About 3 ms of each figure is the start of the program.

**The full run.** The last column is how many transitions go to nodes that an earlier round had visited already.

| Width, tail | Always keeps (CA14G) | Threshold = width | Threshold = width − 1 | Always restarts (CA14G) | Transitions: keeping, width − 1 | Repeated |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1, 32 | 3.3 (3.0-3.4) | 3.3 (3.2-3.4) | 3.2 (3.1-3.9) | 3.2 (3.1-4.0) | 73, 1,369 | 1,296 |
| 8, 32 | 3.2 (3.2-4.6) | 3.2 (3.1-4.4) | 6.1 (5.6-6.2) | 6.3 (5.4-8.0) | 535, 9,207 | 8,672 |
| 64, 32 | 5.7 (5.5-5.9) | 5.7 (5.0-7.7) | 25.5 (24.8-26.4) | 25.3 (24.2-25.8) | 4,231, 72,039 | 67,808 |
| 512, 32 | 22.6 (21.4-24.1) | 22.2 (21.0-29.0) | 179.5 (176.1-191.2) | 178.2 (177.1-213.3) | 33,799, 574,695 | 540,896 |
| 64, 8 | 3.2 (3.1-4.0) | 3.3 (3.1-4.4) | 4.4 (3.7-4.5) | 4.4 (3.8-7.0) | 1,159, 5,823 | 4,664 |
| 64, 96 | 39.1 (35.6-40.0) | 52.0 (49.1-56.6) | 715.3 (690.0-748.6) | 716.1 (694.9-735.8) | 12,423, 609,063 | 596,640 |

- **One above the width, and never,** are the same as at the width.
- **The threshold 0** differs from the width less one by about 1% at most, wherever a run is longer than 10 ms. Changing early or late doesn't matter, since the rounds before the tails are small.
- **The narrow chain** is too short here to show a time. CA17C has one of 200 choices.
- **The time grows less than the visits.** Each lookup walks along the decisions of its own path, and the repeated rounds are the shorter ones.

**The first reply** comes in the last round, so it needs nearly the same work. With the threshold one below the width it took 23.4 ms (64, 32), 165.3 ms (512, 32) and 693.0 ms (64, 96), against 5.7, 22.5 and 38.9 ms at the width. If only the last tail has an answer, the first reply took 25.6 against 5.7 ms.

**One figure isn't about the policy.** At 64 and 96, the search that never changes over took 52 ms for all answers and 39 ms for the first one, although the last round is short. I counted instructions: 474.9 million in both. But the slower run had 9.5 million simulated misses of the first-level cache, and the other 1.0 million. So values lie elsewhere in memory, and no more work is done. A difference of a third between two such runs therefore says nothing about a policy (`recorded/layout.txt`).

**Allocation** follows the visits: 3.1 MB at the width and 132.7 MB one below it, for 64 and 96.

## 5. Memory

Not timed, in a separate program that makes a major collection where two rounds meet. "Most" is the largest that any collection found, so it is a lower bound. MB.

| Width, tail | Most that waits | Never changes: most | Threshold = width − 1: most before the change | After it: most | The same, root held: most |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1, 32 | 1 | 0.09 | 0.06 | 0.06 | 0.06 |
| 8, 32 | 8 | 0.11 | 0.06 | 0.06 | 0.07 |
| 64, 32 | 64 | 0.25 | 0.11 | 0.09 | 0.21 |
| 512, 32 | 512 | 1.40 | 0.26 | 0.09 | 1.10 |
| 64, 8 | 64 | 0.14 | 0.11 | 0.09 | 0.13 |
| 64, 96 | 64 | 0.54 | 0.11 | 0.09 | 0.44 |

- **Keeping costs memory for width times length.** Each waiting choice has a list of its own path's decisions. That was at most 1.40 MB here.
- **Restarting needs about 0.09 MB for any shape**, of which about half is the program itself.

**Whether the seed holds the root can be seen.** After the change, a small seed has as little live at the beginning of the last round as at that of the first one. A held root keeps all that was explored, so at least one object more for each tail and round. I made two controls that hold it on purpose: a seed that is the root, and a small seed whose builder has the root and returns it. The second has the right seed, and a look at the interface wouldn't find it. The test told both from the small seed in all six shapes.

## 6. CA17D's stores, separately

The search that keeps, asked for one answer at a time, with lists of decisions and with compressed stores. Full run.

| Width, tail | Lists, ms | Compressed, ms | Lists, most live MB | Compressed, most live MB |
| --- | ---: | ---: | ---: | ---: |
| 64, 32 | 5.6 (5.0-6.6) | 5.1 (5.0-6.1) | 0.19 | 0.30 |
| 512, 32 | 23.3 (22.0-24.0) | 20.9 (18.2-27.6) | 1.38 | 2.12 |
| 64, 96 | 39.2 (38.1-42.1) | 12.5 (11.7-15.6) | 0.48 | 0.78 |

Long tails gain time from compression, and all three use about 1.6 times the memory. **This says nothing about compressed stores together with a threshold.** Nobody has built that, and each repeated round would have to build its stores again.

## 7. What was checked

- **Answers, statuses and transitions:** 11,499 requests agree with formulas in Python that build no tree and make no search. They cover 48 small shapes, both kinds of answers, every engine, and thresholds of 0, just below, at and above the width, and never.
- **The rounds** agree for any two thresholds and any shape, as an instance of CA17C's theorem (`rounds-agree`).
- **Every timed output** was compared, and each run that looked inside changed over after the limit that the formula gives.
- **Two refused files,** each with an accepted twin: `BelowTheWidth` and `FirstTailOnly`.

## 8. Limits

- **Six shapes of one family,** with equal tails, all choices fresh, and keys that grow with the depth. In a tree whose tails end at different depths, the width falls again, and a threshold could be crossed for a short time only. I didn't measure that.
- **Small sizes.** The most that was kept is 1.4 MB, so garbage collection hardly matters. With very large widths, the memory saved could matter more than here. CA17C has a bushy tree where restarting pays.
- **One host, one compiler.** Figures near 3 ms are mostly the start of the program.

## 9. Recommendation

1. **Keep restarting experimental, and by name.** The review of CA17C left this open until these measurements.
2. **Tell a client this rule:** the threshold must be at least the width at which its trees stay, or the search goes through everything again in each round. If the client doesn't know that width, it should keep.
3. **For long paths, look at the compressed store first.** It made the longest tails three times as fast and changes no round.

No decision of Tim's is needed for this step to land.

## 10. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca18g/run.py check'`, `measure 7 <raw.csv>` and `memory` take one to two minutes each. CI doesn't run them. The raw samples are in `agda/ca18g/recorded/samples.csv`.
- `agda/caf2/run.sh roots $(cat agda/ca18g/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
