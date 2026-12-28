# Report on step M165: choosing the packed check under Lean's ordinary limits

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M165 (PR 1314). Base: be9e3a710e05983cd126d2d6187236abf04083e6. Commands: `Cleap/Bridge/M165Limits.lean`. Tests: `M165Tests.lean`. Trace: `doc/trace/M165.md`. Measurement and plan: `scripts/m165`. **No public command, limit or default changes.**

## 1. Result

**The gain of step M159 holds under Lean's ordinary limits, and nothing that today's command proves is lost there.** From 45 lines on, a confirmation takes 7 to 24% less time on 14 bakery and exam requests, three of them new. One bakery of 148 days is accepted only with the packed check: today's command runs out of heartbeats on it.

**One condition failed in the counted run.** Nine exams took 0.93 of today's time, and the plan asked for 0.90. Today's own check scattered by up to 18% in that run, so I repeated it with ten rounds: 0.83. I decided on the repeat after I had seen the first result, so both stand here.

**Two small losses.** With a limit set to exactly what today's command needs, `picked` can need one unit more, about 1 in 4,000 to 28,000, and stop. I repaired that (`uncounted`). And a wrong first line is named up to 0.1 s later (section 3).

| Condition of the plan | Result |
| --- | --- |
| 1. At most 0.90 of today's time on each long bakery and exam | 13 of 14 met it, 0.76 to 0.90. **`exams-9` missed it with 0.93**; repeated with ten rounds, 0.83 |
| 1. At most 1.02 on 623 short ones together | **0.992** |
| 2. Losses over 100 ms are named | section 3 |
| 3. No lost acceptance | under the ordinary limits: none. Near a limit: `picked` needs one unit of `maxHeartbeats` more than today on 7 of 30 requests, all of them ones that it doesn't pack. **`uncounted` needs none more** |
| 4. No other theorem | 2,197 questions, the same statement, axioms and message wherever evidence is accepted |
| 5. No misleading refusal | none |

**Recommendation.** Use step M159's rule in `#logic_neg_confirm`, **with the look at the evidence left out of the count of heartbeats** (`uncounted`). That is one small function, and it removes the only acceptance that would be lost. It changes a public command, so it is Tim's decision.

## 2. What is compared

- `today`: `#logic_neg_confirm`.
- `selected`: the look of step M159 at the evidence, then always today's check (`#m165_selected`). It shows what the look costs.
- `picked`: `#m159_picked`, as step M159 left it: packs where at least half of the written numbers are 0.
- `uncounted`: the same, but the look takes no heartbeats (`#m165_uncounted`).

All run under Lean's ordinary limits: `maxHeartbeats` 200,000 and `maxRecDepth` 512. Step M159 had measured times with the limits off.

## 3. Times

Medians of five rounds in ms, on a machine that did nothing else. All rounds are in `scripts/m165/times.tsv`, and the whole tables in `recorded.txt`.

| Request | Lines | `today` | `selected` | `picked` | `selected` | `picked` | rounds of `picked` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `bakery-45` | 46 | 1,904 | 1,750 | 1,438 | 0.92 | 0.76 | 0.71 to 0.86 |
| `bakery-48` (new) | 49 | 2,116 | 2,495 | 1,715 | 1.18 | 0.81 | 0.66 to 1.02 |
| `bakery-50` | 51 | 2,167 | 2,266 | 1,951 | 1.05 | 0.90 | 0.75 to 1.02 |
| `bakery-56` | 57 | 2,478 | 2,642 | 2,141 | 1.07 | 0.86 | 0.75 to 1.30 |
| `bakery-63` | 64 | 3,307 | 3,351 | 2,739 | 1.01 | 0.83 | 0.76 to 0.87 |
| `bakery-66` (new) | 67 | 4,082 | 4,430 | 3,288 | 1.09 | 0.81 | 0.69 to 0.83 |
| `bakery-70` | 71 | 4,514 | 4,364 | 3,728 | 0.97 | 0.83 | 0.78 to 0.89 |
| `bakery-77` | 78 | 5,207 | 5,204 | 4,115 | 1.00 | 0.79 | 0.73 to 0.87 |
| `bakery-84` | 85 | 6,200 | 5,974 | 4,755 | 0.96 | 0.77 | 0.72 to 0.94 |
| `bakery-88` (new) | 89 | 6,885 | 7,002 | 5,412 | 1.02 | 0.79 | 0.75 to 0.84 |
| `bakery-91` | 92 | 7,309 | 7,296 | 5,985 | 1.00 | 0.82 | 0.70 to 0.82 |
| `exams-7` | 61 | 2,719 | 2,768 | 2,304 | 1.02 | 0.85 | 0.78 to 0.95 |
| `exams-8` | 85 | 5,313 | 5,496 | 4,446 | 1.03 | 0.84 | 0.79 to 0.86 |
| `exams-9` | 113 | 11,013 | 11,679 | 10,200 | 1.06 | 0.93 | 0.84 to 0.93 |
| `dense-28-100` (new) | 20 | 1,237 | 1,026 | 998 | 0.83 | 0.81 | 0.78 to 1.07 |
| `dense-48-100` | 20 | 2,082 | 2,084 | 2,025 | 1.00 | 0.97 | 0.92 to 1.11 |
| `dense-56-5` (new) | 20 | 1,331 | 1,277 | 1,165 | 0.96 | 0.88 | 0.84 to 0.94 |
| `dense-56-50` (new) | 20 | 1,790 | 1,844 | 1,925 | 1.03 | 1.08 | 0.92 to 1.09 |
| `dense-72-90` | 20 | 4,324 | 4,290 | 4,303 | 0.99 | 1.00 | 0.85 to 1.07 |
| `dense-76-100` (new) | 20 | 5,409 | 6,035 | 5,014 | 1.12 | 0.93 | 0.87 to 1.15 |
| `dense-80-35` | 20 | 2,725 | 2,563 | 2,762 | 0.94 | 1.01 | 0.93 to 1.14 |
| `dense-80-100` | 20 | 4,882 | 4,778 | 4,772 | 0.98 | 0.98 | 0.96 to 1.02 |

**Repeated with ten rounds** (`again.tsv`), after the counted run:

| Request | `today` | `selected` | `picked` | `selected` | `picked` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `bakery-50` | 2,576 | 2,415 | 1,867 | 0.94 | 0.72 |
| `exams-9` | 10,863 | 11,646 | 9,048 | 1.07 | 0.83 |
| `dense-56-50` | 2,505 | 2,386 | 2,156 | 0.95 | 0.86 |

The last columns are ratios to `today`, of medians. One request can move by a tenth from one run to another, so the ratios are good for the direction and the rough size.

**Losses over 100 ms at the median, right evidence.**

- `picked`: `dense-56-50`, 135 ms on 1,790. The rule runs today's check there, so the commands do the same work. With ten rounds it is 349 ms faster, also by chance.
- The four dense requests that step M159 reported as over 100 ms slower are within 40 ms of today's here, or faster: `dense-48-100` 0.97, `dense-80-35` 1.01, `dense-80-100` 0.98, `dense-72-90` 1.00.
- `selected`, which always does today's work plus the look: `exams-9` +666 (+783 when repeated), `dense-76-100` +626, `bakery-48` +378, `bakery-66` +347, `exams-8` +183, `bakery-56` +164, `bakery-88` +118. The look itself takes 2 to 23 ms there, so these differences are scatter. They show how much one median of five can be off on this machine, up to 18%.

**The look alone**, which is the overhead of choosing: 1 to 2 ms on the dense requests, 2 to 11 ms on the bakeries, 23 ms on nine exams (0.2% of the command), and 61 ms for all 623 short ones together (0.25%, at most 0.3 ms each).

**Wrong lines.** Every wrong line gets today's words. In the counted run each wrong line ran once per command, and in twelve cases `picked` was over 100 ms slower. Those ran again with five rounds (`wrong.tsv`). A wrong last line was then faster or within 5%, but for `dense-80-35`, +1,173 ms on 5,297, where the rule runs today's check. With a wrong first line `picked` was 144 to 455 ms slower on `bakery-70`, `-77`, `-84` and `exams-9`, and 254 and 345 ms on `dense-80-100` and `-72-90`, while `selected` scattered as much. So I timed the kernel's check alone there, five times, in ms:

| Request | Lines | `today` | `picked` |
| --- | ---: | ---: | ---: |
| bakery-45 | 46 | 50 (46 to 56) | 70 (67 to 72) |
| bakery-70 | 71 | 80 (77 to 106) | 134 (125 to 171) |
| bakery-84 | 85 | 104 (103 to 127) | 172 (165 to 230) |
| exams-7 | 61 | 76 (75 to 79) | 111 (108 to 116) |
| exams-8 | 85 | 96 (91 to 100) | 161 (153 to 174) |
| exams-9 | 113 | 175 (121 to 197) | 248 (242 to 323) |

**This loss is real: 20 to 73 ms.** The packed check packs every line before it checks the first, and today's check stops at line 0. It is 1 to 3% of the command on these requests, and it falls to nothing and then becomes a gain as the wrong line comes later.

## 4. Limits

**What a command needs.** The smallest `maxHeartbeats` with which each accepts, found by halving:

| Request | Lines | today | selected | picked | uncounted | depth, today | picked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-28 | 29 | 6659 | 6660 | 5859 | 5858 | 76 | 76 |
| exams-5 | 25 | 5471 | 5472 | 5055 | 5054 | 61 | 61 |
| dense-16-100 | 20 | 4419 | 4420 | 4420 | 4419 | 52 | 52 |
| fill-32-15 | 15 | 4048 | 4049 | 4049 | 4048 | 63 | 63 |
| dense-24-35 | 20 | 5051 | 5052 | 5052 | 5051 | 60 | 60 |
| m23 B:10437 0 | 4 | 427 | 428 | 421 | 421 | 24 | 24 |
| m30 A:7250 3 | 1 | 232 | 232 | 222 | 222 | 24 | 24 |
| bakery-10 | 11 | 1364 | 1365 | 1265 | 1265 | 40 | 40 |
| exams-7 | 61 | 28499 | 28503 | 25942 | 25938 | 44 | 44 |
| dense-32-5 | 20 | 4843 | 4844 | 4542 | 4541 | 68 | 68 |
| bakery-45 | 46 | 21328 | 21330 | 19251 | 19249 | 42 | 42 |
| exams-6 | 41 | 12166 | 12168 | 11034 | 11032 | 58 | 58 |
| dense-48-100 | 20 | 16691 | 16692 | 16692 | 16691 | 50 | 50 |
| dense-80-35 | 20 | 23002 | 23003 | 23003 | 23002 | 51 | 51 |
| bakery-50 | 51 | 25866 | 25868 | 23299 | 23297 | 44 | 44 |
| dense-40-90 | 20 | 12666 | 12667 | 12667 | 12666 | 49 | 49 |
| dense-72-90 | 20 | 28135 | 28136 | 28136 | 28135 | 51 | 51 |

The other 13 short ones are in `recorded.txt`; there `picked` needs 2 to 10 units less than today.

- **The look counts as heartbeats of the command**, because Lean counts the objects that are made. It makes some hundred to some thousand objects, and 1,000 are one unit. So `picked` needs one unit more on dense evidence, where it then runs the same check as today. With exactly that limit today's command accepts and `picked` stops.
- On evidence with many zeros the packed check needs up to 12% fewer heartbeats, so there more is accepted.
- `uncounted` puts the count back after the look. The look passes over the evidence once, so its work is bounded without the count.
- The depth is the same for all of them, everywhere.

**Just below, at and just above these limits** (20 requests with right evidence, a wrong first and a wrong last line; 360 questions): the only differences are at a smallest limit, where one command accepts and another stops. No command calls right evidence refused, and none names another line or reason. A command that stops shows Lean's own message about the limit, as today.

**Large evidence under the ordinary limits:**

| Request | Lines | Check begins at | ended, `today` | ended, `picked` | `today` accepts | `selected` | `picked` |
| --- | ---: | ---: | ---: | ---: | --- | --- | --- |
| `bakery-120` | 121 | 104,809 | 139,644 | 124,796 | yes | yes | yes |
| `bakery-140` | 141 | 143,282 | 190,338 | 170,121 | yes | yes | yes |
| `bakery-148` | 149 | 159,633 | 212,109 | 189,511 | no | no | **yes** |
| `bakery-160` | 161 | 185,724 | 246,899 | 220,482 | no | no | no |
| `exams-10` | 145 | 81,819 | 146,490 | 130,703 | yes | yes | yes |
| `exams-11` | 181 | 122,563 | 229,114 | 203,678 | no | no | no |
| `dense-160-100` | 20 | 19,035 | 106,372 | 106,373 | yes | yes | yes |

Heartbeats are in thousands, counted from the beginning of the command, and Lean's limit is 200,000. The kernel accepts `bakery-160` and `exams-11` by itself (its share is under 200,000), but the command has used up its own heartbeats by then and stops with Lean's message "timeout at `isDefEq`". That is so in all commands. Most of the heartbeats of a bakery are used before the check, to elaborate the evidence. Between these requests I estimate that packing moves the limit from about 143 to about 152 days.

**A public number that the kernel counts** (`boxes`): 4,081 is the largest that is confirmed, by every command. From 4,082 on all say that the check stopped at the recursion depth limit and that the evidence is undecided. A wrong line is still named there, by all.

## 5. Evidence that is written in other ways

| Way | What the rule sees | Check |
| --- | --- | --- |
| rows bound by `let` | all numbers | packed where the rule says so |
| a number bound by `let` and multiplied with 1 or -1, zeros written | all numbers and zeros | packed where the rule says so |
| the zero itself bound by `let` | the numbers, no zeros | today's |
| a derivation that is a definition, also an irreducible one | no numbers | today's |
| an opaque constant | no numbers | today's; the kernel can't unfold it, and every command shows the kernel's error |

So the rule loses the gain in three of these ways, and never the answer: each way was run three times on `bakery-45`, `exams-6` and `dense-24-100`, with the same words, theorem and axioms from every command.

## 6. Commands and checks

    LAKE_ARTIFACT_CACHE=false scripts/m165/run.sh DIR      # about two hours, on an idle machine
    python3 -B scripts/m165/summary.py                     # the tables, from the .tsv files

Done here on the base above: the whole build (3,492 jobs, no warning), `lake test`, `coverage`, `inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py` and `mypy --strict` on both programs (with `MYPYPATH=scripts/m121:scripts/m159`). Left to CI: the self-tests of the checks (`scripts/test-checks.sh`), the second kernel and the combined build with current `main`.

## 7. First unmet obligation

**The rule reads numbers only where they are written.** Evidence with a named zero or behind a definition gets no gain. `#logic_neg_find` prints written numbers, so no recorded use is concerned. What the kernel's check still does with zeros, making each row of the request with all of them, is step M166.
