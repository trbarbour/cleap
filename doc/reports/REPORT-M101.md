# Report: step M101 (derivations without unused lines)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M101 (PR 928) · base: main a5558f9c, Lean 4.36.0 · theory: `Cleap/Bridge/M101Prune.lean` · tests: `M101Tests.lean` · measurement: `scripts/m101` · trace:
`doc/trace/M101.md`

**Lines that nothing uses can be left out of a derivation, and what is left is accepted with the same row at the end.** This is proved for every derivation that step M23's check accepts.

- **For step M88's translation with shared rows there is nothing to leave out**: no unused line in 2,293 contradictions of the five ordinary sets, and none in the family made against copies.
- **What is left of the copies is what sharing gives**: line by line in 2,289 of the 2,293, and as many lines in another order in the other 4.
- **Pruning pays only where copies multiply.** In that family it takes 132 of 242 lines away, and 15% of the kernel's time. In the ordinary sets it takes 12 of 5,277.
- **A refusal can be read back**, with the old line number and the reason. But a pruned derivation can be right where the original is refused, because the wrong line was one that nothing uses.

So by the rule in `scripts/m101/PROTOCOL.md`, fixed before the first run, a translation needn't be pruned as a matter of course. Pruning is for copies and for derivations from outside. No rule, table, command or
default is changed.

## 1. New numbers

| | |
| --- | --- |
| `rank keep i` | the number of kept lines before line `i`. It is the new number of a kept line, never larger than the old one (`rank_le`), and the order stays (`rank_mono`, `rank_lt`) |
| `prune keep D` | the kept lines and the end, renumbered. What the lines say isn't touched |
| `Closed keep D` | a kept line names only kept ones before it, and so does the end |
| `needed D` | the lines that the end reaches. They are closed for any derivation, also a wrong one (`needed_closed`), and lie in every closed set (`needed_least`) |
| `compact D` | `prune` with these. No closed set gives fewer lines (`compact_shortest`) |

**Proved, for any closed set:** acceptance stays (`prune_check`), and the end has the same row, or is wrong for the same reason (`prune_end`). `compact_check` and `compact_end` say it for `compact`.

`compact_shortest` is about leaving lines out. Two lines that say the same can both be needed, and a shorter derivation of another kind may exist.

## 2. Refusals

**The check of the pruned derivation is `report`**, which looks at the kept lines of the original one, with their old numbers (`check_kept`). From this follow:

| What happens | |
| --- | --- |
| The first wrong line is kept | it is the first wrong one afterwards as well, with the same reason (`prune_first`) |
| The first wrong line goes | the next wrong one among the kept is reported (`second_report`), or none (`unused_wrong`) |
| The pruned derivation is refused at line `j` | `oldLine` gives the line in the original (`oldLine_rank`). That line is wrong there too, for the same reason, and no kept line before it is (`prune_line`) |
| The reason "not an earlier line" names a line | the number in it is a new one. **Don't translate it back.** A line that isn't there has no old number, and several numbers can become the same. `report` has the original one |

So to show a refusal, check the original derivation, or use `report`. **What the command accepts stays as it is:** `#logic_neg_confirm` still refuses a derivation with a wrong unused line. Whoever wants it accepted
prunes it first. That is sound, since the pruned derivation is checked in full.

**Refused after pruning as before**, each worked out by the kernel: a line that names a later one, itself, or one that isn't there; an end that isn't there; another line as the end; a set that isn't closed; lines left
out without new numbers.

## 3. The measurement

2,293 cases of step M88's five ordinary sets, and its family `doubled` with 10. Each has a derivation about the last rows, its two translations, and the finder's own about the original rows. All were checked again by
the compiled check and by the kernel, before and after pruning.

| | Copies, before | after | Shared, before | after |
| --- | ---: | ---: | ---: | ---: |
| **Five sets:** rows that the plan writes down | 4,188 | | 4,167 | |
| lines | 5,277 | 5,265 | 5,265 | 5,265 |
| cases with an unused line | 10 | 0 | 0 | 0 |
| lines that are named more than once | 10 | 10 | 10 | 10 |
| **`doubled`, at most 1,000 rows:** rows in the plan | 1,394 | | 1,124 | |
| lines | 242 | 110 | 110 | 110 |
| most unused lines in one case | 16 | 0 | 0 | 0 |
| lines that are named more than once | 68 | 17 | 17 | 17 |
| lines that say what an earlier one says | 132 | 0 | 0 | 0 |

- **The gap between plan and list isn't waste.** With sharing the plan has 4,167 rows and they take 2,937 lines. A row that a link only keeps takes no line, and one with a division takes two. Step M23's check gets
  all lines, and all are used.
- **Where the waste comes from:** with copies a row is written once for each use, but every user names the first copy. The later copies, and what only they use, are the unused lines.
- **One way to get waste with sharing:** evidence that has unused lines itself. The translation then carries their rows back as well (`wasteful_gap`). So prune the evidence first. None of the 2,328 lines of the
  finder's last derivations was unused, and none of its own about the original rows.
- **Lines that say the same** remain after pruning in the five sets, 316 of them. They have different reasons, and both are used.

**Time.** Where lines go, the kernel is quicker by 0.3 to 2.5 ms a case of 9 to 26 ms in the ordinary sets, all 10 of them together 134 ms before and 125 after. In `doubled` with 1,000 rows it is 742 and 632 ms for
nine cases, and one of them wasn't quicker. The compiled pruning takes about 1 µs a derivation. **Pruning inside the theorem, by the kernel, never pays:** it costs 41% more in the ordinary sets, and more than it
saves in `doubled`.

## 4. What this suggests

- **P1. Leave step M88's translation as it is, with shared rows.**
- **P2. Offer `compact` for derivations from outside**, such as those of another tool, before they are written down, if users come with such. The refusals should then come from the original derivation.
- **P3. Copies followed by `compact` are another way to write the shared translation.** It is the simpler algorithm, but the number of its copies can double with each link before they go. So it isn't recommended.

**Conjectured:** the shared translation of evidence without unused lines never has one, and pruned copies never have more lines than it. Both held in all 2,313 cases.

## 5. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M101Tests`; `scripts/m101/run.sh DIR` (about 6 minutes after `lake build`).

**Open:** proofs of the two conjectures; a version that also merges lines that say the same.

**Timing:** one container with 4 cores and nothing else running, compiled Lean 4.36.0, the kernel in the same process. Median of three runs, the second in the other order.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; the seven `scripts/check-*.sh`; `value_readers.py`; `import-bounds.py`;
`mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M101Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. The counts are compiled runs, not theorems.
