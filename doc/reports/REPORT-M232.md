# Report M232: what both searches still share after the first division

2 January 2027 · brief: `doc/TASK-LEAN-AFTER-1702.md`, M232 · base: main ab819a02 · trace: `doc/trace/M232.md` · protocol: `scripts/m232/PROTOCOL.md`

## 1. Result

After a missed division `#logic_neg_find (changing := x)` makes a small second search. Step M221 lets it begin where the first search tried its first division. This step asks what else the two share.

- **The first costly thing that both do after that is the first round's divisions.** They take 13% of the second search's time, and a fifth of them are the same in both.
- **They needn't be made twice**: the second search may begin after the last one that they share, with the same result in every respect (`findFrom_same`, proved).
- **It saves nothing that can be measured.** From step M221's start the second search takes 8,432 ms for 48 questions, from the new one 8,431.
- **The rest, 80%, is work on other facts.** Of 2,901 later rounds 11 begin with a state that the first search had.
- **Noticing is cheap, but there is almost nothing to notice**: comparing the facts costs 0.2% of the work that an equal state would save.

**I advise leaving the command as it is, and ending this line of work.** There is nothing for Tim to decide.

## 2. Where the second search's time goes

1,008 recorded questions that reached the second search, and 1,400 new ones, of which 189 did. Without those that have a common divisor, 966 are left:

| Part of the second search | Recorded | Held out | Shared with the first search |
| --- | ---: | ---: | --- |
| before the first divisions | 6.4% | 5.5% | by step M221 |
| the first round's divisions | 13.2% | 12.4% | 18% of the divisions, by this step |
| later rounds before their divisions | 79.7% | 81.6% | 11 rounds of 2,901 |
| later divisions | 0.6% | 0.5% | |

**Why so little of the divisions**: the second search may hold 40 facts, and the first one 60. About 35 divisions in the first half and 25 in the second fill the 40 places. From there on the states differ. The first half is idle then, but the second goes on and tries more than 200 others.

**Why not the later rounds**: they begin with what the divisions left, 40 facts at most in one search and mostly more in the other.

## 3. What is proved

`M232Inside` notes one more state for each half: the last one among the first round's divisions that shows nothing the second search's limits would have changed. The second search goes on from there if

- **the divisions so far are its own**: the same facts with the same sources, by the same numbers, in the same order (`follow`),
- **it may make as many** divisions, and has the steps for the work before them,
- **the state fits** its places for facts, its archive and its longest sums (step M221's tests).

If one of these fails, it begins at step M221's state, and if that fails too, at the beginning. So `findFrom_same` needs no premise: reply, evidence, steps and limits are the second search's own, for any limits and orders of the two. `look_same` says it of the command's two searches.

**For a later round** the rule is that the whole state is the same, enough steps are left and no sum was refused (`arrive_again`).

## 4. Each condition is needed

| Condition | Without it (`M232Tests`) |
| --- | --- |
| the order of the facts | `order`: after three divisions in the other order the search ends with other facts |
| places for facts | `places`: with three places the state isn't the one with five |
| divisions left | `left`: a search with two divisions would have the lines of three |
| steps left | `arrives`: the work before the divisions takes four steps, and with three it is stopped |
| the sources of the facts | `sources`: for a guard that is there twice the rows are the same, the lines aren't |
| the archive | **`archive`: an indistinguishable pair for a key of facts alone.** Two states have the same facts, in the same order, with the same sources, but line 1 comes from guard 1 in one and from guard 2 in the other |

So facts alone are enough for the answer but not for the same evidence.

**Both values of step M221's control**: for 116 and 15 the second search begins at the same place, and only 116 has an answer (`no_rule_both`, by the kernel). At the command's limits `trap0` and `trap1` are such a pair. There the order differs, so both begin where the divisions begin. Step M210's `refuted` and its six held-out answers are all found from among the divisions.

## 5. The count

| Questions | Second search | Common divisor | Begin among the divisions, first half | Both halves | Another order |
| --- | ---: | ---: | ---: | ---: | ---: |
| Recorded | 1,008 | 198 | 578 | 526 | 228 |
| Held out | 189 | 33 | 112 | 108 | 44 |

- **Another result: 0** of 966, evidence compared line by line. Each solution was checked on its guards without Lean, and the recorded questions have step M210's answers.
- **The 11 later rounds** are of two recorded questions, `band 21 245` and `band 22 569`. The whole state is the same in all of them, and `arrive_again` holds. I had expected none. In the second question the first search used up its divisions with 38 facts, so the second search is the first one over again. Their work takes about 0.16 s, of 115 s for all later rounds.

## 6. Times

48 questions, four rounds, one process alone. All questions together, in milliseconds:

| | Recorded, 24 | Held out, 24 |
| --- | ---: | ---: |
| the second search | 3,991 | 4,924 |
| from step M221's marks | 3,733 | 4,699 |
| from among the divisions | 3,729 | 4,702 |
| the study's first search without marks | 11,211 | 16,784 |
| the same with marks | 10,784 | 16,329 |
| the command's two searches | 11,368 | 16,839 |
| the same with marks | 14,407 | 21,749 |

- **Keeping the marks costs less than this timing can show.** The search with marks came out 3 to 4% faster, which can only be chance. That is more than all that the marks save.
- **If they cost nothing**, both searches would take 2.3% less time on recorded questions and 1.3% less on held-out ones, all of it by step M221's mark. The rule fixed beforehand was 5%.
- **The command's own first search is much faster** than the study's, because it checks fewer numbers (step M113). To use marks it would have to keep them itself. As it is, 28 of the 48 questions take over 100 ms longer with marks. `scripts/m232/summary.txt` names each.

## 7. What isn't shown

- **First unmet obligation**: a saving in the later rounds, where the time goes. Their facts differ, so it can't come from equal states. It would need a table for 40 facts made from one for 60, and no rule for that is known here.
- The theorems hold for all limits. That the later rounds differ is counted, not proved.
- The held-out questions are of step M210's families, not of users' queries.

## 8. To repeat it

`lake build Cleap.Tests.M232Tests` checks the proofs and examples. For the count: `lake build` in `scripts/m232`, then `python3 scripts/m232/run.py ask DIR` (17 minutes with two processes) and `time DIR` (11 minutes). `python3 scripts/m232/run.py tables scripts/m232/runs.jsonl scripts/m232/times.jsonl` prints `summary.txt` again without Lean.
