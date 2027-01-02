# Report M227: two guards behind one sum

2 January 2027 · brief: `doc/TASK-LEAN-AFTER-1702.md`, M227 · base: main ab819a02 · trace: `doc/trace/M227.md` · protocol: `scripts/m227/PROTOCOL.md`

## 1. Result

- **The evidence records both guards, and what they exclude together is explained now**, by a private command, `#m227_show`.
- **For a result that is a sum of two unknowns no more is needed.** In 1,436 of 1,436 requests where the guards exclude the value and all on one side of it also for fractions, there is an explanation.
- **Nothing was wrong and no other reply changed**, in 6,279 requests, among them step M218's 4,299.
- **45 requests are explained for the first time.** Each takes 73 ms in the middle and 119 at most, where the reason takes 5.
- **First unmet obligation**: what only whole numbers exclude, 8 requests (section 6).

The brief's query, `a + b` with `k ≤ a + 2b` and `k ≤ 2a + b`, for `k = 2` and asked for 1. Today the last line is "the evidence goes over the numbers that give this one value, so it is about no other":

```text
how much is excluded: no result is 1 or less
by guards 1 and 2 alone:
  guard 1: 2 ≤ a + 2·b
  guard 2: 2 ≤ 2·a + b
checked by the kernel on the query itself
```

## 2. Does the evidence record both?

Yes. There are two ways to make 1, and the table's `fibreCover` evidence names a guard for each: guard 2 fails for 0 and 1, guard 1 for 1 and 0. The reader only tries guards that the evidence names, so it needs nothing else. If one of the two names is taken out of the evidence, nothing is said (`M227Tests`, `damaged`).

**Without one of the guards 1 is a result**: with 0 and 1 for the first guard alone, with 1 and 0 for the second. So neither guard can be left out of the explanation.

## 3. The joint inequality

Both guards added up are `2k ≤ 3(a + b)`. With `a + b ≤ 1` and `k = 2` that is `4 ≤ 3`.

**For this query it says everything**: `v` is a result for `k` exactly if `2k ≤ 3v`, for all numbers (`crossed_iff`, proved from the query's graph). So 2 is a result for `k = 2`, and nothing is said of it.

## 4. How it works

Step M218 adds one guard to one side of the value. `M227Three.pairTree` adds two rows of named guards to it. They may be the two rows of one equation. The three multipliers are found by a fixed rule: none may be negative, and no unknown may be left with a negative coefficient. Each of these limits is a plane, two planes meet in a line, and each such line is tried.

What is proved (`M227Three`):

- **`triples_complete`: no other multipliers are needed.** If any three make the three rows contradict one another, one of those tried does. It follows from `corner`: walk from any right multipliers until one limit is met, then along it until a second one is.
- **`of_two`**: step M218's pairs are the case where one guard isn't used.
- **`pair_found`**: wherever two named rows and one side of the value are enough, the reader finds a tree, and it passes the check.

The check is step M201's `pieces_ok`, unchanged, by the kernel on the query itself. The reader is only asked where today's readers have no explanation.

**Two rows are enough for two unknowns**, by a known theorem (Helly's, or Carathéodory's for the multipliers): of any rows that contradict one another, three do, and the value is one of them or isn't needed. This isn't proved in Lean. It was computed for each of the 1,436 requests: where all guards exclude one side, two of them do.

**Another design** would make a case for each of the two guards, as the evidence does. It would also say more in section 6, but its words are longer, and a case for each number of `a` grows with the value.

## 5. Tests that the brief names

| Test | Outcome (`M227Tests`) |
| --- | --- |
| `k = 2`, asked for 1 | explained by both guards |
| after dropping one guard, twice | 1 is a result, nothing is excluded |
| the satisfiable neighbour, 2 | a result. `at_two`: no multipliers exist |
| one guard without the other | `one_guard`: no multipliers exist |
| wrong coefficients | `multipliers`: six lists, each refused. `k ≤ a + 3b` with `k ≤ 2a + b` needs the second guard twice, and gets it |
| guards in different alternatives | 1 is a result of each. Asked for 0, each alternative is explained by its own guard, and the two are never added |
| both guards in one alternative | explained, beside the other alternative |
| evidence missing, or there twice | no explanation, 45 of 45 in the count |
| M218A again | 4,299 requests. The seven of `crossed` are explained now, every other one has its recorded words |

## 6. What is still not explained

**Values that only whole numbers exclude.** With `k ≤ a + 3b` and `k ≤ 3a + b`, 1 isn't a result for `k = 2` (`halves_none`). But with a half for `a` and a half for `b` both guards hold and the sum is 1. So no multipliers exist (`halves_open`), for two rows or more. Two requests of this query and six of the drawn ones are like this. A case for `a = 0` and one for `a ≥ 1` would show it.

Otherwise nothing of this kind is left among the sums. The 259 other reasons in step M218's requests are about absence rules and cycles of guards.

## 7. The count

| Requests | With evidence about a sum | Explained today | Explained now | A reason |
| --- | ---: | ---: | ---: | ---: |
| Step M218's 4,299 | 1,127 | 1,120 | 7 | 0 |
| New, 972 | 282, and 47 with a choice | 256 and 40 | 24 and 7 | 2 |
| Held out, 1,008, twelve drawn queries | 658 | 645 | 7 | 6 |

- **Wrong: 0.** Each new explanation was read back and judged without Lean by the judges of steps M184 and M191, with all guards and with the named ones alone.
- **As much as is true**: in all 45.
- **The judge notices wrong explanations**: 104 of 104.
- **Rare in drawn queries**: where two upper limits are both needed, today's readers often find cases (`above`), and their words stay.

60 requests, five rounds, one process alone; milliseconds, middle and slowest:

| Requests | Reply | Today's explanation or reason | This one |
| --- | ---: | ---: | ---: |
| 30 of the 45 | 117, 261 | 5, 9 | 73, 119 |
| 30 that are explained today | 110, 224 | 80, 242 | 79, 202 |

**Over 100 ms** are six of the newly explained: `beside` 2 for 1, 5 for 3, 6 for 3, 8 for 4 and 8 for 5 (107 to 119), and `M218Client.crossed` 7 for 4 (101). Against the reason's 5 ms, all five of `beside` are over 100 ms slower, by 114 at most. Ten that are explained today are also over 100 ms, by the same steps as now. `scripts/m227/summary.txt` names all.

## 8. Recommendation

`#logic_neg_show (explaining)` should use this. The gain is small, but it closes the gap for sums of two unknowns but for whole numbers, and the proof covers step M218's list as a special case. The change is one line and its import (`scripts/m227/adopt.patch`): `M191Explain.Read.orSum` asks `M227Three.tree`. It was tried: the tests of steps M184, M191, M201, M214, M218 and M227 pass but for two outputs, in M218 and M227, that show today's reason. It is a public command, so it is a question for Tim.

**Since then**: see step M227A (`doc/reports/REPORT-M227A.md`). The patch, `M227Explain` and `#m227_show` are gone.

## 9. To repeat it

`lake build Cleap.Tests.M227Tests` computes the explanations again. For the count, at commit c7ee9aa79, which still has the private command: `lake build` in `scripts/m227`, then `python3 scripts/m227/run.py ask DIR` (12 minutes, four processes) and `time DIR` (2 minutes). `python3 scripts/m227/run.py tables scripts/m227/runs.jsonl scripts/m227/times.jsonl` judges the recorded answers and prints `summary.txt`.
