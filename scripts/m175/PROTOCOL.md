# Step M175: easy facts are divided first, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M175. Tree: main 5a3df3da with `Cleap/Bridge/M175*.lean`.

**The question.** The search divides its facts in their order. A long guard can use up the 1,000 divisions, or with 1,024 bits fill the 60 places, before a short guard has its turn. What does it bring, and what does it cost, to divide the easy facts first? A fact is easy if its largest coefficient is at most 1,000 and its sums stay within 128 bits.

**The settings.** `now`: the command's limits (128 bits for a sum of the rounds, 1,024 for the last sum). `all`: 1,024 bits for each sum. `easy`: as `now`, easy facts first. `both`: as `all`, easy facts first. `again`: `now`, and `all` only without an answer. `after`: `now`, and `both` only without an answer. All other limits are the command's: 60 facts, 8 rounds, 2,000 steps, 1,000 divisions, 1,024 bits for a table, no eviction.

**Known before this was written.** On step M155's first set (`mixed.py 1 1500`, 4,500 requests) `easy` gained 31 answers and lost none, `both` gained 176 and lost 3. On `needed.py 1 200` (600) `now` left 116 open, and `easy` none. A first version, which put first all facts with short sums however large their coefficients are, left 89 of these open. So the bound of 1,000 was chosen after that. Nothing of the seeds below was made before.

## The requests

- **fresh**: `mixed.py 1752 1500`, 4,500 requests, short and long guards together. No answer is planned.
- **needed**: `needed.py 1752 1000`, 3,000 requests that have a contradiction which one division shows, beside long guards. **They are made for this question**, so their share says nothing about users' queries.
- **old**: step M145's requests, from step M135's generator with seeds 1350 and 1451. The numbers are longer there, and no order was tried on them.

## The runs

`orders`, the search alone, compiled, three times over each set with all cores, and `reach` once. The settings of one request run one after another in one process, so they are compared under the same load. For the time of a request the median of three counts.

## The rules

- It stops at two replies that contradict, at a reply against `after_keeps`, and where `reach` says that a division is reserved but the search doesn't find the contradiction (`next_ends`).
- **Every answer that a setting loses against `now` is named.** The order is no improvement by itself if it loses one. Then only `after` can be proposed, since it can't lose one.
- **Every request that takes over 100 ms longer is named**, for `easy`, `both` and `after`.
- `easy` is worth a closer look for the command if it gains at least 10 answers on fresh, and its lost answers are fewer than a tenth of its gains.

**Expected.** `easy` gains about 30 on fresh and loses at most one. On needed it settles all, and the condition holds for each one that gets as far as its divisions. On old it changes little.
