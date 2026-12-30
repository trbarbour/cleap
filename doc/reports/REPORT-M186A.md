# Report M186A: an alternative may use the time that the others left

This puts step M186's policy `remaining` into `#logic_neg_find`, by Tim's choice "Use what is left" of 30 December 2026 (01:25 UTC). Base: step M182A (PR 1495, landed). Rules fixed before the run: `scripts/m186a/PROTOCOL.md`. Records: `scripts/m186a/data`; tables: `scripts/m186a/summary.txt`.

## Result

For a query with choices, each alternative may use all that the others left of the fast way's heartbeats, and never less than an equal part. Of 95 queries, none changes at the default limit. At 100,000 and at 50,000 **15 more are answered, and none is lost at any of
five limits**. 177 requests about choices give the same replies in the same time.

## 1. What changed

- `M178Find.withPart` takes a policy, and the command's is `M186Policy.remaining`: `max (limit - used) (limit / alternatives)`. The fast way still has a quarter of the whole limit.
- The policies and their theorems moved from step M186's private copy to `Cleap/Bridge/M186Policy.lean`, so that the command and the copy share them. `equal_le_remaining`: no alternative has less than before. `remaining_within`: where no search exceeds what it may
  use, all together use less than twice the quarter, so the table keeps at least half of the limit.
- Step M181's private command follows, since it is meant to search like the command.
- **An interruption** still reaches the user in every part. With heartbeats used up in the third alternative of a small query, its result was dropped before and is the reply now (`M186Tests`, `outcomes command`).

## 2. Replies

| limit | answered before | now | gained | million heartbeats |
| --- | --- | --- | --- | --- |
| 200,000 (default) | 78 | 78 | | 3,996, the same |
| 100,000 | 72 | 77 | `yes_8` at each place and in all places, `held5` with eight | 2,959 to 2,364 |
| 50,000 | 65 | 75 | the same, and with four | 2,126 to 1,584 |
| 20,000 | 49 | 49 | | 1,379 to 1,343 |
| 10,000 | 30 | 30 | | 823, the same |

These are the gains that step M186 measured in its copy, without the second search. None is wrong.

## 3. Times

- **Step M179's requests about choices**, medians of three quiet repeats: 24.2 s before, 24.1 s now, 24.2 s before once more. The largest loss is 26 ms.
- **Single runs beside others**: at the default limit three queries took 1.1 to 3.2 s longer, `open_4_0123(6)`, `held15_8_3(6)` and `open_8_0(6)`. They spend the same heartbeats, to within 0.01%. Run three times each with nothing beside them, their medians are 17.23 s before
  and 17.31 s now, 24.18 and 24.30 s, and 25.69 and 25.57 s (`data/quiet.jsonl.xz`). So it was the machine. `held15_8_3(6)` is 116 ms slower in these, where runs of one version differ by up to 0.7 s.

## 4. Limits

- A request without a choice has no shares, and nothing changes for it. The five of step M179's 182 requests that are about such a query are left out.
- A search still can't be stopped. What it uses beyond its share comes from the table's part, as before (step M186, section 2).
- Nothing new is trusted. The policy decides only whether a find is still checked, and the kernel checks what the message says.
