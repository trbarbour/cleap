# Step M155: longer sums that push out a useful fact, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1201.md`, M155. Tree: main c0e7d49f.

**The question.** Step M145 proposed 1,024 bits for every sum of the finder, and Tim approved it. Its theorem keeps an answer if today's search refused no sum of its rounds. Can another answer be lost with the limits that the command has, and what can be done about it?

**The settings.** `now`: 128 bits for a sum of the rounds, 256 for the last sum. `last`: 128 and 1,024. `all`: 1,024 and 1,024. `again`: `last`, and only where it has no answer and refused a sum of the rounds, `all` after it. Every other limit is the command's: 60 facts, 8 rounds, 2,000 steps, 1,000 divisors, 1,024 bits for a table.

**Known before this was written.** On 4,500 mixed requests (the kinds of `mixed.py`, from another seeding) `all` lost 4 answers and gained 197, and `last` gained about 50. One of the four stays open in the whole command. On step M145's requests `all` lost none. By then `M155Again.again_answers` was proved. No cost of `again` was measured.

## The requests

- **fresh**: `mixed.py 1551 1500`: 1,500 of each of three kinds. Nothing of this seed was made before.
- **old**: step M145's: `asked.py` with seeds 1350 and 1451, 300 of each kind.
- For the commands: **sample**, the 77 of step M135; **held**, from fresh: every request that `all` loses, the eight misses of `again` with the most heartbeats among those that search twice, and the first 24 that `again` gains; **places**, **hard**, **weeks** of step LU4.

## The runs

1. `finder`: the search alone, compiled, in all settings. It stops at a reply against the theorems, or at a contradiction.
2. `rounds`, for step M145's 19 answers outside its theorem, for `digits:17`, and for the losses of fresh: where the two searches first differ, and what became of the facts that today's contradiction uses.
3. `shrink`, for the losses.
4. The commands, one after another on an idle machine, each run on a thread of its own: the whole command once in each setting, and its fast way (reading, search, the kernel's check, with a quarter of the heartbeats) three times.

## The rules

- **Nothing lost with `again`**: wherever today's command says yes or no, so does `again`, in its first run at the usual limit. No two settings contradict.
- **Every loss of `all` is named**, apart by whether the whole command still settles the request.
- **Cost of the second search**: every request whose fast way has a median more than 100 ms above `now`'s or `all`'s is named. So is every one that uses up its quarter with `again` and not with `now`.
- **`again` is worth proposing** if nothing is lost and no request of the clients or the weeks gets more than 100 ms slower.
- Whole commands differ in time by their table too, and were run once. Their times are given as sums only.

**Expected.** `all` loses about one in a thousand fresh requests. `again` loses nothing, costs nothing for clients and weeks, and some `digits` and `thick` misses take up to twice as long.
