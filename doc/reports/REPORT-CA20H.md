# Report: step CA20H (one pruned search for one report)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20H](../TASK-AGDA-CA20.md#ca20h) · Repairs [CA15E](REPORT-CA15E.md), as found by [CA19H](REPORT-CA19H.md) · Trace [`doc/trace/CA20H.md`](../trace/CA20H.md) · Base `790d90cb` · Sources [`agda/clients/CA15E/Prune.agda`](../../agda/clients/CA15E/Prune.agda), [`agda/clients/CA20H/`](../../agda/clients/CA20H), [`agda/test/refused/CA20H/`](../../agda/test/refused/CA20H), [`agda/ca20h/`](../../agda/ca20h)

## 1. Answer

**CA15E's pruned search is now made once for a report, whatever is asked of it. No result has changed.** Before, the compiled program searched again for each part of the report that was used. For a payment of 120 with up to 120 coins of one and 60 of two, a settled outcome entered the search 29,258 times. Now it enters it 9,754 times, which is one search.

**The repair is one word at one place.** `prune` applies `visit` to the rest of the search, and now does so through a private helper, `once f x = f x`.

**No proof had to change.** `once` is plain application, so Agda sees through it. All modules of CA15E, CA18B, CA19F, CA19G and CA19H pass as they were.

**CA19F's `quick` still searches twice if both its answers and its status are used.** It names the report twice itself. That is a separate fault, and this step doesn't edit it.

## 2. The cause, and the smallest example

A report is a record with five parts. `visit` takes one apart, adds one to its count of nodes and builds it again. In the code that Agda generated for `prune`, the call of `visit` was gone. In its place was a new record, with the whole remaining search written once in each of its five parts. The program evaluates only the parts that are used, so it searched once for each of them.

The payment 4 with four ones and two twos shows it at fuel 6. One search is 39 calls.

| Asked for | Before | Now |
| --- | ---: | ---: |
| Any one part of the report | 39 | 39 |
| All five parts | 187 | 39 |
| Settled: answers | 39 | 39 |
| Settled: status | 76 | 39 |
| Settled: both | 113 | 39 |

**I don't know the rule by which this Agda version decides to write a call out.** `look-at`, which does nearly the same as `visit`, is left whole. Two pragmas of Agda's, `NOINLINE` and `NOT_PROJECTION_LIKE`, didn't stop it for `visit`. So the repair rests on what was observed, and the count has to be repeated when Agda is upgraded.

## 3. The contract

For every tree, fuel, budget, list of decisions and store:

| Statement | Name in `Same` |
| --- | --- |
| **The repaired search gives the report that the unrepaired one gave, in all five parts** | `prune-same`, `report-same` |
| The settled outcome is the same | `outcome-same` |
| `finish` is unchanged, by computation | `finish-same` |

The search as it was is kept in `Unfolded`, as a control. It has the same type, and by these theorems the same values, so no statement in Agda tells them apart. Only counting does.

## 4. Counts

GHC's own counters (`-fhpc`) say how often `prune` was entered. The Agda sources and the generated code are not changed for it. Each request ran in a process of its own. "One search" is the number of nodes and hints in CA18B's account in Python.

| `t`, `b`, `c`; fuel | One search | Report, all five parts: before, now | Settled, answers and status: before, now | CA19F `quick`, both: now |
| --- | ---: | ---: | ---: | ---: |
| 9, 4, 2; 6 (refuted at once) | 1 | 1, 1 | 1, 1 | 2 |
| 4, 4, 2; 5 (cut) | 39 | 187, 39 | 105, 39 | 78 |
| 4, 4, 2; 6 | 39 | 187, 39 | 113, 39 | 78 |
| 120, 120, 60; 90 (cut) | 5,439 | 26,885, 5,439 | 10,574, 5,439 | 10,878 |
| 120, 120, 60; 180 | 9,754 | 48,762, 9,754 | 29,258, 9,754 | 19,508 |
| 241, 120, 60; 180 (refuted at once) | 1 | 1, 1 | 1, 1 | 2 |

- **The refutation without a visit** never repeated anything, since `visit` isn't reached.
- **With the boundary taken out again**, in a copy of CA15E, the counts are 48,762 and 29,258. The runner fails if they aren't noticed.
- **In one case the repair costs a little.** For 120 at fuel 90, the status alone took 5,137 calls before and takes 5,439 now. The first cut settles this status, and before the repair the search for it could stop a little earlier.

**Walking the reference is another matter, and it stays.** Where the status can't be known from the report, `finish` searches the skipped subtrees again without hints. For 241 at fuel 90 these are 100,011 nodes, before and after. The program does this only if the status is asked for, and never for the answers. CA13D's rule avoids it for this query, as CA19H shows.

**CA19F.** Its `whole` report gained from the repair and searches once. Its `quick` makes one search for the answers or for the status, and two for both. A local change there would have to give the report to a helper that uses it for both.

## 5. What was checked

- **Outputs before counts.** 2,580 payments with up to four ones and three twos, at every target and every fuel up to one more than enough, with three budgets. All 61,920 requests agree with CA18B's account: each part of a report, before and after the repair, and each demand of the three outcomes.
- **The dependent clients.** The comparisons of CA15E, CA18B and CA19F by random programs pass again, as do CA19G's 5,299 requests and CA19H's 23,220. In CA19H's text only the counts of the settled report's pruned search differ.
- **Refused files**, each with an accepted twin. `OpaqueBoundary`: an opaque helper would also work when compiled, but proofs can't see through it. `FreeVisit`: a step that only passes the report on would search once too, and lose the count of nodes.

## 6. What happens to earlier figures

**CA19H's record stays as it was**, in `agda/ca19h/recorded.txt`. Its runner now compares with `agda/ca20h/ca19h.txt`, which is of the repaired search, and checks that settling searches no more than the direct version does.

**CA19G's times for "CA18B as landed" are of the unrepaired search.** The other columns there use CA19G's own search, which never repeated. I didn't time anything again.

## 7. Limits

- **One Agda version.** Another may write out other calls, or keep this one.
- **One place.** I looked at what CA15E's report goes through: `visit`, `look-at`, `beside` and `finish`. Only `visit` was written out. I tried the helper at `look-at` and `finish` too, and the counts were the same, so I left it out there.
- **Counts, not times.**
- **No check in CI.** The study's check accepts both versions, as it must. `run.py` takes about five minutes, by hand.

## 8. Recommendation

1. **Land this alone**, as the brief asks. Work that uses CA15E's report should name the version that its figures come from.
2. **Repair `quick` when CA19F is next opened.** Until then, a client that needs both should use `ask`, or know that it pays twice.
3. **Repeat the counts at the next upgrade of Agda.**

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca20h/run.py check'`, and the same with `agda/ca19h/run.py`.
- `agda/caf2/run.sh roots $(cat agda/ca20h/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
