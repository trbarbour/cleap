# Report: step CA28Q (a limit on what selection keeps)

27 December 2026 · Claude for Timothy Barbour · Brief: CA28Q in `doc/TASK-AGDA-CA28.md` (PR 1037) · Builds on [CA27G](REPORT-CA27G.md) and [CA27H](REPORT-CA27H.md) · Trace [`doc/trace/CA28Q.md`](../trace/CA28Q.md) · Base `2dd6b0b2ff138ca9e6574dc93e3854d1d81ced7d` · Sources [`agda/clients/CA28Q/`](../../agda/clients/CA28Q), [`agda/test/refused/CA28Q/`](../../agda/test/refused/CA28Q), [`agda/ca28q/`](../../agda/ca28q)

## 1. Answer

**CA27G's index can be given a limit on its places, and no reply changes.** This holds for every limit, for every finite tree of requests that fork from one another, and whatever parts of the index are dropped on the way (`as-fresh`). Coverage isn't needed.

**The limit holds for each session, and it can't hold for a tree.** The sessions of a tree have together at most the limit for each one that is kept (`tree-bound`). No single number is enough for all trees (`for-the-tree`), because sessions that fork from one don't know of each other.

**What is in memory is a different count.** A place is shared by all sessions behind it. In 17,080 trees the sessions had 119,373 places if each is counted by itself, and 42,378 in memory. The second number is exactly what the account `built` says.

| 256 keys, 32 requests, room for 256 places | Places, each session by itself | Places in memory | Time, ms |
| --- | ---: | ---: | ---: |
| Cold fan: the same number, each time to a new session | 8,192 | 8,192 | 217 |
| The number once, then a fan of 32 behind it | 8,448 | 256 | 17 |
| 32 numbers past the end | 0 | 0 | 5 |

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A request for number k goes through three questions:

1. **Is k below the number of successes?** If not, the reply is `nothing`, and no place is looked at. The session stays. The count is that of the successes and not of the rows.
2. **How many places would be new?** `adds` walks down to the first place that wasn't read. Below it every open key would get one.
3. **Do they fit?** If there are none, the session stays. If they fit, the longer index is kept. If not, it is dropped as soon as the answer is made.

**The fall-back uses what is there.** It is CA27G's `ask`, whose new index is thrown away. By CA27G's theorem that is the answer of a fresh selection. It is also faster than CA25F's own selection from the start (section 5).

**`evict` drops any part,** named by the bits that lead to it. The paths of that part are taken from the first list again. A session therefore keeps this list, and what lies above a dropped part holds no paths for it.

**A limit smaller than the number of open keys keeps nothing,** since the first number needs a place for each of them.

## 3. What is proved

For every request, tree, fuel and earlier decisions, repeated keys included:

| Statement | Name |
| --- | --- |
| **A tree of numbers and drops gets the replies of CA25F's `selected`, at every limit** | `as-fresh`, `same-at-all-limits` |
| With coverage they are the rows of CA24L's table that won | `from-table` |
| At or past the count there is no success | `past-end` |
| `adds` is exact: so many places more | `find-adds` |
| The places of each session stay within the limit | `sessions-within` |
| Any sessions that are kept have together at most the limit for each | `kept-within`, `tree-bound` |
| A number past the end changes nothing, and a tree of them makes nothing | `rejected`, `only-outside` |
| The same number again: the same reply and the same session, also if it had no room | `again` |
| A fan of k makes k times as much as one; after the number was asked once, nothing | `fan-built`, `warm-fan` |
| A tree makes at most one place for each step and open key | `built-bound` |
| An index within its limit holds at most limit + 1 times the successful paths | `paths-few` |

`built` is an account of what is made: a kept index has one new place for each open key, and a drop makes the places above it anew. That memory follows the account is measured, not proved.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Five numbers, one of them twice and one past the end, at limits 0, 3, 5 and 9 | The same replies | `any-limit` |
| The places after each number | At limit 5 the last one no longer fits | `places-kept` |
| A dropped side that is asked again; everything dropped | The replies don't notice | `dropped-parts` |
| Two lines from one session, of which one drops everything | The other keeps its places | `branches` |
| Number 6 of 6 successes among 8 rows | Nothing is read. CA27G's index reads three places | `outside`, `without-check` |
| A key requested twice; one decided before; little fuel; no coverage; no key | As CA25F | `repeated`, `preset`, `stopped`, `uncovered`, `no-key` |
| 64 keys with room for 63 places, and for 64 | 0 places, and 64 | `wide-request` |

**Three wrong ways,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| The limit of a session as one for the tree | `for-the-tree`, `OneForTheTree` | On a line |
| A dropped side that gets all paths back | `not-careless`, `AllPathsBack` | The number is on the other side |
| Numbers checked against the rows | `CountsRows` | The number is past the rows too |

**Tested by hand, not in CI.** Eight faults were put into copies of `Bounded`, and Agda refused the proofs each time: one new place where there are more, the number not lowered on the true side, a drop that keeps the paths of both sides or of the wrong one, a test for room that forgets the new places, a longer index kept without room, an old count after a drop, and a count of successes that is one too high.

## 5. Compiled

**17,080 trees with 128,100 steps agree** with an account in Python that lists the assignments and keeps a set of places for each session. 15,332 of the steps are drops, and 67,502 are numbers past the end. Compared are the replies with the limit, those of CA27G's own sessions and those of fresh selections, and the places of every session. A drop that gives back all paths is noticed in 99 trees.

**How memory was counted.** A second driver copies all sessions of a tree into one of GHC's compact regions, which keeps shared objects shared. It then counts the distinct objects by their addresses. The distinct places equal `built` in every tree. This is one GHC with Agda's own flags.

**Paths looked at, and what the sessions behind all 32 steps hold.** 16 paths, of which 12 win. The size includes the request, the paths and 909 kB (819 with the first keys drawn) that are there without any place:

| 256 keys | Way | Paths looked at | Places, each session by itself | Places in memory | Size, kB |
| --- | --- | ---: | ---: | ---: | ---: |
| Last ones drawn, 32 numbers far apart | Limit 0 | 211,024 | 0 | 0 | 909 |
| | Limit 256 | 7,340 | 8,192 | 256 | 932 |
| | Limit 100,000 | 6,680 | 8,402 | 1,536 | 985 |
| Last ones drawn, cold fan of 32 | Limit 256 | 211,008 | 8,192 | 8,192 | 1,655 |
| First ones drawn, 32 numbers far apart | Limit 256 | 30,926 | 8,192 | 256 | 829 |
| | Limit 100,000 | 12,207 | 51,716 | 3,072 | 946 |

**Places are small beside the rest.** The most in this table, 8,192, take 0.75 MB. With room for all, 32 numbers far apart take 53 kB more than with 256 places, and 117 kB more with the first keys drawn.

**A longer index copies the way down.** It shares only what lies beside the way. With the last keys drawn and limit 100,000, six of the 32 numbers added places, and each made 256. So 1,536 places are in memory, though no session has more than 264.

**Times.** Seven rounds after a warm-up, interleaved, a new process for each request. The time is that of the whole process, and starting and stopping alone take 0.88 ms.

| 32 requests | Limit 0 | Room for one number | Limit 100,000 | CA27G, no limit | CA25F's selection each time |
| --- | ---: | ---: | ---: | ---: | ---: |
| 256 keys, last ones drawn, far apart | 249 | 20 | 15 | 18 | 769 |
| The same, cold fan | 253 | 217 | 257 | 237 | 874 |
| The same, one and then a fan | 258 | 17 | 20 | 22 | 881 |
| The same, past the end | 5.6 | 5.0 | 7.0 | 15.7 | 773 |
| 256 keys, first ones drawn, far apart | 9.5 | 9.9 | 9.1 | 9.5 | 646 |
| 64 keys, 768 winning paths, far apart | 1,625 | 67 | 73 | 78 | 3,171 |
| The same, past the end | 13 | 15 | 17 | 98 | 3,337 |

Median milliseconds. Some ranges are wide, up to a factor of two, so small differences mean nothing. In particular the limit costs nothing that can be seen here.

**Room for one number is enough for these numbers far apart** if the last keys are drawn: a key that no path drew has one place for both bits, so only the last few places differ. With the first keys drawn most numbers don't fit, and the paths looked at rise from 12,207 to 30,926.

No run was stopped or skipped. The largest live data are 2.14 MB. All loads are in [`times.txt`](../../agda/ca28q/times.txt), the counts in [`recorded.txt`](../../agda/ca28q/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca28q/raw.csv).

## 6. Limits

- **The limit is for places.** The request and the first list of paths come on top, and `paths-few` bounds the paths in the index but not their lengths.
- `built` counts all sessions of a tree as kept. If a caller lets old ones go, less stays in memory.
- When there is no room the index stays as it is. Nothing is dropped by itself, so a caller whose numbers move elsewhere has to drop the old part.
- A tree here has numbers and drops. It isn't CA27H's own type, whose steps are the requests of CA24I's sessions. The shape is the same.
- The search runs once at the start, and an index still belongs to one fuel.
- The places of a cold fan aren't shared, although they are equal.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca28q/run.py record'`, then `measure 7 agda/ca28q/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca28q/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca28q/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 2dd6b0b2ff138ca9e6574dc93e3854d1d81ced7d` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries, memory and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC, its compact regions and the Python account.

No module of this step declares a primitive or binds a builtin. The two drivers have one postulate each, for input and output.

## 8. Recommendation

1. **Prefer this session to CA27G's where numbers come from outside.** The check against the count costs nothing, and wrong numbers no longer fill the index.
2. **Ask once before you fork.** Then all branches share the places of that number.
3. **For a limit on a whole tree, give each branch its share,** or keep fewer sessions. No rule inside a session can do it.

No decision of Tim's is needed for this step to land.
