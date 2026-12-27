# Report: step CA26I (a checkpoint found by counting answers)

26 December 2026 · Claude for Timothy Barbour · Brief CA26I in `doc/TASK-AGDA-CA26.md` (PR 975) · Trace [`doc/trace/CA26I.md`](../trace/CA26I.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26I/`](../../agda/clients/CA26I), [`agda/ca26i/`](../../agda/ca26i), [`agda/test/refused/CA26I/`](../../agda/test/refused/CA26I)

## 1. Answer

**Yes, a caller can halve on the number of answers.** Ask one session for k answers within w transitions. The number that comes only grows with w. So a caller that sees nothing but this number finds the earliest transition that gives the k-th answer, or learns that there is none within its limit L.

- It makes at most 1 + n probes if L is at most 2^n. If the answer is absent, or k is 0, it makes one probe or none.
- The place is a stored number. If the session was reached with the number N, and the place is e, then N + e brings either store to where the k-th answer has just come.
- **But it is the most expensive way.** Each probe walks up to the place again, and so the work is up to e for each probe. Going on with one session costs e transitions in all. A single counted request costs e too, and its reply *is* the number.

So halving is only for a caller that has a number of answers, no retained session, and replies without their cost. The shared session reports the cost, so its clients don't need this.

## 2. The callers

| | What it does | Probes or requests | Transitions |
| --- | --- | --- | --- |
| `locate` | First L. If that gives k answers, halve | At most 1 + n | At most e for each probe |
| `locate`, opened again for each probe | The same, from the stored number N | The same | N more for each probe |
| `keep-on` | One transition at a time, until k answers have come | e | e |
| One counted request | Reads its own cost | 1 | e |

A caller is a value of a type `Caller`: the next quota, and what to do with the *number* of answers. It can't read an answer, a status or a cost: `ReadsTheCost` is refused by the type checker. The program counts the work beside it.

The first probe is made with L itself. This tells absence at once, and all later quotas are smaller.

## 3. What is proved

For any session of either store, unless a history is named. So it holds for every reachable session.

| Statement | Name |
| --- | --- |
| The number of answers grows with the quota, from 0 | `Reading.grows`, `none-at-first` |
| `locate` returns the least quota within L that gives k answers, or `nothing`, and then L gives fewer | `Right.found` |
| Only one result is right in this sense | `Halving.one-result` |
| At most 1 + n probes if L ≤ 2^n | `Right.few-probes` |
| No probe makes more than e transitions, and all together at most e for each | `Right.probe-cost`, `work-found` |
| Absent: one probe, of at most L transitions | `Right.work-absent` |
| The program's two counters are these numbers, and opening again adds N for each probe | `Right.tallied`, `reopened` |
| Going on finds the same place | `Right.going-on` |
| The cost that one request reports is the place | `Right.as-costs` |
| N + e is a stored number for the place, on either store, for every later caller | `Right.checkpoint` |

`Halving` is about any function that grows and begins with 0. It knows nothing of sessions.

## 4. Why not equal pages

Two pages can differ for a small quota, agree for larger ones, and differ again. `Wrong.by-pages` is `locate` itself, for a number that is 1 if the pages differ. For two places of one small search the pages differ from 2 transitions, are equal for 3 to 6, and differ at 7. With the limit 6 it finds nothing, and with 8 it returns 7. The right number is 2.

A second trap is nearer. A caller that asks for *as many answers as transitions* and takes "exactly k" as the sign is wrong too, since a larger page has more than k (`Wrong.exactly`). Either ask for k, or test for at least k.

## 5. Controls

By computing, on both stores (`Controls`): k = 0; the first answer, with a limit just at it and one below; the last answer, with one more transition before the end; an answer that doesn't exist, with a large limit; a place in the middle, and a session that is over; three equal answers, which are counted one by one; a gap of 16 transitions between two answers; and a stored number after a history.

`ca26i/run.py check` compiles the client. It printed what an independent model expects for 23,520 small requests, 5,880 to each of the four callers, and 10 written by hand. The model halves with two ends, and is itself compared with the definition. 1,608 of 5,880 requests tell the wrong caller. GHC counted exactly the model's transitions in 40 larger runs, for each caller and store.

## 6. Work, compiled

Median of seven interleaved rounds after a warm-up, normal optimisation, each run a new process, so the start is included. Store: compressed paths. Raw data and both stores: `agda/ca26i/recorded/`.

| Search | Caller | Probes | Transitions, with replays | ms (least to most) | Allocated MB | Most live MB |
| --- | --- | --- | --- | --- | --- | --- |
| The 32,768th of 65,536 answers | Halving | 19 | 1,802,241 | 437 (408 to 594) | 1,657.5 | 7.14 |
| | Going on | | 98,304 | 48 (42 to 60) | 115.7 | 0.05 |
| | One request | 1 | 98,304 | 41 (36 to 52) | 98.9 | 3.17 |
| The 100th after the number 98,000 | Halving, session kept | 19 | 103,592 | 48 (37 to 54) | 102.1 | 3.16 |
| | Halving, opened each time | 19 | 1,867,592 | 410 (398 to 552) | 1,687.5 | 7.14 |
| | Going on | | 98,297 | 39 (35 to 52) | 97.4 | 3.17 |
| One answer after 2^17 nodes | Halving | 19 | 2,490,627 | 2,788 (2,519 to 2,997) | 1,826.6 | 35.26 |
| | Going on | | 131,087 | 245 (227 to 370) | 139.2 | 30.52 |

The time follows the transitions. Halving takes about nine to eleven times as long as going on where the place is far from the session, and little more where it is near. Live data was read with frequent collections, in a run of its own.

## 7. Limits

- The caller has to know L. Without a limit it could double the quota first. That isn't written here.
- The probe bound is from above only. That no caller needs fewer isn't claimed.
- `checkpoint` is stated as equal notes for every budget. By CA24C no caller sees a difference then.
- `work-found` bounds the work by the number of probes times e. The runs above come close to it, since most quotas lie beyond the place or near it.
- The timings are of one machine and four searches.

## 8. Recommendation

1. **Keep the cost of requests in the interface.** With it, one request gives the checkpoint.
2. With a retained session, go on.
3. Halve only if neither is there, and then on the number of answers, never on equal pages.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26i/run.py check'`, about two and a half minutes
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26i/run.py measure DIRECTORY'`, on an idle machine
- `agda/caf2/run.sh roots $(cat agda/ca26i/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`
- `CLEAP_AGDA_BASE=aa683e364f5bcb4fb99c9f21cb377e7c0590e88b agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda, and for the compiled runs GHC. No proof depends on the Python model.
