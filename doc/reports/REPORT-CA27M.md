# Report: step CA27M (one limit for all records that are alive together)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA27.md` (PR 1016), CA27M · Trace [`doc/trace/CA27M.md`](../trace/CA27M.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27M/`](../../agda/clients/CA27M), [`agda/test/refused/CA27M/`](../../agda/test/refused/CA27M), [`agda/ca27m/`](../../agda/ca27m)

## 1. Answer

**One allowance can bound all records that are alive together, and no result changes.** CA24N's product makes a record of the second tree for each scope of the first. Scopes lie in each other, so their records can be alive together. Here they all take their places from one allowance and give them back. Entries of live records and free places are the allowance at every point (`live-kept`). There are never more entries than the allowance, those of a record that is just being given up included (`live-bounded`). Ordered answers, decisions, spare fuel and status are the ordinary search's for every allowance, zero included (`live-traced`).

**A limit for each record doesn't give this.** With `nested 40`, a shape made for this step, 40 records lie in each other. The largest has 328 entries, and all together have 6,880.

| `nested 40`, all answers | Entries at one time | Live memory | Time |
| --- | ---: | ---: | ---: |
| A search at each success | | 0.18 MB | 21 ms |
| Allowance 0 | 0 | 0.19 MB | 23 ms |
| 328: only the outermost record finds room | 328 | 0.25 MB | 28 ms |
| 3,440: half of them | 3,440 | 0.82 MB | 23 ms |
| 6,880: all of them | 6,880 | 1.45 MB | 13 ms |

**Live memory follows the entries.** In `nested` each entry costs 183 bytes, for 40 levels and for 80. In `loose 40` it's about 300 bytes, since an entry holds the decisions of its own way. So the allowance is a bound on entries and no bound on bytes.

## 2. How it is built

**The free places go through the walk** (`Live.Run`). A record is made in what is free. It takes a place for each entry. When its scope ends, the places go back, and the walk goes on with them. The parents' records stay where they are meanwhile.

**A record that doesn't fit is given up.** Its making stops at the first entry without a place (`Room.fill`), and nothing of it is handed out. The successes of its scope search the second tree. The scopes below it try again with what is free.

**A record that nobody else asks for isn't made.** Where no later success of the scope can come, the success searches. A live record with no success left to come gives its places back before the next scope begins. This rule needs no knowledge of the trees: it follows from the way through the first tree. It can be switched off, and the theorems hold both ways.

**The stream tells what happens to records** among the pairs: made, given up, released. The balance is stated over that stream (`Account.Kept`), so it holds at each point where a caller may stop. Without these notes it's the ordinary stream.

## 3. The contract

| Statement | Name |
| --- | --- |
| Without the notes: the pairs in order, with decisions and spare fuel, and the status | `live-means`, `live-traced` |
| Places are neither lost nor lent twice, and at the end no record is alive | `live-kept` |
| Entries at one time are at most the allowance, abandoned ones included | `live-bounded` |
| A record made in a room is the whole record or nothing, and what it takes and leaves is the room | `fill-right`, `limited-fits` |

All hold for all pairs of trees, fuel, decisions of the caller and allowances, without a premise. **The balance is about the notes in the stream.** That the compiled program holds a record no longer than its notes say isn't proved. Section 4 measures it.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, 84 requests. ms for one request: each was repeated 4 to 40 times in a run, and about 4 ms for the start are taken off. `recorded/` has ranges, allocation and every sample.

**All answers.**

| Trees | Search | Stream | A search at each success | CA24N | Allowance 0 | One entry too few | Enough | Enough, without the rule |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 36 | 26 | 21 | 16 | 23 | 14 | 13 | 14 |
| `loose 40` | 159 | 146 | 147 | 9 | 150 | 153 | 10 | 10 |
| `captured 40` | 113 | 109 | 111 | 23 | 120 | 98 (20 of 41) | 18 | 19 |
| `triangle 60` | 18 | 17 | 15 | 35 | 34 | | 39 | 34 |
| `common-first 5` | 22 | 10 | 8 | 6 | 9 | 9 | 3.5 | 3.5 |
| `common-last 5` | 23 | 10 | 8 | 30 | 9 | | 9 | 10 |

- **With many small records one place too few costs little.** In `nested 40` only the innermost record is lost. With one large record it costs the whole gain.
- **A middle allowance may gain nothing.** In `nested 40` the outer records take the places first. Half of the places gave no gain in time.
- **The rule saves entries and hardly any time.** `common-last 5` makes none in the place of 32,768 and needs half the allocation. `triangle 60` stays twice as slow as the search. That time goes into the second tree's keys and the comparison with them.

**The first answer.** The two streams without records need 0.1 ms at most. With records it's 0.4 ms for `nested 40`, 4.4 to 6.5 for `loose 40` and `captured 40`, and 20 for `triangle 60`. An allowance of 0 hardly shortens that, because most of it is the collection of keys.

**Live memory,** sampled at frequent collections, against the account's highest number of entries:

| Trees | A search at each success | Without records | Middle | All | CA24N, as an outcome |
| --- | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 0.18 MB | 0.19 (0) | 0.56 (2,000) | 1.45 (6,880) | 1.86 |
| `nested 80` | 0.44 | 0.48 (0) | 2.87 (13,000) | 5.33 (26,560) | 6.77 |
| `loose 40` | 0.17 | 0.41 (0) | | 0.67 (861) | 0.69 |
| `common-last 5` | 0.17 | 0.23 (0) | | 0.27 (32, without the rule) | 7.89 |

**CA24N's outcome keeps all pairs till the end,** which is most of its memory in `common-last`.

**Counted in the compiled program,** `nested 8`, all answers: with 72 places 1,341 nodes of the second tree are searched, with 351 places 255, with 352 places 179. The 179 belong to the successes that nobody follows. The program looks at one entry more than there is room for, which is how it learns that it must give up. The proofs count the entries that got a place.

## 5. Controls

**Closed cases by `refl`,** results written by hand:

- **Two records that would each fit in four places, and not together** (`not-together`). They have three entries and two. The outer one has already given out pairs when the inner one is given up. With five places both fit (`both-fit`).
- **No place at all** (`none-at-all`), and room for the inner record only (`only-inner`).
- **The pairs are the same in all of these** (`same-pairs`).
- **The entries of an abandoned record are counted** (`charged`).
- **Records given back early,** and the same trees without that rule (`given-back-early`, `kept-till-the-end`).
- **A cut, and a decision of the caller.**

**Four refused files,** each with an accepted twin: `BothAlive`, `GivenUpIsFree`, `NeverReleased`, `CutForgotten`.

**The compiled programs** agreed with an account in Python on 75,433 requests, 29 of them with results written by hand. The account lists ways and joins them. It gets the fate of each record from the list of successes, without a search.

**Six wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| a released record gives no places back | 163 |
| the places of a live record are lent again | 10 |
| after a record is given up, the search starts from the caller's decisions | 466 |
| a record that is given up gives no pair | 1,846 |
| a record is made with the caller's decisions only | 1,491 |
| a scope that isn't over is called so | 3,084 |

**The first two give the right pairs.** Only the notes show them. Taking out the proofs alone changes nothing, as it should be.

## 6. Limits

- **Entries aren't bytes.** Not counted are the collected keys, the size of an entry's decisions, the pairs that a caller keeps, and what waits to be done after the current success. The last one grows with the depth of the first tree.
- **It's no bound on work.** A record without entries can cost any amount of search, and a scope can give up its record after any amount of it.
- **First come, first served.** An outer record takes places that would do more good further in. Nothing here chooses.
- **An abandoned record isn't tried again** in its scope, though places may become free.
- **One search.** The allowance isn't shared between searches.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors.

## 7. Recommendation

1. **If the scoped product gets a limit, use this one and not one for each record.** It bounds what a caller cares about, and costs nothing measurable when it's large enough.
2. **Keep the rule for successes that nobody follows.** It makes no record that can't serve twice, and it's proved with the rest.
3. **Set the allowance as a guard,** well above the need. It's no means of choosing between records and search.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27m/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes one to ten minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca27m/roots.txt)`. Inventory: `agda/caf3/inventory/CA27M.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
