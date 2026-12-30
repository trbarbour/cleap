# Report: step CA35I (a third kind of query for the shared driver)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35I in `doc/TASK-AGDA-CA35.md` (PR 1507) · Follows [CA34I](REPORT-CA34I.md) · Trace [`doc/trace/CA35I.md`](../trace/CA35I.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35I/`](../../agda/clients/CA35I), [`agda/test/refused/CA35I/`](../../agda/test/refused/CA35I), [`agda/ca35i/`](../../agda/ca35i)

## 1. Answer

**CA19F's `bundle` works with `Saved.Driver` as it is.** It has three draws, and the bound of the second one is the value of the first. No part of it had to be left out, and nothing in `Saved` was changed.

A user writes 17 lines beside the imports: 13 that describe the queries, and these four.

```agda
bundle-client : Client
bundle-client = record { queries = bundles ; width = 3 ; fits = λ { (bundle _ _ _) → refl } ; parts = pair }

program : String → String
program = every-line whole-form bundle-client
```

| Proved | For | Name |
| --- | --- | --- |
| **A first process shows some pages, a second one opens its text and shows more. All rows together, in order, and the last status are those of one search that never stopped** | Any queries, pages, quotas, stores and division of the calls | `in-two` |
| If that status is `exhausted`, each row is there as often as in any complete search of the tree | Any queries | `nothing-lost` |
| So the rows are those of CA19F's `ask`, each as often, whatever its solver budget | `bundle`, all numbers | `as-ask` |
| And each row is there as often as the source program derives it | `bundle`, all numbers | `each-once` |

Until now it was proved that the second reply is what the first process would have gone on to say. Here both replies together are compared with the search and with the source.

## 2. An example

`x` is at most 2, `y` at most `x`, `z` at most 2, and `x + 2y + 1 + 3z` is 7. A row is `x + y , z`.

| Process | Request | Reply |
| --- | --- | --- |
| Never stopped | `n l 2 7 2 0 p1,999 p9,999` | `0,2 \| 47 cut`, then `4,0 2,1 \| 138 exhausted` and a text |
| First | `n l 2 7 2 0 p1,999` | `0,2 \| 47 cut` and the text `1.1.419428031564349179.2.7.2.0.47.21.` |
| Second | `o l 90 - 2 7 2 <text> a47 p9,999` | `there`, then `4,0 2,1 \| 138 exhausted` and the same last text |

## 3. The premise about the calls

`in-two` asks that the calls allow at least the number that the first reply shows last. That is all a caller has to know, and they can read it off. With one less, the second process says `missing 1`, shows no page and gives no text.

## 4. What identifies the program

The interface takes one number, the print, from the two functions `numbers-of` and `tree-of` and all code that they reach.

| Change, tried on a copy and compiled | An old text |
| --- | --- |
| `y` at most `b`, in CA19F's source, which the client only imports | `other program` |
| Two bounds exchanged where the client calls the program | `other program` |
| Another query of the same source module | Taken, and the reply is the same |
| **An answer written the other way round (`parts`)** | **Taken. The rows then read `0,4 1,2` in place of `4,0 2,1`** |

**The last line is a trap for clients.** The place in the search is right, so the format does what it promises. But a reader who has kept the rows of the first process now has two notations in one list, and nothing says so. Whoever changes `parts` should also change something that the print sees. The coins and the guide's client have the same trap.

**Name the generated program in `tree-of`, and not the offer.** `tree bundle-offer` is the same tree. But the print would follow the offer too, and any change of its guard would make old texts useless.

## 5. Controls

| Case | Result | Name |
| --- | --- | --- |
| Never stopped; stopped after one row; opened again, also on the other store in two calls | The same rows and last text | `never-stopped`, `stopped`, `reopened`, `in-calls` |
| A page cut after 10 steps, before any row | Its text goes on to both rows | `cut-page`, `from-the-cut` |
| Another bound of `x`, another target, another bound of `z` | `other query` | `other-numbers` |
| The text of a program with `y` at most `b`, same numbers | `other program` | `another-program` |
| 19 calls for 20 | `missing 1`, no page, no text | `one-short` |

Three files must be refused. `WiderBound` opens the text of b = 1 for b = 2. `OneCallShort` says that 19 calls are enough for 20. `ForgottenBound` describes the queries without the bound of `z`: then no proof leads from the numbers back to the query, so the mistake can't reach a program.

## 6. Compiled

- **Stopped and gone on:** 147 places in searches of six queries, and 882 new processes that went on from them, on both stores and with the calls in one, two or three parts. Each showed what the search that never stopped shows. In 17 places the page before had been cut without a row. 186 more had one call too few.
- **The rows** are those of arithmetic, each as often.
- **Texts:** 4,320, judged as by a second account of the stored format in Python.

Times for bounds 20 and 20 and the target 60, which has 70 rows:

| Request | Transitions | ms: median (range) | Allocated, MB | Largest live data, MB |
| --- | ---: | ---: | ---: | ---: |
| Start and stop | 0 | 5.3 (4.1-7.3) | 0.1 | 0.05 |
| Never stopped, 8 pages of 10 | 122062 | 200.2 (177.1-326.1) | 403.4 | 0.59 |
| Stopped once in the middle, second part | 122062 | 230.4 (195.5-370.6) | 403.4 | 0.61 |
| Only made again, to the end | 122062 | 190.4 (183.1-299.2) | 403.3 | 0.61 |
| Stopped after each page, 8 requests | 425226 | 778.3 (623.7-906.0) | 1669.8 | 0.61 |

Going on costs the transitions made again and little else: allocation is the same as for the search that never stopped. The times are noisy, and their ranges overlap for the three loads with 122,062 transitions. Stopping after every page makes the early transitions many times, here 3.5 times as many in all. No request keeps more than 0.61 MB. Raw samples in [`raw.csv`](../../agda/ca35i/raw.csv).

**Compiled in:** 111 modules and no proof. CA19F's generated programs stand in one module with its offers, so the producer of offers and the certifying generator come along, though nothing calls them. A client that generates its program in a module of its own has less.

## 7. Limits

- `in-two` is for one stop. A second stop is covered by `Saved.RepliesRight.resumed`, which holds for a search that was itself opened, but the rows of three processes are not put together in one statement.
- `as-ask` and `each-once` need `exhausted`. After a cut, `in-two` still gives the rows and their order.
- That two programs have two prints is computed for the pairs above, not proved. By accident two could have one, about once in 10^18.
- Agda's compiler, GHC and the Python account are trusted for section 6 only.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35i/run.py check'`, then `measure agda/ca35i` | As in section 6, output in [`recorded.txt`](../../agda/ca35i/recorded.txt). By hand, not in CI |
| `mypy --strict agda/ca35i/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca35i/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 7e6261fac493e606c37f0c6597398a549b8a5fa4` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. There are no unresolved assumptions.
