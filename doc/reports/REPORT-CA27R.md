# Report: step CA27R (choose between the ordinary and the limited product before any record is made)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA27.md` (PR 1016), CA27R · Trace [`doc/trace/CA27R.md`](../trace/CA27R.md) · Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de`, a `main` with CA26M and CA26N (PRs 1038, 1011) · Sources [`agda/clients/CA27R/`](../../agda/clients/CA27R), [`agda/test/refused/CA27R/`](../../agda/test/refused/CA27R), [`agda/ca27r/`](../../agda/ca27r)

## 1. Answer

**The choice can be made from the source term alone, and it is never wrong about answers.** It reads the term and what the caller says of the variables. It sees no tree, no fuel, no decision and no record. For every forecast, every way to act on it and every allowance the result is the ordinary search's: the same answers in order, the same status, the same decisions and spare fuel. There is no premise.

**The choice costs less than a microsecond, and it picks the faster product in four of six cases.** All answers, ms for one request:

| Program | Forecast | Ordinary | Limited, enough room | Limited, one entry too few | The choice |
| --- | --- | ---: | ---: | ---: | ---: |
| `captured 40` | shared first | 95 | 19 | 25 | **19** |
| `early 25` | shared first | 28 | 7.0 | 8.1 | **6.9** |
| `loose 40` | shared first | 129 | 11 | 132 | **11** |
| `triangle 60` | shared only | 13 | 31 | 32 | **13** |
| `late 25` | unknown | 22 | 19 | 20 | 21 |
| `barren 60` | shared first | 14 | 31 | 32 | **31** |

**A right forecast can still be a bad choice.** `barren` is new here. Its shared draws do come first, as the forecast says, and then nothing is left to choose. Each record serves one success, for every number, fuel and decision (`barren-no-reuse`). The choice then takes 2.3 times as long as the ordinary product.

**Making records also delays the first answer.** It comes after 0.8 to 17 ms instead of about 0.01 ms.

## 2. How it is built

**The choice** (`Choice`). A policy turns each forecast of CA26M into a product. `where-it-pays` takes the limited product (CA26N) for "shared first" and the ordinary one for "shared only". What to do for "unknown" is up to the caller.

**Three forms of the result:** an outcome, one with each pair's decisions and spare fuel, and a stream whose first answer can be read alone.

**A program** (`Chosen`) is given by its source term, what the caller says of its variables, and the pair it gives. Nothing ties the term to the pair in the statements about answers. So even a forecast for another program would cost time and not correctness.

## 3. What is proved

| Statement | Name | Premise |
| --- | --- | --- |
| Answers in order, with status, are the search's | `chosen-search` | none |
| So are each pair's decisions and spare fuel | `chosen-traced` | none |
| So is the stream | `chosen-decoded` | none |
| The entries made are at most the allowance for each way through the shared draws | `entries-foreseen`; for the programs `captured-entries`, `early-entries`, `barren-entries` | the forecast isn't "unknown", and the caller's word is true |
| No record of `barren` serves twice | `barren-no-reuse` | all keys of the second field are noted |

**The bound on entries is sharper than CA26N's.** That one allows a full record for each success of the first field. With the forecast it is one for each way through the shared draws: for `captured 40` that is 41 instead of 861. It counts entries of abandoned records too.

**The premise is needed.** `late 2` has three ways through its shared draws and room for three entries, so the bound would be 9. It makes 18 (`without-forecast`).

**A wrong word of the caller** makes the forecast wrong and the bound with it, and no answer (`wrong-word`, `more-than-said`).

**These statements count entries.** They bound no time, no bytes, and not the work of collecting keys.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, 79 requests. About 3.4 ms for the start are taken off, and repeated requests are divided. Ranges are mostly within 5% of the median. `recorded/` has ranges, allocation and all samples.

**The choice alone,** 200,000 times with the caller's word changing each time: 0.07 to 0.62 microseconds each.

**Preparation before the first output,** ms:

| Program | Ordinary | Limited, enough room | Limited, no room | The choice |
| --- | ---: | ---: | ---: | ---: |
| `captured 40` | 0.01 or less | 3.9 | 3.8 | 3.9 |
| `early 25` | 0.01 or less | 0.75 | 0.74 | 0.76 |
| `loose 40` | 0.01 or less | 5.6 | 3.8 | 5.6 |
| `barren 60` | 0.01 or less | 17 | 17 | 17 |
| `late 25` | 0.01 or less | 0.76 | 0.73 | 0.01 or less |
| `triangle 60` | 0.01 or less | 17 | 17 | 0.01 or less |

**Nearly all of this wait is the collection of the second field's keys,** and no allowance limits it. With no room at all the wait is as long, except in `loose`. Counted in the compiled `captured 12`: 181 nodes of the second tree are walked and 12,049 comparisons of keys are made before the first answer, against 22 in the ordinary product. The forecast itself is entered twice.

**Overflow.** One entry too few costs little where the records shrink, since only the largest is given up (`captured` 25 ms instead of 19). In `loose` there is only one record, so the whole gain is lost: 132 ms. With no room the limited product is up to 2.7 times slower than the ordinary one (`barren` and `triangle`, 36 and 37 ms).

**Reuse,** counted by the account for the number 12, with fuel for everything:

| Program | Shared draws | Records used | Successes that use them | Entries |
| --- | --- | ---: | ---: | ---: |
| `captured` | first | 13 | 91 | 91 |
| `early` | first | 13 | 169 | 91 |
| `loose` | none | 1 | 13 | 91 |
| `barren` | first, and nothing after them | 13 | 13 | 91 |
| `triangle` | the only ones | 13 | 13 | 91 |
| `late` | last | 169 | 169 | 1,183 |

**The shared-last program surprises a little.** No record of `late` serves twice, and the limited product is still 15% faster for all answers, 19 ms against 22. Taking "unknown" as limited gains that, and pays 0.8 ms before the first answer. One program is no evidence for a rule.

**Without the caller's word** that 40 is a plain number, `captured` is "unknown", and the choice takes 96 ms. The word is worth the factor of five.

**Live memory:** `barren 60` holds 1.22 MB instead of 0.34, `triangle 60` 0.35 with the choice instead of 1.23. In the other programs the products differ by less than 0.06 MB.

## 5. Controls

**Closed cases by `refl`,** with results written by hand: every answer of `captured 1` for both products and three allowances, the entries with enough room (6), one too few (5) and none (0), and what is chosen for each program.

**Four refused files,** each with an accepted twin: `LateIsLimited`, `BarrenReuses`, `AbandonedIsFree`, `LateIsBounded`.

**The compiled program** agreed with an account in Python on 39,224 requests, 40 of them with results written by hand. The account lists ways and joins them, and doesn't search. It also confirms the bound on entries up to the number 6, and finds that it fails for the two programs with "unknown" whose shared draws don't come first.

**Five wrong choices,** all noticed on the small numbers:

| Wrong | Requests that differ |
| --- | ---: |
| "unknown" is taken as "shared first" | 1,114 |
| records are made where nothing comes after the shared draws | 219 |
| the allowance is taken for the fuel | 2,399 |
| the ordinary product forgets the caller's decisions | 1,232 |
| the ordinary product reports entries | 1,261 |

**The first two change no answer.** Only the requests for the chosen product and for the entries show them.

## 6. Limits

- **The forecast doesn't know numbers.** `barren` asks for a number up to 0. A criterion that sees "nothing left to choose" would have to look at values.
- **One policy for a whole request.** Whether the first answer or all answers matter isn't asked. For a client that reads only one answer the ordinary product is always right.
- **CA26R's continuation policy stays out,** as the brief says.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Use the choice where all answers are wanted,** with "unknown" taken as the ordinary product. It keeps the gains of the limited product and avoids the loss in `triangle`.
2. **Use the ordinary product where the first answer matters.**
3. **Look at the collection of keys next.** It makes up the wait before the first answer, and the allowance doesn't limit it.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27r/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes 1 to 9 minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca27r/roots.txt)`. Inventory: `agda/caf3/inventory/CA27R.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=7d2ed620e4f2d8f172b2ced959d7d703ca1903de agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
