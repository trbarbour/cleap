# Report: step CA31N (summaries of second trees that are kept from call to call)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA31.md` (PR 1259), CA31N · Trace [`doc/trace/CA31N.md`](../trace/CA31N.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31N/`](../../agda/clients/CA31N), [`agda/test/refused/CA31N/`](../../agda/test/refused/CA31N), [`agda/ca31n/`](../../agda/ca31n)

## 1. Answer

**A sequence of products can share summaries of their second trees, within two limits of their own.** One limits how many summaries are kept, the other how many keys they have together. Every call gives the ordinary search's replies whatever is on the shelf, and keeps its own places and work (`session-fine`).

**Key preparation dominates the first pair when it is done first.** A call that prepares its keys and has none on the shelf spends 54% to 98% of its time before the first pair on them. Finding a summary on the shelf saves that part. The record for the first success is still made before the pair.

**The quickest first pair needs no summary at all.** A call that keeps nothing searches its first success, and is faster than one with a summary from the shelf.

ms for one call that asks for the first pair only:

| Trees | Keys | Keeps nothing | Keys first, not on the shelf | From the shelf | Part of the keys in the third column |
| --- | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 43 | 0.16 | 0.72 | 0.33 | 54% |
| `loose 40` | 80 | 0.06 | 8.6 | 2.4 | 72% |
| `captured 40` | 80 | 0.03 | 6.4 | 0.20 | 97% |
| `triangle 60` | 120 | 0.04 | 28 | 0.65 | 98% |
| `common-last 5` | 10 | 0.02 | 0.69 | 0.06 | 91% |
| `woven 6` | 12 | 0.02 | 4.2 | 1.8 | 56% |

"From the shelf" is computed: the time of 20 calls with a shelf, less the first of them, divided by 19. The last column follows from it.

**For a reader of all pairs the shelf saves time where keys are dear:** 48 ms to 20 in `triangle 60`, 25 to 16 in `loose 40`, 31 to 24 in `captured 40`. In the other three the medians are 3% to 11% lower, within or near the spread of the samples.

## 2. How it is built

**A summary is stored under a label:** the name, the fuel and the caller's decisions (`Shelf.Label`). It is CA30N's `Known-keys` for that label's tree, and its type says so. A summary found by comparing labels therefore needs no further check, and no tree is compared.

**The shelf is a list, the last one used first.** After each new summary, `trim` goes from the front and keeps what still fits. A summary that is too large by itself is not kept and drives nothing out.

**What a call does when its summary is missing is the caller's choice** (`Prepare`):

| Choice | Before the first pair | On the shelf afterwards |
| --- | --- | --- |
| `nothing-kept` | nothing: CA30N's call, which buys keys at its second success | nothing |
| `at-once w` | finds the keys for at most `w` visits, and uses them | the summary, if `w` was enough |
| `for-later w` | nothing. The keys for the shelf are found only when somebody asks about the shelf | the same |

**Why `for-later` finds keys twice.** CA30N's call buys keys inside its stream, and a stream can be read partly or not at all. The shelf can't depend on how far a reader went. So the shelf's keys are separate work with its own limit, and are reported separately (`prepared`).

## 3. The contract

| Statement | Name |
| --- | --- |
| Two summaries for one label have the same tree part and the same keys. So what a look finds is what finding the keys again gives, for the same name interpretation, fuel and decisions | `kept-or-found` |
| Every reply of a sequence is the ordinary search's, with order, multiplicity and status | `session-fine`, `Fine.same-results` |
| Every call keeps its own places and work | `Fine.own-limits` |
| The visits for the shelf's keys are at most the work given for them | `Fine.key-work` |
| After every call the shelf has at most `most` summaries, and at most `room` keys in all | `session-fine`, `trim-within`, `in-front` |
| What was put on the shelf and fits is found by the next look | `put-found` |
| The replies don't depend on the shelf | `any-shelf` |

**The only premise** is that the shelf at the start is within its limits. The empty shelf is (`from-empty`), so a sequence from the beginning has none.

**The meaning of names is fixed for a shelf.** `Shelves` takes the function from names to trees as a parameter. A shelf used after a name got another tree doesn't type-check, even if the new tree has the same keys (`ChangedMeaning`).

## 4. Controls

**Closed cases by `refl`,** results written by hand first (`Controls`):

- **A changed decision under the same name:** `another-decision` finds its own keys and both summaries stay. `opposite` compares the replies.
- **Eviction:** `both-kept` has room for three keys. `driven-out` has one key less, and the first summary is gone.
- **Zero capacity:** `no-capacity`, with no summary allowed. Each call pays for its keys again.
- **Others:** a summary too large by itself, work for keys one visit short, keys prepared for a later call.

**Three refused files,** each with an accepted twin: `OtherDecisions`, `ChangedMeaning`, `OneTooMany`.

**The compiled program** agreed with an account in Python on 1,500 random sequences with 7,452 calls. 789 calls were served from the shelf, and 2,890 had an earlier decision. The account simulates the shelf by itself and takes the pairs and records from the accounts of CA29M and CA30N. 13 more requests have results written by hand.

**Seven changed programs,** all noticed:

| Wrong | Sequences that differ |
| --- | ---: |
| a summary is found by name and fuel, whatever was decided | 186 |
| a summary that is used isn't taken from its old place | 391 |
| a summary that doesn't fit stays | 319 |
| the number of summaries has no limit | 465 |
| the last one used isn't moved to the front | 6 |
| keys for later cost nothing | 970 |
| visits that found no keys cost nothing | 386 |

Agda refuses the first one as it stands. It needed a false postulate, in a copy.

## 5. Counts

Visits before the first pair, and comparisons of keys in 20 calls that ask for the first pair only (GHC's counts):

| Trees | Visits for the keys | Visits for the first record | Compared, keeps nothing | With a shelf | At once without a shelf |
| --- | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 655 | 655 | 0 | 3,151 | 29,580 |
| `loose 40` | 1,721 | 1,721 | 0 | 36,840 | 706,020 |
| `captured 40` | 1,721 | 82 | 0 | 38,440 | 707,620 |
| `triangle 60` | 3,781 | 122 | 0 | 117,630 | 2,307,000 |
| `common-last 5` | 2,047 | 68 | 0 | 3,936 | 42,620 |
| `woven 6` | 8,191 | 8,191 | 0 | 8,438 | 163,820 |

**Visits alone don't tell the time.** In `loose 40` keys and record need the same visits, and the keys take 72% of the time. The comparisons are the difference: nearly all of them find out whether a key is new. No limit covers them, as in CA30N.

## 6. Measurements

Medians of seven interleaved rounds after a warm-up, 57 sequences of 20 calls, every output compared. None was stopped or left out. The start of the program, 4.5 ms, is taken off. Ranges, allocation and samples are in `agda/ca31n/recorded/`.

**All pairs,** ms for one call:

| Trees | Keeps nothing | At once, shelf | At once, no shelf | For later, shelf |
| --- | ---: | ---: | ---: | ---: |
| `nested 40` | 17.7 | 16.6 | 17.7 | 17.1 |
| `loose 40` | 24.6 | 16.2 | 22.7 | 16.6 |
| `captured 40` | 30.9 | 24.4 | 30.0 | 23.9 |
| `triangle 60` | 48.5 | 20.0 | 47.8 | 21.6 |
| `common-last 5` | 31.2 | 30.3 | 30.3 | 29.0 |
| `woven 6` | 46.0 | 41.1 | 42.6 | 40.4 |

**When the shelf is too small, or decisions change:**

| Sequence | First pair | All pairs |
| --- | ---: | ---: |
| two names in turn, room for both | 2.0 | 20.8 |
| the same, room for one | 7.4 | 26.4 |
| one name, the same decision each time, one place | 0.18 | 0.86 |
| the same, the opposite decision in turn | 3.2 | 15.3 |

The last two rows differ in the size of the problem as well as in the shelf, because the opposite decision leaves more pairs.

**Live memory** in 20 calls is at most 1.7 MB for first pairs (`woven 6`), and 0.1 MB when nothing is kept. For all pairs the call itself dominates, and the shelf makes no difference that shows. These are highest values at small collections. They include the making of the keys, and so don't isolate what the shelf holds.

**`for-later` costs a sequence little here,** because one of 20 calls finds keys twice. The program prints no shelf for the timed requests, so the keys are found when the next call looks. A single such call in `triangle 60` that asks for its first pair allocates 135 kB, as `nothing-kept` does, and `at-once` 3,175 kB.

## 7. Limits

- **The room counts keys and not memory.** A summary also holds the part of the tree that the fuel can reach. That part can be much larger than its keys: 8,191 visits for 12 keys in `woven 6`. A limit in nodes would need the size of that part in the summary.
- **Decisions are compared as lists.** A decision that the second tree never asks about, or another order, gives another label. The call then misses, and its reply is still right.
- **Fuel is compared exactly.** A summary for more fuel isn't used for less.
- **A look compares labels one after another,** and decisions only when name and fuel agree. Sequences with many summaries weren't measured.
- **Laziness is measured, not proved.** One host, one build: Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags.

## 8. Recommendation

1. **Keep nothing for callers who read the first pair only.** It is the fastest in all six problems, by a factor of two or more.
2. **For callers who read everything and name their trees, `for-later` with a small shelf is the best choice.** The first call's first pair stays quick, and later calls save the keys, but pay for their first record before their first pair.
3. **Don't install it yet.** It pays only if a caller repeats a name with the same fuel and decisions. A limit in nodes should come before that.

Nothing is installed by this step.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca31n/run.py check'`, and `count`, `fault`, `memory`, `measure 7 raw.csv`. Each takes 1 to 5 minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca31n/roots.txt)`. Inventory: `agda/caf3/inventory/CA31N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh`. CI runs all of it.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
