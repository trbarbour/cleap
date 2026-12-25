# Report: step CA11A (the answer interface apart from the search)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-AGDA-AFTER-474](../TASK-AGDA-AFTER-474.md), CA11A · Trace [CA11A](../trace/CA11A.md) · Base and tested revision `fed85041` with this PR's files · Sources [`agda/clients/CA11A/`](../../agda/clients/CA11A), [`agda/test/refused/CA11A/`](../../agda/test/refused/CA11A), [`agda/ca11a/`](../../agda/ca11a)

> The patch is in the study since step [CA11J](../trace/CA11J.md), and `check.sh` checks the separation. This report describes the study before that. To repeat it, use commit `3f7ca768`.

## 1. Answer

**Yes, the interface can be separated completely, and the change is small.** [`proposed.patch`](../../agda/ca11a/proposed.patch) moves three definitions out of `Kics.Runtime` and the lemmas on lists out of `CA9C.Observers`. The old modules re-export them. Afterwards a client of two providers reaches no search, in its source or in the Haskell generated for it.

| [`CA11A.Report`](../../agda/clients/CA11A/Report.agda), the client with its printing | Before | After |
| --- | --- | --- |
| Modules of the project that its source reaches | 17 | 10 |
| Modules of the project that are generated for it alone | 10 | 9 |
| Of the search, in the source | `Kics.Runtime`, `Kics.Supplies`, `Link.Follow`, `Link.States`, `CA9C.Pairs`, `CA9C.Partial` and more | none |
| Of the search, generated | `Kics.Runtime`, `Link.States` | none |

**A linked program gets smaller only if its provider doesn't search.** With a certified search as provider the program is as large as before (section 5).

**I recommend making this change when the shared pilot is next edited.** That is for the joint review. This PR changes no shared file.

## 2. The change

| Text | Change |
| --- | --- |
| `Kics.Outcome`, new | `Status`, `Outcome` and `Exhausted`, moved from `Kics.Runtime`, which re-exports them |
| `CA9C.Lists`, new | Monoids, folds, reorderings and the rest of `CA9C.Observers` that is about lists alone. `Observers` keeps its part on finished searches and re-exports the rest |
| `CA9C.Partial` | `True` comes from `CA9C.Lists` and is re-exported |
| `Answers`, `Provider`, `Consumer`, `Scores` of CA10A; `Empty`, `Consumer`, `Report` of CA11A | Import lines |

One proof line is different: the last clause of `members` used a composition from a module about trees, and now has a lambda. Every other client keeps its text, since the names that it imports are still where they were.

The patch must fit exactly, with no offset and no fuzz. If someone changes the same lines first, `split.py` stops and says so.

## 3. The client

[`CA11A.Consumer`](../../agda/clients/CA11A/Consumer.agda) takes two values of `Provided e`: an outcome with its `Answers`. It is given no query, tree, fuel or scheduler, and the types offer none.

| Use | What it returns |
| --- | --- |
| Score, `common-total` | One number **with a proof that both providers' totals are that number**, when both have finished; otherwise nothing |
| Lookup, `places` of CA10A | For each answer of the first, the position of that very occurrence in the second, when the second has finished |
| Absence, `ask` | `present` with a derivation, `absent′` with a refutation, or `unknown` |

It is linked with five pairs of providers. The first two show how little is needed, and the others are certified searches from CA10B and CA10J.

| Program | First provider | Second provider |
| --- | --- | --- |
| `Bare` | `Empty.nothing-yet`: a cut that lists nothing | The same |
| `Source` | The source's own list | That list reversed |
| `Left` | The runtime's search | The same, with its own fuel |
| `Both` | The runtime's search | Right-first |
| `Stored` | The runtime's search | The search on a trie, whose join waits |

All 17 requests in [`expected.txt`](../../agda/ca11a/expected.txt) give the lines that I wrote by hand before the first run, both without the patch and with it. Three of them:

| Request | Outcomes | Places | Total | Verdicts |
| --- | --- | --- | --- | --- |
| `Both`, pair of zeros, about (0,0) | twice (0,0), from each | **1 0** | 0 | present, present |
| `Left`, pair of zeros, about (0,0) | twice (0,0), from each | 0 1 | 0 | present, present |
| `Both`, up-to 2, fuels 1 and 2, about 0 | cut with 2; exhausted 0 1 2 | 2 | none | **unknown**, present |

The first two rows have equal lists of answers. The duplicates are told apart by the evidence alone, so the evidence has to be there when the program runs. Nothing in it is erased.

## 4. Why an empty cut can't say that a value is absent

The empty cut has a certificate for every program (`Empty.empty-cut`): all four fields hold because there is no position to speak about. Suppose a certificate and an unlisted value were enough for absence. Then the program `zero` would not yield zero, which it does: [`cut-says-nothing`](../../agda/clients/CA11A/Controls.agda) is that proof. With `Exhausted` as a premise it is a theorem (`finished-says`).

So `ask` answers `unknown` for the empty cut, for every program and every value (`empty-cut-unknown`). [`AbsentAfterCut`](../../agda/test/refused/CA11A/AbsentAfterCut.agda) must be refused: it asks the cut for absence, and its twin asks a finished run. [`TwoExpressions`](../../agda/test/refused/CA11A/TwoExpressions.agda) must be refused too: it looks up answers of one expression in a provider of another.

## 5. Cost of each provider

Counted by `split.py link`. "Linked" are the modules of the project that GHC reaches from the program. Agda writes some more that nothing imports.

| Program | Linked modules, before and after | Bytes of their Haskell | Bytes of the stripped program | `Kics.Runtime` linked |
| --- | --- | --- | --- | --- |
| `Bare` | 13, 12 | 150,261, 105,873 | 1,130,264, 1,103,160 | yes, **no** |
| `Source` | 16, 15 | 268,959, 224,560 | 1,205,752, 1,178,648 | yes, **no** |
| `Left` | 48, 49 | 1,999,072, 1,997,772 | 1,944,536, 1,944,472 | yes, yes |
| `Both` | 49, 50 | 2,000,678, 1,999,378 | 1,944,696, 1,944,632 | yes, yes |
| `Stored` | 53, 54 | 2,023,166, 2,021,978 | 1,954,680, 1,954,616 | yes, yes |

The first certified search adds about 770 kB to the program. A second one adds almost nothing, 160 bytes for right-first and 10 kB for the trie, since they share their proofs and programs.

**When run.** One request, up-to 60 with fuel enough, makes the client look up 61 answers, add both totals and prove an absence. Medians and ranges of seven interleaved samples after one that isn't counted, each with its answer checked ([`samples.csv`](../../agda/ca11a/samples.csv)):

| Program | Patch | CPU, ms | Elapsed, ms | Allocated, MB | Most live memory seen, kB |
| --- | --- | --- | --- | --- | --- |
| `Left` | before | 50 (46 to 65) | 51 (47 to 66) | 19.6 | 188 |
| `Left` | after | 51 (51 to 71) | 52 (52 to 72) | 19.6 | 188 |
| `Both` | before | 664 (654 to 883) | 664 (653 to 885) | 106.3 | 168 |
| `Both` | after | 814 (731 to 1040) | 813 (731 to 1039) | 106.3 | 168 |
| `Stored` | before | 47 (46 to 66) | 48 (46 to 67) | 19.9 | 116 |
| `Stored` | after | 53 (51 to 70) | 54 (51 to 71) | 19.9 | 116 |

**The patch changes neither allocation nor live memory, but `Both` was about a fifth slower after it.** I looked further. Under Valgrind the two programs execute 6,122 and 6,123 million instructions, a difference of 0.02%, and nearly all of it is in the same place. In 16 more pairs of runs, taken in alternating order while other checks ran, the difference was about a tenth. So the patched program does the same work, and I think that the rest comes from where the linker puts the code. I haven't shown that.

`Both` takes 13 to 16 times as long as `Left` for the same number of answers. Its two providers list them in opposite orders, so I expect the cost in following the evidence to each position, and not in the search. I haven't separated the two. Time to build isn't measured.

Runs: 4 cores of an Intel Xeon at 2.10 GHz, nothing else running, request `0 60 60 60 61 0`, one GHC program without threads. No case was cut off.

## 6. Controls on the import check

`split.py check` compares what the client reaches with a list of allowed modules, and prints the way to anything else.

| Put into `CA9C.Lists`, which the client reaches through CA10A | Source | Generated |
| --- | --- | --- |
| `import Kics.Runtime`, not used | **caught**: `Report → Consumer → Scores → Lists → Kics.Runtime` | not there |
| The same, used in one definition | **caught** | **caught**: `Report → Consumer → Lists → Kics.Runtime` |
| `import Kics.Outcome`, the allowed twin | accepted | accepted |
| Nothing, but without the patch | caught | caught |

Agda accepts all of these files, so only the check notices. **The source graph is the stronger test.** Agda writes no import line for a module that nothing uses, so a check of generated code alone would miss the first row.

## 7. What else has to change

I applied the patch to a clean copy and ran the study's checks and the older steps' scripts there.

| File | Why it names something that moved | Change |
| --- | --- | --- |
| `agda/scripts/check.sh` | Two searches of generated code for `Kics.Runtime.T_Outcome_` | They look for `Kics.Outcome.T_Outcome_` |
| `agda/expected/core-imports.txt` | The imports of CA8's proof | One more line |
| `agda/ca10a/closures.txt`, `generated.txt` | CA10A's closures | Regenerated |
| `agda/ca10a/run.sh`, `extracted.txt` | Its trial of this extraction, which edits the old text | The trial is done, so both are removed |
| `agda/ca10b/imports.txt`, `agda/ca10e/closure.txt` | Closures | Six lines and four lines more |

All of these are in the patch. No other script that I ran needed an edit. `agda/caf1/recorded/exposure.txt` and `agda/caf2/recorded/roots.tsv` also name the old modules, but they record past runs and should stay as they are.

Run on the patched copy, all passing:

- `agda/scripts/check.sh`, all seven parts;
- the scripts of CA9A, CA9B, CA10A, CA10B, CA10D, CA10E and CA10G;
- CA10C's `check` and `closure`, CA10F's `check`, `fault` and `roots`, CA10J's `check` and `trial`;
- CAF2's root check, on the modules of section 8.

The scripts of CA9A, CA9B, CA10A to CA10C, CA10E and CA10G and CA10J's `check` ran on `c524fd6a` with the patch. `fed85041` differs from it under `agda/` only in `check.sh`, which they don't use.

I didn't repeat old measurements, nor CAF1's scripts, which build several compilers from source. `caf1/exposure.sh` names `CA9C.Observers` as a root, which still exists, but its output would differ from the recording.

## 8. Trust and limits

The modules in the two classes of [the audit policy](../ARCHITECTURE.md#agda-audit-classes-and-strictness):

| Class | Modules | `agda/caf2/run.sh roots`, live and on the patched copy |
| --- | --- | --- |
| Verified core | `Consumer`, `Empty`, `Controls` | Accepted. None of the support modules is among the 38 project modules that they reach |
| Executable support | `Report`, `Requests`, `Bare`, `Source`, `Left`, `Both`, `Stored` | Accepted too, under the core's own list. They import `Agda.Builtin.String` for text. **None uses `Agda.Builtin.Strict`** |

On the copy the core roots also included every module of CA9C and CA10A, `Kics.Outcome` and `Kics.Runtime`. The drivers that `split.py` writes do input and output, and belong to neither class.

- **Checked by Agda:** the client, its verdicts and scores, the providers' certificates, the controls. All use `--safe --cubical-compatible` with warnings as errors.
- **Compiled and tested, not proved:** the printed answers, and that GHC's program does what the Agda text says. The driver that `split.py` writes postulates input and output.
- **Trusted:** Agda 2.8.0.2 with its dependency graph and its GHC backend, GHC, and the Python script. The script reads generated imports by their form in the text.
- **The client is written for the interface's present language**: `Meaning.Demand` stays, since the source expression is part of every statement.
- **`Query` still sits beside the generated programs** in `Search.Programs`. A client that names a query reaches them. This one doesn't, and only the drivers' `Requests` does.
- The timing is of one request on one shared machine.

## 9. Recommendation

1. **Apply `proposed.patch` as one PR of its own** when no other work is editing `Kics.Runtime` or `CA9C`. It is a move with re-exports and changes no meaning.
2. **Then keep the source half of `split.py check` as a check of the study.** Without one, a later import could undo the separation and nothing would notice.
3. Give clients the three verdicts. A provider that was cut then can't be mistaken for one that found nothing.

## 10. To repeat it

```
nix-shell agda/toolchain.nix --run 'python3 agda/ca11a/split.py check'                 # sections 1 and 6; half a minute
nix-shell agda/toolchain.nix --run 'python3 agda/ca11a/split.py link samples.csv'      # sections 3 and 5; 5 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca11a/split.py copy /tmp/patched'     # then the scripts of section 7, there
agda/caf2/run.sh roots clients/CA11A/{Consumer,Empty,Controls}.agda                      # the core; then the others in the same way
agda/scripts/check.sh                                                                   # everything, with the new modules and refusals
```

CI runs the last of these on the live tree, and not `split.py`.
