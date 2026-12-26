# Report: step CA22B (what a stored place says besides its number)

26 December 2026 · Claude for Timothy Barbour · Brief [CA22B](../TASK-AGDA-CA22.md#ca22b) · Trace [`doc/trace/CA22B.md`](../trace/CA22B.md) · Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8` · Sources [`agda/clients/CA22B/`](../../agda/clients/CA22B), [`agda/test/refused/CA22B/`](../../agda/test/refused/CA22B), [`agda/ca22b/`](../../agda/ca22b)

## 1. Answer

**CA20J's number can be stored with everything it depends on, in a text of about 20 characters, and a wrong text is refused before any search.** The text names the order of the search, the version of the rule that counts transitions, the query with its inputs, the first limit and the number. The caller says which query it wants to go on with. Only a text for that query is admitted, and only in the one spelling that the writer uses.

**Three questions have to be kept apart, and the header answers only the first.**

| Question | Who decides | Cost |
| --- | --- | --- |
| Identity: is this text for my query, order and version? | `admit`, from the text alone | No transition |
| Range: does the search have so many transitions? | CA20J's `resume`, by the search | At most the whole search |
| Provenance: is it the place that my reader reached? | Nobody who sees only the query and the text | |

The format here is an experiment. Adopting a stored format is Tim's decision, and nothing outside this step uses it.

## 2. The format

`payment 4 2 1` (pay 4 with at most two ones and one two), first limit 9, number 16:

```
1.1.2.4.2.1.9.16.
```

These are the order, the version, the tag of the query, its inputs, the first limit and the number. Each number is in decimal and has a point after it. The queries are a closed family: `up-to n` from CA10F, and `payment t b c` and `redrawn t b c` from CA11H. All three are generated programs. The number of inputs follows from the tag.

## 3. What is proved

For every mark, every text and every query of the family. The size of a number has no limit. The statements about the search hold for every first limit and list of requests. Those that say what happens to a mark's own text assume that it is within the caller's limit on its length.

| About the text | Name in `CA22B.Right` |
| --- | --- |
| What is written for a mark is read as that mark | `decoded` |
| A text that is read as a mark is the one written for it | `only-its-text` |
| No mark's text begins with another mark's text | `no-longer` |
| A text that was cut off, or goes on after its end, is refused | `cut-off`, `continued` |
| A query's own text is admitted, with its first limit and number | `own` |
| Whatever is admitted is exactly that text | `only-own` |
| A text for another query is refused as such | `foreign` |

| About going on | Name in `CA22B.Reopen` |
| --- | --- |
| After any history, the stored text gives the same answers and the same session | `stored` |
| Each number up to the whole search is accepted, and gives its replay | `in-range` |
| Each larger one is out of range | `beyond` |
| Whatever is accepted is the text of some history of the caller's query | `accepted-is` |
| A refused text is refused whatever trees the queries mean, so no search takes part | `before-search` |
| **A judge that accepts the text of every history accepts every number in range** | `no-judge` |

**How it is proved.** Reading alone is lenient. The result is written again and compared with the text. So nothing has to be proved about leading zeros or remains, and the only real proof is that written decimal numbers are read back. It uses CA13D's law for the machine's division.

## 4. Smallest separating examples

**The query has to be in the text.** `payment 4 2 1` and `payment 4 1 2` have swapped bounds and one answer each: (2,1) and (0,2). A reader of the second stores its place after its answer, 16. A faulty header without the query lets the first go on from there. Its caller then never gets (2,1), and sees nothing unusual (`swap-is-missed`). With the query in the text it is refused (`swap-is-seen`).

**Comparing outputs doesn't replace the name.** `payment 6 1 1`, `payment 5 1 1` and `redrawn 6 1 1` have no answer and 11 transitions each. The text still tells them apart (`still-refused`).

**In range isn't the same as right.** The first answer of `payment 4 2 1` comes with transition 6. Whoever stored 6 and gets 5 back is accepted, and receives (2,1) again (`changed-to-5`). A changed first limit is accepted as well (`other-first`).

## 5. Controls

| Case asked for | Name in `CA22B.Controls` | Result |
| --- | --- | --- |
| Swapped bounds with the same answer count | `one-each`, `swap-is-seen` | Refused, other query |
| Coincident empty outputs | `all-empty`, `still-refused` | Refused, other query |
| Wrong version, wrong order | `other-marks` | Refused, each with its reason |
| 0, the last number, one past it | `at-zero`, `at-the-last`, `one-past` | Accepted, accepted, out of range |
| Another number in range | `changed-to-5` | Accepted, and wrong for this reader |
| Malformed and trailing data | `malformed-texts` | Seven kinds refused, and the neighbour admitted |
| A decoder that ignores what follows (faulty) | `lenient-takes-more` | Takes two texts for one |
| A header without the query (faulty) | `swap-is-missed` | Loses an answer |

**Three refused files, each with an accepted twin:** `Swapped`, `Trailing`, and `OtherAnswers`. The last shows what types detect: the result has the type of the caller's query, so numbers can't be taken for pairs. Swapped bounds have the same type, and there only the text helps.

## 6. The compiled program

`run.py` compiles a client that runs `reopen` itself, and compares it with a second implementation of the format, written in Python from the description above.

- **Texts:** 36 written and 25,480 judged alike. They include every text that one missing, added or changed character makes of 21 marks, and every place where it can be cut off.
- **Range:** for seven queries exactly the numbers up to the whole search are accepted. The answers before and after are together the answers found by trying all pairs.
- **Histories:** 216 go back to their own text and see what they saw before.
- **Inner work, as GHC counts transitions:**

| Text | Verdict | Transitions |
| --- | --- | ---: |
| Cut off, for `up-to` 10^24 + 7 | Malformed | 0 |
| Of a small query for that large one, or the reverse | Other query | 0 |
| Another version | Other version | 0 |
| A million characters | Too long | 0 |
| 5 of 7 | Accepted | 5 |
| 7 of 7 | Accepted | 7 |
| 8 of 7, or 10^24 + 7 of 7 | Out of range | 7 |

These are tests and compiler observations, no proofs. Nothing was timed.

## 7. Limits

- **The text names the query, not its program.** If the generated program for the same name changes, its tree and its transitions can change, and old texts are still admitted. So the version has to change with the programs too, and not only with the counting rule of CA20K. No proof here covers two versions.
- One small closed family, with a tag for each query. How an open set of user queries gets its names is another question.
- CA20J's checks hold for the runtime's list as store. CA20K covers the others.
- To refuse a number out of range takes the whole search. A caller who doesn't trust its source needs a limit on that work.
- `no-judge` is about judges who see the query and the text that `save` writes. A text with a secret signature is outside it. That would show who wrote the text, but not that it is this reader's latest place.

## 8. Recommendation

1. Store the query with its inputs, the order, the version and the first limit beside the number. Leave none of them out.
2. Let the caller name the query, and compare. Don't let the text choose what is run.
3. Accept only the spelling that the writer uses.
4. Raise the version when the counting rule, the order or a generated program changes.
5. Tell users that an accepted place is a valid one, and not that it is theirs.

Decision left to Tim: whether a stored format is adopted at all, and which.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca22b/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base cf83846ae29528ce7e2e739ab03a8aba67974fe8`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22b/run.py'`, about three minutes
- `CLEAP_AGDA_BASE=cf83846ae29528ce7e2e739ab03a8aba67974fe8 agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request. Trusted are Agda with its machine arithmetic for the proofs, and GHC and Python for section 6.
