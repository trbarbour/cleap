# Report: step CA38N (decoding measured, and its largest cost replaced)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38N in `doc/TASK-AGDA-CA38.md` (PR 1701) · Builds on [CA37N](REPORT-CA37N.md), [CA34T](REPORT-CA34T.md) and [CA32I](REPORT-CA32I.md) · Trace [`doc/trace/CA38N.md`](../trace/CA38N.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38N/`](../../agda/clients/CA38N), [`agda/test/refused/CA38N/`](../../agda/test/refused/CA38N), [`agda/ca38n/`](../../agda/ca38n)

## 1. Answer

**The largest cost of the decoder is its last step: it makes all numbers of the value again, writes them as a text, and compares that with the text it was given.** For 1,024 places it allocates about 420 MB, and the whole decoder 1,047.

**It isn't needed.** The new decoder looks over the text once to see that it is spelled as the writer spells, and makes only the header's numbers again. It is proved that this gives the same result and the same refusals for every text.

| Strict reader, 1,024 places | As it was, ms | New decoder, ms | Faster in | MB allocated |
| --- | --- | --- | --- | --- |
| **Each once, taken** | 945 | **852** | 18 of 21 pairs | 1,482 and 1,122 |
| At last a reference to no place, refused | 489 | 404 | 14 of 21 | 1,094 and 700 |
| Another version, refused | 490 | 385 | 18 of 21 | 1,039 and 643 |

**So a whole reader gains about a tenth for a large text that is taken, and about a fifth for one that is refused after decoding.** Most of its time isn't in this step. About a third goes into making symbols of the input, and nearly half comes after the decoder, when the places are followed and the reply is made and printed.

Version 3 stays private, and nothing shared is changed.

## 2. What was tried first

The first version made all numbers of the value again too, and left out only the writing of their digits. It was proved, compared with 57,438 texts and timed in seven rounds.

| 1,024 places, each once | As it was, ms | First version, ms | Allocated, MB |
| --- | --- | --- | --- |
| Lenient reader | 901 (896–951) | 914 (873–1,132) | 1,480 and 1,403 |
| Strict reader | 910 (894–1,332) | 907 (888–997) | 1,482 and 1,406 |

**It was no faster.** The digits aren't what costs. Making the numbers is. The samples are in [`raw-first.csv`](../../agda/ca38n/raw-first.csv), and the sources aren't kept.

## 3. Profile by stage

CA34T's reader, stopped after each stage. Each stage forces all it made with one pass, and so do the stages before. Two passes instead of one tell what the pass itself costs. Medians of seven rounds.

| Stopped after, for 1,024 places | ms | MB allocated | MB more than the stage before |
| --- | --- | --- | --- |
| The text, as symbols | 313 (294–349) | 412 |  |
| Read as numbers | 356 (344–413) | 462 | 49 |
| The value made | 453 (434–605) | 706 | 244 |
| **Its numbers made again** | 565 (531–704) | 1,039 | 334 |
| These written as a text | 616 (595–883) | 1,142 | 103 |
| Compared | 629 (604–829) | 1,128 | −14 |
| CA34T's decoder alone, no other passes | 646 (479–676) | 1,047 | |
| **The new decoder alone** | 428 (397–568) | 687 | |

- A stage that forces everything in between costs more than the decoder does, since the decoder compares the new text while it is made. So these rows show where the allocation comes from, and not what can be saved.
- **Allocation is the steadier figure.** Times scatter by a third from round to round.

## 4. Why the header is enough

A text is right if it is the one that the writer gives for the value. CA33I's decoder checks this by writing the value again. There are two ways for a text to be wrong.

| Wrong | Seen by |
| --- | --- |
| **The spelling:** a needless 0 in front, a number without digits, or an end that is missing | `well-spelled`, one pass over the symbols |
| **The numbers:** the codec reads the value from other numbers than it writes for it | `header-front` |

The second happens in one place only. CA32I writes the size of a plan in front of it, and its reader takes any size that isn't too small. All other codecs here read a value only from the numbers that are written for it: numbers, bits, lists, pairs, decisions, places and references (`Exact`). The plan is in the header. So the header's numbers are made again and compared, and the places and references behind it aren't.

## 5. What is proved

| Statement | Name |
| --- | --- |
| A text is well spelled exactly if the writer gives it for its numbers | `Spelled.only-spelling`, `spelled-right` |
| Lists, pairs, decisions, places and references are read only from their own numbers | `Exact.listed-exact`, `both-exact`, `decisions-exact`, `spot-exact`, `reference-exact` |
| **For a shared text the header tells if all numbers are right** | `Exact.header-tells` |
| For any codec with a test that tells, the faster decoder's result is CA33I's, for every text | `Right.Any.same-decoder` |
| **For CA34T's shared texts it is CA34T's** | `Right.same-shared` |
| **The strict reader replies as CA37N's and CA36N's, for every text and request** | `Right.same-strictly`, `as-strict` |
| The lenient reader replies as CA37N's and CA34T's | `Right.same-seen`, `as-seen` |

**Refusals are part of the reply,** and what follows the decoder isn't touched. So which refusal is given, and its priority, are the same.

## 6. Controls

All hold by `refl`, in a module that no other one imports.

| Case | Name |
| --- | --- |
| Spelled right: nothing, 0, and 10, 0, 7. Misspelled: 00, 07, an end without a number, a number without an end | `spelled`, `misspelled` |
| A list with a number missing, one too many, or a needless 0 | `lists` |
| **A plan with too large a size: the codec reads it, the spelling is right, and it is still refused** | `too-large`, and in a shared text `larger-size` |
| Taken; another order | `taken`, `reversed` |
| A late reference to no place, and another behind it | `late` |
| Another run, and malformed before everything else | `first-of-all` |

**Refused,** each with a passing neighbour: a number with a needless 0 (`NeedlessZero`), a plan with too large a size (`SizeTooLarge`), and a misspelled text that is refused for its reference to no place (`NoPlaceFirst`). Seventeen planted faults were each refused by a proof, among them a decoder without the header's test.

## 7. Compared

[`run.py`](../../agda/ca38n/run.py) says from an account in Python what each reader must reply. All 32,653 texts agree, for both readers, with the decoder as it was and with the faster one.

| Texts | Number | What the lenient reader says |
| --- | --- | --- |
| As the writer gives them | 750 | Taken |
| The same in another order or with more places (noncanonical tables) | 2,484 | Taken, or no place |
| Cut off, changed, or another caller's | 11,784 | All kinds |
| Misspelled in five ways | 3,750 | Malformed |
| The end twice | 750 | Malformed |
| The plan's size too large, huge or too small | 2,250 | Malformed |
| A version, any number, or the last number with 31 digits | 2,250 | Other version, no place, malformed, other run |
| … and misspelled besides | 750 | Malformed |
| All small texts | 7,885 | Taken, or no place |

Of all texts 1,998 are taken by both readers, 6,029 by the lenient one alone, and 7,579 have a reference to no place.

## 8. Whole readers

**Strict reader, side by side.** Both decoders read a text one right after the other, 21 times after a warm-up. This run was added because the seven rounds below scatter.

| Text | As it was, ms | Faster, ms | Quotient of each pair: median (middle half) | Faster in |
| --- | --- | --- | --- | --- |
| 16 places, each once | 90 (84–121) | 86 (82–121) | 0.987 (0.934–1.166) | 13 of 21 |
| 256 places, each once | 289 (273–397) | 263 (252–373) | 0.929 (0.862–1.069) | 16 of 21 |
| 1024 places, each once | 945 (910–1,225) | 852 (822–1,146) | 0.903 (0.861–0.938) | 18 of 21 |
| 1024 places, each 8 times | 1,032 (927–1,364) | 964 (846–1,350) | 0.935 (0.809–1.038) | 16 of 21 |
| 1024 places, and at last a reference to no place | 489 (467–658) | 404 (372–550) | 0.820 (0.693–1.077) | 14 of 21 |
| The same 1024, another version | 490 (450–692) | 385 (364–499) | 0.771 (0.653–0.827) | 18 of 21 |

**All texts.** Medians of seven rounds in mixed order, ranges in brackets, and allocation.

| Text | Reader | As it was: ms | Faster: ms | As it was: MB | Faster: MB |
| --- | --- | --- | --- | --- | --- |
| 0 places, each once | Lenient | 78 (74–109) | 80 (77–108) | 217 | 211 |
|  | Strict | 93 (73–116) | 79 (73–95) | 217 | 211 |
| 1 places, each once | Lenient | 83 (78–108) | 100 (74–114) | 219 | 212 |
|  | Strict | 105 (80–110) | 78 (76–100) | 219 | 212 |
| 16 places, each once | Lenient | 124 (91–136) | 92 (85–125) | 238 | 226 |
|  | Strict | 90 (85–101) | 87 (83–127) | 238 | 226 |
| 256 places, each once | Lenient | 295 (285–412) | 282 (265–371) | 532 | 437 |
|  | Strict | 290 (279–408) | 276 (262–343) | 533 | 438 |
| 1024 places, each once | Lenient | 934 (909–1,048) | 869 (847–1,176) | 1,480 | 1,119 |
|  | Strict | 959 (934–1,084) | 1,150 (868–1,196) | 1,482 | 1,122 |
| 64 places, each 64 times | Lenient | 156 (137–199) | 133 (126–181) | 378 | 345 |
|  | Strict | 142 (138–144) | 140 (127–186) | 378 | 345 |
| 1024 places, each 8 times | Lenient | 974 (943–990) | 898 (874–980) | 1,771 | 1,402 |
|  | Strict | 1,199 (954–1,341) | 919 (873–1,139) | 1,773 | 1,405 |
| 1024 places, and at last a reference to no place | Lenient | 567 (478–684) | 402 (388–534) | 1,092 | 697 |
|  | Strict | 482 (473–647) | 405 (384–510) | 1,094 | 700 |
| The same 1024, a needless 0 in the first number | Lenient | 369 (350–466) | 379 (364–518) | 613 | 613 |
|  | Strict | 382 (351–477) | 363 (360–501) | 613 | 613 |
| The same 1024, a needless 0 in the last number | Lenient | 587 (470–624) | 381 (369–507) | 1,039 | 613 |
|  | Strict | 500 (486–635) | 453 (370–524) | 1,039 | 613 |
| The same 1024, the last end left out | Lenient | 375 (347–505) | 375 (362–392) | 613 | 613 |
|  | Strict | 364 (348–489) | 370 (351–504) | 613 | 613 |
| The same 1024, the size of the plan too large | Lenient | 364 (349–438) | 392 (364–524) | 613 | 613 |
|  | Strict | 364 (356–449) | 418 (376–533) | 613 | 613 |
| The same 1024, the size of the plan too small | Lenient | 281 (268–366) | 342 (270–381) | 376 | 376 |
|  | Strict | 280 (269–371) | 273 (269–337) | 376 | 376 |
| The same 1024, another version | Lenient | 491 (464–605) | 395 (376–525) | 1,039 | 643 |
|  | Strict | 496 (460–666) | 380 (377–410) | 1,039 | 643 |
| The same 1024, a version of 2,000 digits | Lenient | 516 (468–673) | 392 (376–488) | 1,046 | 645 |
|  | Strict | 474 (462–514) | 502 (381–531) | 1,046 | 645 |

- **In these seven rounds some medians are off.** For 1,024 places each once the strict reader looks slower with the new decoder, since more than half of its samples met a slow moment. The pairs above settle it, and the allocation doesn't depend on such moments.
- **Few places:** nothing is gained, since the header is nearly all of the text.
- **A text that is wrong early** was already refused early, and the new decoder does the same. Only a size that is too large is found later than before: the spelling is looked at first, over the whole text.
- **Live data** are the same to the last digit shown, 57 MB for 1,024 places. The peak is in reading the text.

**Counted by GHC** for 1,024 places: the old decoder and the comparison with the request's plan write 601,389 digits together, and now it is 47,293. The new one looks at 1,098,410 symbols and compares 46,648 numbers.

**Method.** The pinned Agda with its own GHC flags, a new process each time, on a machine where nothing else ran. Starting and stopping take 5 ms. Live data were measured in one more run each, with GHC's option `-G1` and frequent collections to the end. The limits of 120 s and 3 GB weren't reached. Each reply was checked. Counts are in [`recorded.txt`](../../agda/ca38n/recorded.txt), all requests and ranges in [`times.txt`](../../agda/ca38n/times.txt) and [`pairs.txt`](../../agda/ca38n/pairs.txt), samples in [`raw.csv`](../../agda/ca38n/raw.csv) and [`pairs.csv`](../../agda/ca38n/pairs.csv).

## 9. Limits

- **The result is proved, and time and allocation are only measured,** for one plan with 128 blocks and up to 1,024 places.
- The proof covers formats whose inexact part is in front. A format with plans behind the header would need its test there too.

## 10. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six core modules and the three refused files | Accepted, and refused with the messages they state |
| A copy of `Controls` with one wrong number, by the audit's list of roots | Refused, so the closed proofs are still checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca38n/run.py check'`, `measure 7 agda/ca38n/raw.csv` and `pairs 21 agda/ca38n/pairs.csv` | As in sections 3, 7 and 8. By hand, not in CI. The parts were run one after the other with the same functions |
| `mypy --strict agda/ca38n/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca38n/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base ee6f58ca…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 3, 7 and 8 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 11. Recommendation

1. **Use `strictly-faster` where this format is read next.** The reply is the same, and it allocates a quarter less for large texts.
2. **If reading must become much faster, look at how the reply is made, and at how the input becomes symbols.** These are the two largest parts that are left.
3. **Keep version 3 private and change nothing shared.**

No decision of Tim's is needed for this step to land.
