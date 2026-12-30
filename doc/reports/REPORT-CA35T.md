# Report: step CA35T (one form for each shared text)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35T in `doc/TASK-AGDA-CA35.md` (PR 1507) · Builds on [CA34T](REPORT-CA34T.md) and [CA35N](REPORT-CA35N.md) · Trace [`doc/trace/CA35T.md`](../trace/CA35T.md) · Base `846e85ef02c25b8d459e6995ec02a05f7ff2c82a` · Sources [`agda/clients/CA35T/`](../../agda/clients/CA35T), [`agda/test/refused/CA35T/`](../../agda/test/refused/CA35T), [`agda/ca35t/`](../../agda/ca35t)

## 1. Answer

**CA34T's reader accepts many texts that say the same.** A place can stand twice, stand there without a reference, or stand in another order. The writer never makes such a text, but somebody else can.

**A private normaliser gives each of them one form, and no reply changes.** For every text and every request, CA34T's reader says to the new text exactly what it said to the old one: each result, each miss and each refusal. This is proved for all texts, also malformed ones.

**What goes through byte for byte:**

| Through | What comes back unchanged |
| --- | --- |
| Reading and writing again (`decode`, `encode`) | **Every text that can be decoded,** in the one form or not. Numbers are spelled in one way only |
| The normaliser | Of the texts whose references all lead to a place, **just those in the one form:** all places different, and in the order in which the references first need them, with none left over |
| The normaliser | Also texts that can't be decoded or refer to no place, so that their refusal stays |

**CA34T's and CA35N's writers make only texts in this form.** So nothing that they saved has to be converted.

**The current reader is unchanged.** A second, strict reader is there for a client that wants the one form alone.

## 2. How it works

| Module | Content |
| --- | --- |
| `Canonical` | `normalised`, and the strict reader `strictly` |
| `Right` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

- **The normaliser** follows each reference to its place and gives the list of places and misses to CA35N's pass. That writes each place once, in the order of first need, and new references. The header stays.
- **It needs no request.** Places are compared as they stand in the text, under CA35N's key.
- **The strict reader** compares a text with its form. If they differ and CA34T accepts the text, it says `other-form`. All other refusals are CA34T's.

## 3. What is proved

**Replies,** for every text, plan code, fuel, first decisions and function of the states:

| Statement | Name |
| --- | --- |
| **The reply to the normalised text is the reply to the text** | `same-reply` |
| The reply depends only on the header and on what the references lead to | `depends-only` |

**The form:**

| Statement | Name |
| --- | --- |
| **A text with references that all lead somewhere stays as it is just when it is `Canonical`** | `stays`, `stays-only` |
| What is written again is `Canonical` and leads to the same | `canonical-again`, `again-leads` |
| **There is only one such form** for a header and what the references lead to | `unique` |
| Two texts get one text just when their headers and what their references lead to are the same | `one-text`, `only-one-text` |
| Normalising twice is normalising once | `twice` |

**Texts:**

| Statement | Name |
| --- | --- |
| What decodes is written back as it was | `round-trip` |
| What can't be decoded, or refers to no place, stays | `untouched`, `nowhere-stays` |
| The writer's texts stay | `written-stays` |
| **The strict reader accepts just what CA34T's reader accepts and what is in the form,** with the same reply | `strictly-takes`, `strictly-only` |
| After the normaliser it accepts all that CA34T's reader accepts | `strictly-after` |

## 4. Controls

All are texts written by hand for a plan with a first and a last place. In the references 0 is a miss, and 1 + i is place i.

| Case | Places, references | One form | Name |
| --- | --- | --- | --- |
| Unused place | first, last; 1 0 | first; 1 0 | `unused` |
| A place twice | first, last, first; 3 2 1 | first, last; 1 2 1 | `double` |
| Another order | first, last; 0 2 1 | last, first; 0 1 2 | `other-order` |
| **The smallest one** | first; no reference | No place | `only-unused` |
| A place that the request doesn't have, twice | first, foreign, foreign; 3 1 2 | foreign, first; 1 2 1 | `kept-foreign` |
| In the form already | first, last; 1 0 2 1 | The same | `in-form` |
| A reference to no place, and a place twice | first, first; 2 3 | The same, refused as before | `nowhere` |
| Something behind the text | | The same, malformed as before | `malformed` |

CA34T's reader accepts the first three with the reply that stands in `Controls`, and the strict reader says `other-form`.

| Wrong account | Refused file |
| --- | --- |
| Places that are all different and needed are enough for the form | `AnyOrderIsNoForm` |
| A reference to no place becomes a miss | `NowhereIsNoMiss` |
| The strict reader takes a place that stands twice | `TwiceIsNotTaken` |

Each has a right neighbour next to it. 11 faults planted in `Canonical.agda` were each refused, such as a key without the names, new references with the old places, or a strict reader that accepts all.

## 5. Compared

[`agda/ca35t/run.py`](../../agda/ca35t/run.py) makes the form in Python, and tests for it separately by the places and references alone. **30,037 texts agree** in five ways: their form, the form of the form, three answers for each number by CA34T's reader from both, and what the strict reader says to both.

| Texts | Number | Accepted by CA34T | Of these in another form |
| --- | ---: | ---: | ---: |
| As CA34T writes them | 1,500 | 1,500 | 0 |
| The same said in another way: order, places twice, or both with unused ones | 2,416 | 2,416 | 2,162 |
| With a place that no request has, or one that lost its references | 1,818 | 1,818 | 1,818 |
| Changed as in CA34T's own comparison | 23,604 | 3,757 | 1,685 |
| A place twice, and a reference to no place | 699 | 0 | |

**The form isn't always shorter.** A place that is needed late but often can get a number with one digit more. With eleven places a text gets three symbols longer that way.

## 6. Counted and measured

Median of seven rounds in ms for the whole process, 128 blocks. Reading is CA34T's, the first row of each number.

| Text | Symbols, before | After | Normalise | Read | Read after | Strict reader |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 places, in the form | 109,615 | 109,615 | 67 | 103 | the same text | 158 |
| 256 places, in the form | 344,974 | 344,974 | 198 | 315 | the same text | 422 |
| 1,024 places, in the form | 1,098,409 | 1,098,409 | 622 | 1,035 | the same text | 1,341 |
| 1,024 places, needed from the last on | 1,098,409 | 1,098,409 | 642 | 997 | 992 | 818 |
| 1,024 places, 64 different ones | 1,098,409 | 159,402 | 541 | 1,013 | 156 | 821 |
| 1,024 places, 64 of them needed 16 times | 1,098,364 | 159,402 | 539 | 574 | 149 | 806 |
| 64 places, needed 16 times, in the form | 159,402 | 159,402 | 105 | 143 | the same text | 211 |

- **Reading gets much faster if places fall away.** With 64 different places among 1,024, normalising (541) and reading (156) together take less than reading the text as it was (1,013). If the others are only unused, CA34T's reader checks them but never makes their states, so it takes a second reading before normalising pays.
- **A text in the form gains nothing.** Its first normalising costs about 60 to 75% of a reading.
- **Steps to places** are quadratic as in CA34T's reader, for the normaliser too: 524,800 for 1,024 different places.
- **Making keys:** for 1,024 different places 11,609 steps, and 496,640 if each of 64 places is needed 16 times, as in CA35N.
- **The strict reader decodes the text twice,** once for the form and once for the reply. If it refuses the text for its form, it makes no state.
- **Live data** are at most 53 MB for the normaliser and 57 MB for the readers, both with 1,024 places. After normalising to 64 places reading holds 12 MB.

**How it was measured.** Seven rounds after a warm-up, the order mixed, a new process each time. Starting and stopping take 4.6 ms. Four processors, with nothing else running that I started. Every output was compared. The limits of 120 s and 3 GB weren't reached. Live data come from one more run with frequent full collections. Ranges are in [`times.txt`](../../agda/ca35t/times.txt), counts in [`recorded.txt`](../../agda/ca35t/recorded.txt), samples in [`raw.csv`](../../agda/ca35t/raw.csv).

## 7. Limits

- **The form is one for each list of places and misses, not for each reply.** Two texts can give a request the same reply and still differ, for example in places that the request doesn't have, or in their order of numbers.
- **It says nothing about where a text comes from.** A text in the form can be made by anybody.
- **A text that refers to no place isn't repaired,** also not where places stand twice.
- The timed plan has 128 blocks without guards.
- `encode` and `decode` stay opaque, as in CA34T.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35t/run.py record'`, and `measure 7 agda/ca35t/raw.csv` | As in sections 5 and 6. By hand, not in CI. The two programs were built once and used for both |
| `mypy --strict agda/ca35t/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca35t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 846e85ef…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Normalise a text that somebody else wrote before it is stored or compared.** Then equal texts mean equal places and references.
2. **Don't normalise what CA34T or CA35N wrote.** It has the form already.
3. **Use the strict reader** only where a second form is a fault, for example for a text that serves as a key.
4. **Change nothing shared.** Adopting a format stays Tim's decision.

No decision of Tim's is needed for this step to land.
