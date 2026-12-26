# Report: a stored format for saved searches (Agda)

26 December 2026 · Claude for Timothy Barbour · Design [`doc/DESIGN-SAVED-SEARCH.md`](../DESIGN-SAVED-SEARCH.md) · Trace [`doc/trace/SAVED.md`](../trace/SAVED.md) · With the controls of [CA23O](../TASK-AGDA-CA23.md#ca23o) · Sources [`agda/clients/Saved/`](../../agda/clients/Saved), [`agda/saved/`](../../agda/saved), [`agda/test/refused/Saved/`](../../agda/test/refused/Saved)

## 1. Answer

**A client can now store a search as a short text and go on later, in another process and with either store.** It is proved that what comes after opening is what would have come without the stop, for every query, first limit, number of pages and division of the check into calls.

```
1.1.1206283723484961203.1.5.5.3.0.33.128.
```

is the search for the payments of 5 with at most 5 ones and 3 twos, after its first answer: format, counting rule, print of the program, four numbers of the query, first limit, 33 transitions, check number.

**A text that isn't the caller's own is refused before any search:** another query, a changed program, another counting rule, another spelling, or damage. No tree is known where that is decided.

**A changed program is noticed by itself.** When the client is compiled, a macro makes one number of all the code that the query reaches. Nobody has to raise a version.

## 2. For a client

It describes its queries once: their type, their numbers and back, their tree, and `print = print-it`. [`Saved.Coins`](../../agda/clients/Saved/Coins.agda) does this for the coin queries in 40 lines. Then:

| Call | What it does |
| --- | --- |
| `from-the-start Q q first store` | Begins a search |
| `handle Q event running` | A page, a call of the check, or a move to the other store |
| `text-of Q running` | The text, once the number is reached |
| `open-text Q limit first q store text` | Refuses with a reason, or gives a running search to check |

**The caller always says what it does with the first limit** (CA23O): `as-stored` takes it from the text, `exactly n` refuses any other. A program that promises an order of answers should say `exactly`.

An opened text still has to make its transitions again. `allow w` makes at most w of them in one call, so the client sets the pace and decides when to give up.

## 3. What is proved

| Statement | Name |
| --- | --- |
| The text of a search opens, and then shows for all later events what the search itself would show | `OpeningRight.goes-on` |
| This holds again for the opened search, and so for any chain of stops | `real-start`, `real-after`, `is-real` |
| A number larger than the search never shows a page | `no-pages` |
| An owner's own text is admitted, and only that one | `HeaderRight.own`, `only-own` |
| One text belongs to one query, first limit and number | `one-text`, `other-query-refused` |
| One changed symbol, or two exchanged neighbours, are always refused | `one-changed`, `two-exchanged` |
| `exactly n` admits only n | `as-wanted` |

**By type:** a running search can't be stored for another query or without its first limit, and a print can't be used for another program.

**Not proved:** the print. Agda has no theorem about its own reflection. Two programs can have the same print by accident, about once in 10^18. And the reasons given for a refusal are for people. Nothing that is admitted depends on them.

## 4. Controls

By hand (`Controls`): each kind of refusal with a text that is right in all other parts, also with a right check number; malformed texts; a place in range that isn't the client's, which is opened; one past the end; moves between the stores, twice in a row and in the middle of a check.

**Six refused files:** the print of another tree, a running search stored for another query, a bare number, a program with hidden code, a program with a part that isn't solved yet, and two queries with the same numbers.

## 5. Compiled

- **Going on.** 1,776 processes went on from 148 places of 15 searches, with both stores, and showed what the search without a stop shows. The answers are those that arithmetic gives.
- **Overruns.** One past the end, and 10^30, are refused with the last transition of the search. No page is shown.
- **Judging.** 62,330 texts got the verdict and the reason of a second implementation in Python.

| Damage, tried in every way on 60 texts | Taken for another place |
| --- | --- |
| One symbol changed | 0 of 26,570 |
| Two neighbours exchanged | 0 of 2,556 |
| One symbol missing | 3 of 2,657 |
| One symbol more | 46 of 29,887 |

- **The print.** A comment, a renamed variable, a renamed function and a change to a function that isn't called leave it. A changed source function, a changed function of a shared module, and inputs exchanged by hand in the program or in the query's numbers change it.

**Reading costs little.** Medians of seven interleaved rounds after a warm-up, without the start of the process:

| One request | ms |
| --- | --- |
| Judge a text of 43 characters | 0.026 |
| Judge a text with a number of 1,000 digits | 0.535 |
| Refuse that one as too long | 0.046 |
| Judge the first, and make its 2,639 transitions again | 2.6 |

The times include reading the line. Raw times are in [`recorded/`](../../agda/saved/recorded).

## 6. Limits

- **It protects against accidents, not against intent.** Anyone can write a text for another place in range, and it is opened. The text can't say that a place is *this* client's (CA22B).
- **A harmless rewriting of the program also refuses old texts,** as does moving a module with constructors. The client then begins again from the start. The design prefers this to losing answers.
- Going on makes all earlier transitions again. A search that took an hour takes about an hour to come back.
- Rounds with steps of one, finite trees, and the two stores of CA11J.
- Lean isn't touched.

## 7. Using it

It is there by name, and no default changes. Raise `Saved.Header.format` with any change to the text, and `counting-version` (CA11J.RoundsCounted) with any change to the counting rule or the order. The check in bounded calls keeps the answers of one call. [CA23B](REPORT-CA23B.md) has one that keeps none, for the list store. It can replace the present one later without a change to the text.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/saved/run.py check'`, and `measure DIRECTORY`
- `agda/caf2/run.sh roots $(cat agda/saved/roots.txt)`
- `agda/scripts/check.sh`

Trusted are Agda with its machine arithmetic, and for the tests its compiler, GHC and one postulate for input and output.
