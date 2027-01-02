# Report: step CA38T (going on from the transcript)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38T in `doc/TASK-AGDA-CA38.md` (PR 1701) · Builds on [CA38I](REPORT-CA38I.md) and [CA38J](REPORT-CA38J.md), both unchanged · Trace [`doc/trace/CA38T.md`](../trace/CA38T.md) · Base `689920221274b8282102c3add399abfbc0aca290` · Sources [`agda/clients/CA38T/`](../../agda/clients/CA38T), [`agda/test/refused/CA38T/`](../../agda/test/refused/CA38T), [`agda/ca38t/`](../../agda/ca38t)

A study with one owner. No stored format, shared interface or displayed row changes, and nothing is offered for adoption.

## 1. Answer

**A search that was stopped at any character can go on from its transcript alone,** the characters that its processes displayed. Nobody has to type a number or a text.

- **No true transcript is refused,** wherever it ends. All complete lines are kept, and the number of the last complete page is found.
- **The rows stay right.** After any commands and any number of such stops, the transcript has the rows of one search that never stopped, in order.
- **A text in the transcript confirms the query, the first limit, the layout and the number before it.** With any of these wrong, it is refused.
- **Without a text, the query, the first limit and the layout have to be supplied, and nothing checks them.** Two different searches can show the same first page (section 4).

## 2. What the user does

1. Keep everything that is displayed in one file.
2. After a stop, take off what follows the last end of a line. The program says how many characters that is.
3. Name the query, the first limit and the layout, and give the next command with the transcript. If the transcript has a text, the program can find the layout itself.

Step 2 isn't optional. If `0,1 ` stays in the file and the next process writes `0,1 | 20 cut`, the two make the well-formed line `0,1 0,1 | 20 cut`, with a row too many (`Controls.glued`).

`recover` reads the lines with CA38J, and checks two things on the way:

- **Each page has at most as many rows as transitions since the last number.** So a page with rows that comes twice is refused.
- **Each text is the one that this search has at the last number,** in this layout.

The number then goes to CA38I's `resume`.

## 3. What is proved

For every `Row-queries`, query, first limit, old layout and layout of the transcript:

| Proved | Name |
| --- | --- |
| **After a cut at any character of a command's output, the transcript is accepted,** with its complete lines and no more | `Recorded.recovers` |
| **The rows in the transcript are those of one search that never stopped,** after any commands and such stops | `Recorded.its-rows` |
| So are the last status and the last number, and the owner's text has that number | `Recorded.its-end` |
| The premise about layouts is needed only until the first text | `Recorded.Begins` |
| A page has at most as many rows as its transitions, with either store | `Growing.no-more-rows` |
| What was kept, printed again, and the rest are the input | `Checked.all-kept` |
| **An accepted text belongs to this search, at the last number before it** | `Checked.text-tells` |
| A text with an envelope, of another search, first limit, layout or number isn't accepted | `Checked.another-search` |
| The layout that the program finds in a text is the one in which the transcript is accepted | `Checked.named-right` |
| The characters are those of CA37T's program, **if** CA38J's three facts about strings hold | `Displayed.as-displayed` |

The premises of `History`, the type of all such transcripts, are those of CA37T and CA38I: each later release is honest about texts without an envelope, and the search began in the layout that is named.

## 4. What still has to be supplied

| Needed | If a text is in the transcript | If there is none |
| --- | --- | --- |
| Query | Supplied, and a wrong one is refused | **Supplied, and a wrong one is accepted** |
| First limit | The same | The same |
| Layout of the transcript | **Found in the text** | **Supplied, and a wrong one is accepted** if the rows are bare |
| Old layout | Supplied. A text without an envelope doesn't name it | Supplied, for the releases that need it |
| Last number | Found, and confirmed if the text comes after it | Found, and only compared with the rows |
| Transcript of one owner, complete and unchanged | Only partly checked | Only partly checked |

**The query can't be found from the pages.** With b = 2, t = 7, c = 1 and with b = 3, t = 7, c = 0, the first page is `4,0 | 29 cut` for both. Then the first search shows `2,1`, and the second has no more rows. So whatever finds the query from the pages is wrong for one of them (`Controls.no-such-finder`).

**The open end is what comes after the last text.** There a changed digit can repeat rows or lose them, as in CA38I. A page lost in the middle isn't noticed either, even if a text follows later. A user who asks for one page a command gets a text after each page, so at most one page is without a text. That needs no change to any program.

## 5. Compiled

Each command ran in a process of its own, and its output was added to a transcript.

- **23,904 cuts, one after every character:** 252 commands with several pages, half of them after an earlier command, for seven queries, two first limits and three releases. 22,266 of them are inside a line. From the 1,638 different transcripts that were kept, **every search ended with its rows, in order**. In 286 of them the layout came from a text.
- **400 searches with stops at random:** 1,985 processes, of which 1,368 had their output cut, with refused commands and too few transitions among them. **Every transcript had the right rows.**

Wrong transcripts, with the verdict of the program and where the rows end up if the search goes on:

| Mistake | Followed by | Refused | Accepted, rows right | **Accepted, rows wrong** |
| --- | --- | ---: | ---: | ---: |
| A digit of a number changed | a text | 378 | 0 | 0 |
| | another page | 50 | 94 | 0 |
| | nothing | 26 | 64 | **144** |
| A page left out | a text | 16 | 0 | 0 |
| | another page | 0 | 0 | **6** |
| | nothing | 0 | 10 | 0 |
| A page two times | anything | 32 | 0 | 0 |

**No mistake right before a text was accepted.** A page that is missing at the end does no harm, since it is shown again.

True transcripts of one page under a wrong name: with a text all 112 were refused, and without a text all 112 were accepted. Here the wrong names were another query, first limit or layout.

Each verdict was the same as that of an account written a second time with regular expressions, and the rows were compared with an account that knows only the bounds.

Times:

| Work | Characters | ms: median (range) | Allocated, MB | Largest live data, MB |
| --- | ---: | ---: | ---: | ---: |
| Check 2,000 pages without texts | 42,414 | 16 (13-19) | 29.0 | 1.10 |
| Check 4,000 | 85,373 | 23 (22-34) | 58.4 | 2.18 |
| Check 8,000 | 174,283 | 48 (44-65) | 119.4 | 4.34 |
| Check 8,000, with a text after each four | 276,833 | 94 (87-141) | 240.2 | 6.94 |
| Go on from half of a search, number given | 45 | 192 (189-225) | 403.4 | 0.61 |
| The same from the transcript | 488 | 194 (187-274) | 404.2 | 0.61 |

These include 3.6 ms of startup. CA38J's reader alone took 47 ms and 119.2 MB for 8,000 such pages, so **the check adds next to nothing to the reading**. Going on makes the earlier transitions again, as before. Raw samples in [`raw.csv`](../../agda/ca38t/raw.csv). No bound on time or memory is proved.

## 6. Limits

- One owner writes the transcript, one command after the other. Two processes at the same time aren't covered.
- The step from characters to the bytes of a file, and a crash while the file is shortened, aren't covered.
- `as-displayed` is for the bundle queries, and depends on CA38J's three facts about strings. They are premises, and no module claims them.
- The checks are against mistakes and not against forgery. A text has one check number modulo 97, and pages have none.
- Agda's compiler, GHC and the Python account are trusted for section 5 only.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the three refused files | Accepted, and refused with the messages they state |
| `Controls` with one number changed, on a copy | Refused, so its computations are really checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca38t/run.py check'`, then `measure agda/ca38t` | As in section 5, output in [`recorded.txt`](../../agda/ca38t/recorded.txt) and [`times.txt`](../../agda/ca38t/times.txt). By hand, not in CI |
| `mypy --strict agda/ca38t/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca38t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 689920221274b8282102c3add399abfbc0aca290` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin.
