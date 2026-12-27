# Design: a stored format for saved searches (Agda)

26 December 2026 · Claude for Timothy Barbour · Status: built, see [the report](reports/REPORT-SAVED.md). Section 9 says where the build differs from this design · Follows [CA22B](TASK-AGDA-CA22.md#ca22b) and [CA22M](TASK-AGDA-CA22.md#ca22m)

## 1. In short

A client that has read some answers can store one short text and go on later, also in another process and with the other store. The text says which program, which inputs and which first limit it belongs to, and how many transitions were made. A text that belongs to something else, or was damaged, is refused before any search.

```
1.1.960435585624970057.4.2.1.9.16.45.
│ │ │                  │     │ │  └ check number
│ │ │                  │     │ └ transitions made
│ │ │                  │     └ first limit
│ │ │                  └ inputs of the query (as many as the program takes)
│ │ └ print of the generated program
│ └ version of the counting rule and the order
└ version of this format
```

The new parts beside CA22B are the program's **print**, the **check number** and queries that each client defines for itself.

## 2. Requirements

| | Requirement | Why |
| --- | --- | --- |
| R1 | Going on from a stored text gives the answers, statuses and certified origins of a search that never stopped | The purpose (CA20J, CA22M) |
| R2 | A text for another query, inputs, program, counting rule or order is refused | Otherwise answers are lost or repeated, and nobody notices (CA20K, CA22B) |
| R3 | A changed program is noticed without anyone remembering to say so | CA22B's open point: the text names a query, and its program can change |
| R4 | Accidental damage is refused: a missing, added, changed or exchanged character (met in part, section 9) | Two thirds of such texts still pass as a valid place in CA22B's format (section 4, D4) |
| R5 | Refusal under R2 to R4 takes no transition and builds no tree | CA22B, `before-search` |
| R6 | A text from outside can't cause unlimited work: its length and each call are limited | CA21D |
| R7 | Any client can store its queries. No central list, and no change to shared modules | CA22B had a closed family of three |
| R8 | The format can change later | The version comes first and is read first |
| R9 | One spelling for each place | So texts can be compared as they are |
| R10 | What is wrong is found when compiling, where that is possible | Project preference |

**Not required:** that the text is this reader's own place, or that nobody made it on purpose. CA22B proves that the query and the text can't show the first. The second would need a secret key.

## 3. Structure, from the top

| Part | What it does | Where | Needs |
| --- | --- | --- | --- |
| `Saved.Opening` | `save` and `open`: a client's query and a text give a refusal or a client that is checking | `agda/clients/Saved/` | `CA22M.Client`, the two below |
| `Saved.Queries` | What a client provides: a type of queries, their numbers, their tree, their print | the same | |
| `Saved.Header` | The numbers of a place, their text, and the refusals. Knows no tree | the same | `CA22B.Text` |
| `Saved.Print` | A macro: one number for a generated program | the same | `Link.Certify`'s registry |
| `CA11J.RoundsCounted` | A counted request on either store, and `counting-version` | [the other thread's change](#7-boundary-with-the-counted-session) | |

What a client provides:

```agda
record Queries : Set₁ where
  field
    Query   : Set
    Answer  : Query → Set
    numbers : Query → List Nat
    query   : List Nat → Maybe Query
    back    : (q : Query) → query (numbers q) ≡ just q
    print   : Nat
    tree    : (q : Query) → Tree (Answer q)
```

`back` is a proof, so two queries can't share their numbers (R2, R10). For a query with a fixed number of inputs it is `refl` in each case.

`open` takes the caller's query and compares. **The text never chooses what is run.** The result has the type of the caller's answers.

## 4. Choices

### D1. How does the text say which program it belongs to?

| Option | For | Against |
| --- | --- | --- |
| A tag from a central list | Short | Every client changes one shared file (against R7), and a changed program keeps its tag (against R3) |
| A name and version, raised by hand | The author can declare a change harmless | Rests on memory. If it is forgotten, answers are lost silently |
| **A print of the generated program** | No list, nothing to remember | A harmless change also refuses old texts. Up to 19 digits more |

**Choice: the print.** The two mistakes don't cost the same. A wrong refusal costs the time to search again from the start. A wrong acceptance loses or repeats answers without a sign.

The print is taken of the *generated* programs that a query reaches, not of their sources. So a change of the generator shows as well. The runtime that both stores share is covered by `counting-version`.

**Tried** on the coin queries of CA11H, with a macro of about 100 lines that follows the generated programs from the one that is run:

| Change | Print of `change` |
| --- | --- |
| A comment, another name for a bound variable | The same |
| The body of `redrawn`, which `change` doesn't call | The same |
| The body of `less`, which it reaches through two others | Another one |

It is made when compiling, in seconds, and the program contains only the number.

**Still to do:** a client also has a few lines written by hand around its generated program, such as the order of the inputs. The trial doesn't see those. The print has to begin at the client's `tree` and follow them too, down to the runtime.

**Limits.** The print is not proved to be right, since Agda has no theorem about its own reflection. Two programs with one print are possible, by accident about once in 10^18. Renaming a function or moving its module changes the print.

### D2. What happens to texts of an older version?

**Choice: they are refused, with the reason.** No conversion. The number means nothing under another counting rule (CA20K), so there would be nothing to convert it with. The client can begin again from the start.

### D3. Decimal numbers with points, or something denser?

**Choice: CA22B's text,** decimal numbers with a point after each. It can be read by eye, it works in a web address and a file name, and its proofs exist. A denser code would save about a third of some 40 characters.

### D4. A check number at the end?

**Choice: yes,** the text so far as a number to the base 11, modulo 97.

Measured on about 600,000 damaged texts with and as many without it, each with one character missing, added or changed, or two neighbours exchanged:

| | Taken for another valid place |
| --- | ---: |
| Without the check number | 66% |
| With it | 0.5% |
| With it, one changed character or two exchanged neighbours | none |

It is no protection against intent, and the report must say so. The proof that a single change or exchange is always found is short: 97 is prime, and no difference that arises is a multiple of it.

### D5. Check the number at once, or in calls?

**Choice: in calls,** with `CA22M.Client`. A number that is too large needs the whole search to be refused (CA21D). So the caller gives each call an allowance, and decides when to give up. One call with a large allowance is the simple case.

### D6. Is the store part of the text?

**Choice: no.** Both stores count the same and give the same answers (CA20K, CA21C). The client chooses a store when it opens a place.

### D7. Does the type system keep the parts together?

A saved place is only made by `save`, from the client's own query, print and number. There is no function that takes a bare number for a place. So leaving out the first limit or the query is a type error.

## 5. What will be proved

| Statement | For | From |
| --- | --- | --- |
| Whatever was read before, `open` on the saved text goes on as if nothing had stopped, on either store and for every division into calls | R1 | `CA22M.Exact.as-read`, `holds` |
| Only the caller's own query, print, versions and one spelling are admitted | R2, R9 | CA22B's `only-own`, for any `Queries` |
| A refusal is the same for every tree | R5 | CA22B's `before-search` |
| One changed character or two exchanged neighbours are refused | R4 | New |
| Text beyond the limit is not read. Each call makes at most its allowance | R6 | CA22B, CA21D |

**Tested, not proved:** the print (a change in each generated function, in one that is only reached, and in one that isn't), the 0.5% above, and a compiled client that saves in one process and goes on in another. A second implementation of the text in Python, as for CA22B.

**Refused files:** another client's text with the same answers, a query type without `back`, a bare number used as a place.

## 6. Order of work

1. `Saved.Print`, beginning at the client's `tree`. This is the only uncertain part, so it comes first. If the lines written by hand can't be followed, the client lists them for the macro.
2. `Saved.Header` with the check number, for any `Queries`.
3. `Saved.Opening` on `CA22M.Client`, with the theorems.
4. One real client: the coin queries, saved and reopened between processes.
5. Report, trace, and a section in `doc/ARCHITECTURE.md`.

One pull request. Steps 2 to 4 need PRs 772 (CA22B), 799 (CA22M) and the counted session in `main`.

## 7. Boundary with the counted session

Agreed on 26 December with the thread that adds the counted session:

- It provides `more-counted-in`, `serve-counted-in` and `counting-version`, which stands beside the counting rule and covers the order too. Its controls have known counts that break if the rule changes and the version doesn't.
- The session keeps no total. The client adds up the transitions, as `CA22M.Client` does.
- This format takes `counting-version` from there, and drops CA22B's own order and version numbers.

## 8. Left out

Lean's side: its command has no saved searches yet, and this text would suit it, but the print would need its own macro. Signed texts. Finding out which of two programs a refused text belonged to.

## 9. What the build changed

| Here | Built | Why |
| --- | --- | --- |
| The print of the program (D1) | Of the program **and** of the function that turns a query into numbers | If two inputs change places there, an old text would open another query with the same numbers |
| `print : Nat` | A type `Print numbers tree`, made by a macro from its goal | A number taken from another program is then a type error (R10) |
| A function's name counts | It counts by its clauses and its place in the order of discovery. Names of constructors, types and primitives still count | So renaming a function no longer refuses old texts |
| The trial followed generated programs only | All functions, down to Agda's primitives. Where code is hidden, compiling stops with an error | The open point of D1: lines written by hand |
| The check number is the text so far, modulo 97 (D4) | It is chosen so that the **whole** text gives 1 | One rule covers the check number too, and the proof needs no cases for where the text ends |
| `Answer : Query → Set` | One type of answers for each family of queries | Simpler for clients. Another type of answers is another family |
| `Saved.Queries` | Part of `Saved.Opening` | `Saved.Header` now takes a print and a list of numbers, and has no tree. So R5 holds by its type |
| The first limit comes from the text | The caller says: from the text, or exactly this one | CA23O |
| R4 as a whole | **Met in part.** One changed character or two exchanged neighbours are always refused, by proof. One missing or added character isn't always: 3 of 2,657 deletions and 46 of 29,887 insertions were taken for another place ([report](reports/REPORT-SAVED.md), section 5) | A check number of two digits can't notice every change of the length. The format stays as it is |
| A section in `ARCHITECTURE.md` | None | That document holds principles, and this adds none |

## 10. Opening with a credit

Tim chose on 27 December to offer this beside `Saved.Opening`, for one search alone. It is `Saved.Funded`, with its theorems in `Saved.FundedRight`. `Saved.Opening` and the texts don't change.

**Why.** R6 limits each call. It doesn't limit their sum: a move to the other store makes all transitions again, also in the middle of a replay, and a client can move for ever. With a credit all replays of one opened text together have a limit ([CA23D](reports/REPORT-CA23D.md), [CA24O](reports/REPORT-CA24O.md)).

| Name | What it does |
| --- | --- |
| `open-funded C limit w q h text` | As `open-text`. All replays together make at most C transitions |
| `handle e r` | One event, with what is seen and what was charged |
| `text-of r` | The text to store, when the search is at its number |

**How to choose the credit.** The number in the text covers one replay and no move. Each move needs the number of its time once more. There is no default.

**What a client must tell apart.** `declined` is about a move that would cost more than is left, and the search goes on as it was. `out-of-credit` is about the credit alone. Only `no-such-number` says that the number is wrong.

**What is promised.** If the credit covers the number in the text, enough calls come to it, or refuse it, whatever was asked before (`decides`). What either way of opening stores is opened by the other (`opens-without`, `opens-with`).

**What isn't.** New transitions for pages aren't charged. One credit isn't shared by several searches: the desks of CA25I and CA26Q are studies, and not offered.

**Why it only re-exports.** The definitions stay in CA23D, CA24A, CA24O and CA25T, where their proofs and tests are. A copy would need both again. The compiled client is tested in `agda/ca25t/run.py`.
