# Report: step CA34I (one driver for saved searches)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34I in `doc/TASK-AGDA-CA34.md` (PR 1439) · Follows [CAU1](REPORT-CAU1.md), section 8 · Trace [`doc/trace/CA34I.md`](../trace/CA34I.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34I/`](../../agda/clients/CA34I), [`agda/test/refused/CA34I/`](../../agda/test/refused/CA34I), [`agda/ca34i/`](../../agda/ca34i)

## 1. Answer

**One driver serves both landed searches and writes the same bytes as their own programs.** In the guide, part 3 of `StockSaved` shrinks from 24 lines to 4, and the reader's whole file from 54 to 28.

What a user writes, beside the `Queries` that the study already asks for:

```agda
fill-client : Client
fill-client = record { queries = fills ; width = 3 ; fits = λ { (fill _ _ _) → refl } ; parts = pair }

reply : String → String
reply = one-line (short-form 90) fill-client
```

| Proved | Name |
| --- | --- |
| For the coins, each request `n`, `o` or `a` is replied to as by `Saved.Program`, whatever words follow | `begins-same`, `goes-on-same`, `judges-same` |
| For the connector problem, each `n` or `o` as by the guide's part 3 | `guide-begins`, `guide-goes-on` |
| **For any queries, a stored text opened with enough calls gives exactly what the first process would have gone on to reply,** the next text to store included | `resumed` |
| A refused text gives its reason and nothing else. The text of another query is always refused | `not-opened`, `other-query` |

`resumed` is new. Until now it was proved that the same events are shown (`goes-on`), but not that the text stored at the end is the same.

Nothing landed was changed: `Saved`, the guide and the pins are as they were. [Section 6](#6-proposed-signature) proposes the shared interface. **Tim adopted it on 30 December,** and [section 9](#9-adopted-30-december) has the result. Sections 1 to 8 describe the step as it was before.

## 2. How it works

| Part | What it does | Module |
| --- | --- | --- |
| Requests and replies as data | `reply : Asked → Reply`, over `Saved.Opening`. Runs the search once | `Replies`, in the core |
| Text | Reads a line and writes a reply | `Driver`, support |
| Form of a line | Which of the store and the two limits stand on the line, and which are fixed | `Form`: `whole-form` for the coins, `short-form limit` for the guide |

- **`width`** is how many numbers a query has. `fits` proves it for every query, so no query is out of reach, and no number of a query is taken for a limit. `each-query` proves that each query is read from the words of its numbers.
- **`parts`** gives an answer in pieces, and the driver puts them together. A function that gives one string would write the same, but Agda couldn't compare the results, since it knows no law of string concatenation.
- Letters, reasons for refusals and events are the landed functions, imported and not copied.

## 3. What is proved, and what isn't

The theorems about bytes hold for all words after the first. Two things are only tested:

- **Lines that begin with something else than `n`, `o` or `a`.** Agda doesn't reduce a match on an unknown letter, so two programs that match letters can't be compared there.
- **Cutting the input into lines,** for the same reason.

`resumed` holds for any `Queries`, first limit, store, division of the calls, and later events, for a text within the caller's limit on length.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| The guide's text of 30 steps, opened with 30, or with 7, 20 and 3 | What would have followed | `enough`, `in-three` |
| With 20, or a page and no call | `missing 10`, `missing 30`, no text | `too-few`, `no-calls` |
| Another query; another print; a text cut short | `other query`, `other program`, `malformed` | `another-query`, `another-program`, `damaged` |
| `a`, where the form doesn't have it | `not a request`, beside a coin request that is one | `only-if-asked` |

Three files must be refused: `OneShort` gives the coins three numbers for a query, `TooFewCalls` says that 20 steps are enough, `OtherQuery` opens the text of 4 4 2 for 5 4 2.

**Tested by hand, not in CI.** Twelve faults were put into copies of the driver, such as another store or first limit than asked for, an ignored limit on the length, a missing number that isn't written, a word too many that is passed over. Agda refused `Same` each time. `Right` and `Controls` alone let four of them pass.

## 5. Compiled

**About 47,000 requests, and not one byte of difference.** The reference for the coins is the landed `saved/Main`. For the connector it is the guide's own files, taken from the document and compiled. The new program has the same files with part 3 replaced, so its texts carry the same print.

| Compared | Coins | Connector |
| --- | ---: | ---: |
| Processes that begin a search or go on, both stores for the coins | 354 | 82 |
| Of them with too few calls | 60 | 10 |
| Texts judged: right, damaged, of others, too long | 11,976, each as `o` and as `a` | 498 |
| Requests with one or two mistakes put in | 19,957 | 2,998 |
| Inputs of other shapes, such as no line end or an empty line | 9 | 9 |

The replies also agree with an account in Python: arithmetic for the answers, a count of the missing steps, and a judge of texts. For the spoiled requests only the two programs are compared.

**A changed program.** With the guide's change, two units of connector, and with one in the coins' subtraction, the rebuilt programs say `other program`. The unchanged ones take the same texts.

**Times and memory** in seven interleaved rounds after a warm-up:

| Request | Requests in one process | Landed, ms | Driver, ms | Largest live data, both |
| --- | ---: | ---: | ---: | ---: |
| Start and stop | 0 | 3.6 | 3.7 | 0.05 MB |
| Coins: judge a text | 5,000 | 96 | 102 | 0.71 MB |
| Coins: not a request | 5,000 | 18 | 18 | 0.33 MB |
| Coins: open a text, 2,639 steps again, a page | 20 | 38 | 39 | 0.11 MB |
| Coins: 3,000 empty pages | 1 | 10.0 | 10.5 | 0.44 MB |
| Connector: open a text, 6,483 steps again, a page | 1 | 9.6 | 8.3 | 0.11 MB |

All ranges overlap. The steps of the search are the same on both sides, because they are part of the output. Allocation differs by less than 1%. Ranges are in [`times.txt`](../../agda/ca34i/times.txt), the raw samples in [`raw.csv`](../../agda/ca34i/raw.csv).

**A trap on the way.** In a first version the loop over the lines called the driver's own `perform`, and the compiled program kept all lines of a batch: 7.9 MB in place of 0.7 for 5,000 texts. With the function as an argument of the loop (`each-line`), each reply is made before the next line is read. Nothing in Agda shows the difference. The cause in the Haskell compiler was not looked into.

**What is compiled in.** No proof is, in any program.

| Program | Modules | Only here |
| --- | ---: | --- |
| Coins, landed | 71 | |
| Coins, driver | 74 | `CA34I.Coins`, `Driver`, `Replies` |
| Connector, guide | 73 | `Saved.Coins`, which it doesn't need, by way of `Saved.Program` |
| Connector, driver | 75 | The same |
| Connector, after the adoption of section 6 | 73 | `Saved.Coins` is gone |

All of them also have the test workloads `CA14G.Workloads` and `CA17D.Workloads`, because the reader of events stands in `CA22M.Program`. That is so today and stays so.

## 6. Proposed signature

For Tim's decision, not done here. Two modules beside `Saved.Opening`:

```agda
module Saved.Replies where                -- core
  data Asked (Q : Queries) : Set          -- begin, go-on, judge
  data Reply (Q : Queries) : Set          -- refused, told, judged
  reply : (Q : Queries) → Asked Q → Reply Q

module Saved.Driver where                 -- support
  record Client : Set₁                    -- queries, width, fits, parts
  pair : Nat × Nat → List String
  record Form : Set
  whole-form : Form
  short-form : (limit : Nat) → Form
  one-line every-line : Form → Client → String → String
```

**Tried on a copy.** `Saved.Driver` takes over the general half of `Saved.Program`, which goes from 118 lines to 20. Two functions of the coins stay in it, because later studies import them. All 17 modules of earlier studies that import `Saved.Program` are accepted unchanged, both programs compile, and five sample requests give the same bytes.

**Kept out on purpose:** a choice of store in the short form, a count of numbers that varies between queries, and a driver for searches opened with a credit (`Saved.Funded`), which has other replies.

If it is adopted, the guide's step 7 can lose 26 lines. CAU1's owner would do that.

## 7. Limits

- All queries of one client have the same count of numbers. Kinds of queries with different counts need a filler or two clients.
- The input is read as a whole before the first reply, as by the landed programs. So this is no driver for a conversation.
- Counts, times and memory are measured, not proved. Agda's compiler, GHC and the Python account are trusted for section 5 only.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the eight modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca34i/run.py check'`, then `measure agda/ca34i` | As in section 5, output in [`recorded.txt`](../../agda/ca34i/recorded.txt). By hand, not in CI |
| `mypy --strict agda/ca34i/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca34i/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 792233c37b65f754441c27bf58c994f6867b4e09` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. The two drivers have one postulate each, for input and output. There are no unresolved assumptions.

## 9. Adopted (30 December)

**`Saved.Driver` and `Saved.Replies` are the shared driver for saved searches, and `Saved.Program` is its client for the coins.** Checked on `main` at `1e25141ea9bd9a4c62275df4fd229c27e21f7904`.

| Now | Before | |
| --- | --- | --- |
| `Saved.Replies`, `Saved.RepliesRight` | `CA34I.Replies`, `CA34I.Right` | Moved, unchanged. Core |
| `Saved.Driver` | `CA34I.Driver` | Moved, with the letters and the words for refusals from `Saved.Program` |
| `Saved.Program` | 118 lines of its own | 24 lines: `coin-client`, `program`, and `values`, `line` and `query-of`, which others import |
| `CA34I.Before` | `Saved.Program` | The coins' former program, as the reference of `CA34I.Same` |

**The interface stays as it is from now on:** `Client`, `pair`, `Form`, `whole-form`, `short-form`, `one-line`, `every-line`, and the letters and words.

- **The same replies.** `begins-same`, `goes-on-same` and `judges-same` hold between `saved/Main`'s driver and `CA34I.Before`, and the two theorems for the guide hold as before. The compiled programs wrote the same bytes for all requests of section 5.
- **Earlier studies.** All 18 modules that import `Saved.Program` are accepted unchanged, and so is the guide's step 7 as it is printed.
- **Texts stored before** are still taken: format and print are the same, and `agda/saved/run.py check` passes.
- **Compiled in.** The connector's program has 73 modules, and no longer the coins, if it imports `Saved.Driver` alone.
- **Time and memory.** Measured again as in section 5: the same allocation within 1% and the same largest live data. All ranges of the times overlap.

`agda/ca34i/run.py` takes the guide from git at the step's base, so that the guide can now leave out its own part 3.
