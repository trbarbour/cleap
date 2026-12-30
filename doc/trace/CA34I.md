# Step CA34I: one driver for saved searches (29 December)

Source: `doc/TASK-AGDA-CA34.md` (PR 1439), CA34I. Report `doc/reports/REPORT-CA34I.md`. Base `792233c37b65f754441c27bf58c994f6867b4e09`. New files only, under `agda/clients/CA34I/`, `agda/test/refused/CA34I/` and `agda/ca34i/`, and the step's own `agda/caf3/inventory/CA34I.tsv`. `Saved`, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A reusable driver for the landed coins and connector searches | `Driver`, `Replies` | `Coins` and `Connector` are its users |
| Factor only the common request, reply and refusal handling over `Queries` | `Client`, `Form`, `Asked`, `Reply` | the four lines of a user, report section 1 |
| Preserve the output byte for byte | `written`, `perform` | `begins-same`, `goes-on-same`, `judges-same`, `guide-begins`, `guide-goes-on`; part 1 of `run.py` |
| Preserve the check of the program's identity | `reply` goes through `open-text` | `another-program`; part 4 of `run.py` |
| Preserve the count of transitions made again | the same | `resumed`, `too-few`; part 3 of `run.py` |
| Both stores, changed query, changed program, damaged text, too few steps, across processes | | parts 2 to 4 of `run.py` |
| Record the user's code and the import closure | | part 5 of `run.py`, report section 5 |
| A minimal proposed signature | report section 6 | `adopted` in `run.py`, on a copy |
| Smallest negative control and a passing neighbour | | the three refused files, each with its neighbour in `Controls` |

## Audit of the roots

`CA34I.Replies` and `CA34I.Right` are verified core. They reach no text and no `Agda.Builtin.Strict`. `Driver`, `Coins`, `Connector`, `Guide`, `Same` and `Controls` are executable support: they import `Saved.Program`, which is support and reaches Strict by `CA10F.Program`. All eight have the options `--safe --cubical-compatible`. `ca34i/Main.agda` and `ca34i/Connector.agda` are drivers with one postulate each. The files under `test/refused/CA34I/` must fail, and no root imports them.

## Decisions, and what was rejected

**Replies are data first and text second.** In a first version the driver made strings at once. Then the theorem about a search that goes on in another process was about strings, and so in support. Now it is in the core, and the text is one function of the reply.

**A reply is one list with the text at its end** (`Told`). A pair of the shown events and the text would be simpler to state, but a compiled program could run the search once for each part.

**The form of a line is a record of readers.** One grammar for all would change what one of the two programs reads. Two parsers would leave the repetition in place. A field is either read from the line or fixed (`word`, `fixed`), and the rest is one parser.

**`width` with a proof, and no parser from the user.** `Queries.query` already turns numbers into a query. So the count is all that is missing.

**The general half of `Saved.Program` is imported.** A copy would keep the coins out of the connector's program, but the two copies couldn't be proved equal, since both match on letters. The adoption moves that half instead of copying it.

**`Guide` repeats 24 lines of the guide,** so that a theorem can speak of them. `run.py` compares these lines with the document.

## Adopted (30 December)

Tim chose to adopt the driver. `Replies`, `Right`, `Driver` and `Coins` are now `Saved.Replies`, `Saved.RepliesRight`, `Saved.Driver` and `Saved.Program`, and `Before` has the coins' former program. The names above are those of the step. [Trace of the saved searches](SAVED.md), report section 9.

## Left open

The guide's step 7 (CAU1). A driver for `Saved.Funded`.
