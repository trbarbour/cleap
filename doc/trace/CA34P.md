# Step CA34P: the amount due is kept as a number (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34P (PR 1439). Starting commit `792233c37b65f754441c27bf58c994f6867b4e09` (PR 1437), which has CA32Q and CA33N. Report `doc/reports/REPORT-CA34P.md`. New files only, under `agda/clients/CA34P/`, `agda/test/refused/CA34P/` and `agda/ca34p/`, with their lines in `agda/caf3/inventory/CA34P.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The large traversal found in CA33N, isolated | Ways `H`, `E` and `O` of `Program` | `recorded.txt`, `measured.txt` |
| The natural target with a proof that it denotes the same lifted numeral | `Target.Target` | Agda |
| No read-back when the caller supplied the number | `Target.route-with` | Counts in `recorded.txt` |
| Offer, guard and solver demand compared separately | Ways `O`, `P`, `L`, `G`, `R`, `K` | `recorded.txt`, `measured.txt` |
| Outcomes on a concrete supported query | `Questions.reply-right` for ten questions; `Right.capped-with-right`, `one-with-right`, `installed-with-right` for every offer | Agda; 273,401 requests in `recorded.txt` |
| A bounded driver | 300 s and 4 GB for each run | `run.py` |
| Whether constructing or evaluating the term still forces a walk | Ways `H` and `E`, the counts of `numᴸ` | Report, section 3 |
| No new primitive or generator edit | New files only | The inventory gate |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34P/{Target,Right,Questions,Controls}` | Verified core | None |
| `clients/CA34P/Program` | Executable support | `Char`, `String` and `_-_` for requests; `Agda.Builtin.Strict` as in CA32Q's program |
| `ca34p/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA34P/*` | Refused | None |

## Decisions, and what was rejected

**The proof is about the arguments, not about the offer.** `Target` says that the variable which the package names has the value `numᴸ n`. So it works for every offer that the generator makes, and for the ten questions here the proof is `refl` for all arguments.

**The route is replaced and nothing behind it.** All clients take a route. So one equation between routes carries every theorem about them over.

**An offer without a package has nothing to give.** The type is then the unit type, and the ordinary search answers as before.

**The installed client still walks,** because it gathers the keys of all arguments and looks for them in the target. I left that as it is and recorded it: CA32Q's and CA23Q's clients gather only the keys of the sum.

## Left open

The installed client's keys. A target with choices, which has no hints in CA19F either.
