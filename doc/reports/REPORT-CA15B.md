# Report: step CA15B (which assignments one lazy search path stands for)

25 December 2026 · Claude for Timothy Barbour · Brief [CA15B](../TASK-AGDA-CLP.md#ca15b) · Trace [`doc/trace/CA15B.md`](../trace/CA15B.md) · Baseline `b1fc737` · Sources [`agda/clients/CA15B/`](../../agda/clients/CA15B), [`agda/test/refused/CA15B/`](../../agda/test/refused/CA15B), [`agda/ca15b/`](../../agda/ca15b)

## 1. Answer

**One path stands for exactly the rows that agree with the bits it read.** Every bit that it didn't read is still free, so the path stands for 2ᵏ rows if k bits are unread. These are proved in the verified core, for every program of the fragment and any number of bits:

- **Every row follows exactly one path**, at every fuel. The path ends in an answer, in a failure, or where the fuel stopped it.
- **The path ends as the program does under that row**, and has read exactly the bits that the program reads under it. A stopped path keeps the rest of the program, and this rest gives the row's result.
- **Counts of rows are sums over paths.** An answer counts with the size of its region, not as one.
- **`Kics.Runtime.search` reports the answers of these paths**, in the same order and with the matching status, if no two bits share a key.

**An unread bit must stay open.** Setting it to `false` at once picks a row of the region, but a later condition can need the other one. This holds for every unread bit of every path (`too-early`).

**Two alternatives overlap unless the choice between them is recorded.** With the choice as one more bit of the row, everything above holds again. Without it, every row belongs to exactly two paths (`twice`).

## 2. The fragment and its meanings

A program over `n` bits is an answer, a failure, or a test of one bit with two ways to go on. A bit may be read again, and may never be read. `run` gives the result under a whole row, or none. It knows no search, key or fuel.

A partial assignment has one value or none for each bit. So two opposite values for one bit can't be written. `Extends` says that a row has every value of a partial assignment. The rows that do are its **region**.

`paths` is the full account of a bounded search. The search itself reports answers and a status. The account also has the failures and the stopped paths, each with the bits it has read. A stopped path keeps the program that is left.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **A row in the region of the start is at one place in one path's region, and no other row is in any** | `Regions.follows`, `one-path` |
| **The path ends as the run does, and has read what the run reads** | `right` |
| Fuel for each open bit is enough, however often bits are read | `ended`, `Link.enough` |
| Going on from the stopped paths with fuel g gives the account at fuel f + g | `resume` |
| `fill` lists each row of a region once, and no other row | `Count.filled` |
| **A region has 2ᵏ rows for k unread bits** | `region-size` |
| The sizes add up to all rows, at every fuel | `all-counted` |
| **The rows whose result passes a test are the sum of the paths' shares**, at every fuel | `counted` |
| **The search returns the account's answers, order and status**, also after earlier decisions | `Link.searched`, `from-start` |
| A condition on one bit keeps exactly the rows that satisfy it | `Later.narrowed` |
| An unread bit set to `false` too early loses a row that a later condition allows | `too-early` |
| More program after an answer divides the same region again | `carried`, with `follows` |
| **Without its label, an alternative gives each row two paths** | `twice` |

The share of an answer is its whole region if the value passes, and nothing otherwise. A failure has none. The share of a stopped path is counted from the program that is left. So `counted` has no hypothesis on the fuel.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| `if x then y else False` | Three successes with regions of 2, 1 and 1 rows. Two values. `false` has three rows and two occurrences | `lazy-paths`, `lazy-counts` |
| The same function reading both bits | The same results under every row, and four successes | `same-meaning`, `eager-search` |
| The later condition `y = true` | The first path keeps one row of two, the second none, the third its only one | `later-paths`, `regions-narrowed` |
| `y` set to `false` as soon as `x` is false | The answer `false` is lost | `answer-lost`, `hurried-search` |
| A bit read twice | Three ways down the program. No row fits the one that reads `false` and then `true`. The account has two paths, and fuel 1 is enough | `three-ways`, `no-row-fits`, `two-paths` |
| A failure | The search doesn't report it. The account has it, with its two rows | `half-paths` |
| Nothing is read | One success for all four rows, at fuel 0 | `unread-all` |
| Fuel 1 for two reads | One answer and one stopped path. They hold two rows and one row with the value `false` | `cut-paths`, `cut-shares` |
| `7 <\|> 7` beside two bits | Without the label both paths have all four rows, and the sizes add up to eight. With it each row has one owner | `two-owners`, `too-many`, `one-owner` |
| Two bits with one key | The search finds only the rows in which they are equal | `shared-search` |

Five refused files each have an accepted twin before the refused line: `ForgottenLabel`, `EarlyFalse`, `SharedKey`, `OccurrencesAsRows`, `ShortFuel`.

## 5. What restores disjoint regions

Record which alternative was taken, as a value for one more bit, and count that bit in the row. The proof then is the same as for any other bit, and no further tag is needed. **Keeping only the position in the list of answers isn't enough:** it tells the two paths apart, but their regions still share every row, so sizes can't be added.

The label isn't a bit of the problem, however. A count over rows with the label is a count of derivations. A client that wants to know how many rows of the problem have a value must not add up the regions of both alternatives.

## 6. Comparison with an account from the rows alone

`agda/ca15b/regions.py` draws 60 programs with up to four bits from a fixed seed, some with bits known at the start. Its account runs the program under every whole row, notes the first reads, and groups the rows with the same note. It has no search. Agda computes 645 equations by `refl` for 129 searches at every fuel up to the number of open bits: the paths and how they end, the sizes, the shares and the count for the value 0, and the outcome of `Kics.Runtime.search` with a decision on a foreign key.

Seven accounts that are wrong in one respect were refused: an unread bit taken as `false`, each path counted as one row, a failure or a stopped path left out, a stopped path taken for a failure, the other order, and a second read that goes both ways.

## 7. The Lean twin

[REP24](REPORT-REP24.md) asks the same of the Lean runtime. Neither study imports the other. Both find that an assignment belongs to at most one path, that the count of assignments is a sum of shares, and that occurrences aren't a function of the meaning.

| | REP24 (Lean) | CA15B (Agda) |
| --- | --- | --- |
| Programs | Any for "at most one path"; finite choice-only ones for the counts | The private fragment only |
| Alternatives of a choice | Any number | Two |
| Share of a waiting path | Its size, so bounds for the count | The rest of the program, so an exact count |
| Which bits a path has read | The path's map | The map, proved equal to the reads of the run |

## 8. What the hybrid search would need

The reference here is depth-first search at a fixed limit. The hybrid search ([CA14G](REPORT-CA14G.md)) keeps the choices at which the limit stopped it, raises the limit and goes on from there.

**Already here:** a stopped path isn't lost. It keeps its region and the rest of its program, and `resume` continues all of them. So at every limit, the answers so far, the failures and the waiting choices divide all rows between them.

**Still needed:**

1. **A match between the hybrid's waiting choices and the account's stopped paths.** The hybrid keeps decisions, a key and two subtrees. The account keeps a partial assignment and a program. `Link.Agree` is the relation that a proof would carry along.
2. **The order.** `resume` puts each continued path in its old place, as depth-first search does. The hybrid returns answers round by round. [CA17A](REPORT-CA17A.md) proves which order that is. Regions and counts don't depend on it, but a proof has to say so.
3. **A statement for a pause inside a round.** Then the frontier also has subtrees that are neither finished nor waiting for the next limit, and they own rows too.

The version that starts again from the root needs only the account at each limit, since its rounds find each path again. It must not add up regions over several rounds.

## 9. Trust and limits

All six modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support. Each was checked as a root from no interface files, in a copy without the Cubical library, with exactly the options `--safe --cubical-compatible` and warnings as errors. There is no postulate and no new assumption. They import `Kics.Base` and `Kics.Bag`, and only `Link` and `Controls` import `Kics.Runtime`.

- **Proofs:** section 3. **Model tests:** sections 4 and 6. **Measurements:** none.
- **Unconstrained bits only.** With a condition between bits, such as `x ≠ y`, a region is no longer given by separate values, and its size isn't a power of two. `narrowed` covers a condition on one bit.
- **Deterministic leaves.** One alternative is treated as a bit of its own. A nested one needs a bit for each choice.
- **"Read" isn't "needed".** A path has what this program reads. Another program with the same results may read less.
- **`fill` takes 2ᵏ steps.** It is a specification. The size comes from the unread bits alone.
- **No link to generated programs.** That a compiled source program has this form isn't shown here.

## 10. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca15b/regions.py'`, about a quarter of a minute. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA15B/` and each of `Program.agda`, `Regions.agda`, `Count.agda`, `Link.agda`, `Later.agda`, `Controls.agda`.
- The whole pilot check: `agda/scripts/check.sh`.
- The smallest witnesses: `Controls.lazy-paths`, `answer-lost` and `two-owners`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.

## 11. Recommendation

1. **Give a client the bits that a path read, and not a completed row**, if it may add conditions later.
2. **Count rows by shares and derivations by occurrences**, and name which one a result reports.
3. **Record every alternative.** Without the label, neither regions nor sizes can be combined.
4. **For CA15D:** a partial assignment is the simplest residual answer. `narrowed` and `settled` are its refinement and its witness, for conditions on one bit.

No decision of Tim's is needed for this step to land.
