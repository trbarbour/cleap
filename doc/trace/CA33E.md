# Step CA33E: when four blocks need the question for all four (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33E (PR 1378), and Tim's request of 29 December, 00:10 UTC. Base `5a3df3da925f27308e7ec899c02aec2e32423e3e`. Report `doc/reports/REPORT-CA33E.md`. New files only, under `agda/clients/CA33E/`, `agda/test/refused/CA33E/` and `agda/ca33e/`, with their lines in `agda/caf3/inventory/CA33E.tsv`. CA30R, CA31R, CA32P, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The interval over all proper numbers | `Interval.four-limits`, `union-limits` | `recorded.txt`: all 32,768 families of small sets |
| Enclosure for q and the union, with CA32P | `Right.fitting`, `all-numbers` of CA32P | `four-inside`, `union-inside` |
| Negative intermediate values, by separating signs | Pairs are taken from the triples, and members add first | `Tight.each-above`, `cut-off` |
| Decline an incomplete ledger, or request what is missing | `Client.read` (`needs`), and `attempt` completes it | `read-right`, `one-missing`; refused `NineAnswers` |
| A forced q that isn't 0 | | `saved` |
| A forced 0 with no empty triple, if attainable | For sets | `forced-none`; not for blocks, report section 5 |
| Both parity controls | | `ambiguous`, `asked-for`; refused `ParityForced` |
| Questions for all four saved after CA32P's exits | `run.py` | 486 or 104 against 66 |
| Tightness for sets, apart from blocks | `Tight` for sets; `run.py` for blocks | `just-between`, `wide`; refused `TooMany` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA33E/{Interval,Tight,Client,Right,Controls}` | Verified core | None |
| `clients/CA33E/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca33e/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA33E/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The fourteen inequalities are stated as sums on both sides,** in two lists. The limits are the largest and smallest of the differences, and one lemma for each list relates the two. Rejected: signed numbers in the program, which would be a second arithmetic only for terms whose cut at 0 is right anyway.

**Tightness is a theorem on fifteen sizes.** The witness for each q is computed (`regions`). Rejected: a search, and a list of tuples for each set, which would add nothing to the numbers.

**Sets of members are masks of four bits,** so the fourteen proofs for members use two lemmas, and which triple lies in which pair is computed. Rejected: fourteen proofs by hand.

**CA32P's two exits are left out of the way out.** The interval covers the empty triple (`empty-forced`), and the look at CA31R's limits on the complete ledger brings nothing more. It would cost 43 more reads of cells.

**Without an allowance for the last question the way out still completes the ten answers.** Rejected: to do nothing, as CA32P does. The interval is worth the solves.

## Left open

Numbers in the interval that no four blocks have. The same for five members.
