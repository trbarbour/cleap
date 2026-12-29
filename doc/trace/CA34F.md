# Step CA34F: an inequality for what four blocks share (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34F (PR 1439), and Tim's request of 29 December, 18:35 UTC. Starting commit `792233c37b65f754441c27bf58c994f6867b4e09`. Report `doc/reports/REPORT-CA34F.md`. New files only, under `agda/clients/CA34F/`, `agda/test/refused/CA34F/` and `agda/ca34f/`, with their lines in `agda/caf3/inventory/CA34F.tsv`. CA33E, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The inequality for finite visible images, with ternary closure as an explicit hypothesis | `Third.Closed`, `Bound.product-bound` | `four-fits` |
| Work independently of E | No proof that blocks are closed. `Closed` is a premise | `OfBlocks` |
| Count fibres by translation | `Fibres.at-place`, `Bound.few` | `at-most-each`, `into` |
| An executable filter over the six pairs | `Filter.allows`, `candidates` | `four-allowed`, `four-kept` |
| Retain zero | `allows c zero` | `none-shared`, `same-numbers`; refused `NothingShared` |
| A case where the bound is tight | `one-bit-each` | `tight` |
| Unrestricted sets without closure | `open-pair`, `Three` | `wrongly-refused`, `not-closed`; refused `AnySets` |
| Measure actual endpoint improvements | `run.py` | `recorded.txt`: none; `triples-allowed`, `top-kept` say why; refused `TopRemoved` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34F/{Third,Fibres,Bound,Filter,Right,Controls}` | Verified core | None |
| `clients/CA34F/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca34f/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA34F/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**No client uses the tests.** Before the work began, the coordinator had a proof by hand that they can't move an end of CA33E's interval for closed sets. No fault was found in it. Its part about this inequality is now proved (`triples-allowed`). So there is no timing, and a filter is only there as a function with its theorem.

**One theorem for q and for the triples.** `product-bound` speaks of any T that goes along with the common differences. Rejected: a proof for q alone, which would have needed a second one for the triples.

**Going along is shown for each member alone,** and then for what several share. So each of the six pairs needs four short facts, whatever T is. Rejected: a proof for each of the 30 cases.

**The first pair of a list as the fixed one.** Rejected: a chosen pair for each sum, which would need a search.

**`Apart` for lists of pairs,** and `Once` only for tuples. `Once` speaks of equations between memberships, and for pairs that would have needed a test for equality of pairs.

**The sum of three, not of two.** Blocks may not show the tuple of zeros, so they aren't closed under the sum of two.

## Left open

That the interval for closed sets is one number, or 0 to the least triple. This needs that their sizes are powers of 2. It is for CA34R, which also has CA34E's proof that blocks are closed.
