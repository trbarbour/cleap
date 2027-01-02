# Step CA38R: a direct count with the cap and without it (2 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38R (PR 1701), and Tim's request of 1 January 2027, 19:07 UTC. Starting commit `6217f9619b5ed1dc4bcb3e21aa653b3dcd9f1351`, which has CA38D, CA38G and CA38K. Report `doc/reports/REPORT-CA38R.md`. New files only, under `agda/clients/CA38R/`, `agda/test/refused/CA38R/` and `agda/ca38r/`, with their lines in `agda/caf3/inventory/CA38R.tsv`. CA35S, CA37G, CA37R, CA38D, CA38G, CA38K, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The best measured direct handoff | CA38K's two: `at-once` for the number, `client-first` for limits at a small credit | CA38K's report; `Right.as-before` |
| With and without the universe cap | `First.Cap`, `cut`, put on once before direct counting | `Handed.cut-safe`, `Right.low-enough` |
| Under the same total credit | One credit for the client and for direct counting | `Right.within`; `compared_part` in `run.py` |
| Preserve the bound | The credit, and the amount that is enough | `Right.within`, `Right.ends`, `Right.cap-never-costs` |
| Preserve unique direct payments | `Once`, for all regions together | `Right.no-two-alike`, `Handed.at-once-alike`; `run.py` for each family |
| Show cross-phase recomputation separately | The columns "pairs paid again", "triples paid again" and "different choices" | `recorded.txt`; `Controls.paid-again`, `PaidOnce` |
| Report the smallest justified option to Tim | The report, sections 1 and 9 | |
| After D, G and K | Imports of `CA38D`, `CA38G` and `CA38K`, which are in the starting commit | The imports |
| Smallest negative control with a passing neighbour | `PaidOnce`, `CapAlone`, `MoreIsBetter` | Agda refuses them |
| Slow closed proofs in a leaf module | `Controls` | A changed number in a copy is refused |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA38R/{First,Fewer,Once,Handed,Right,Controls}` | Verified core | None |
| `clients/CA38R/Program` | Executable support | Characters and strings for requests, imported |
| `ca38r/Main` | Driver, outside both | Its postulate for input and output |
| `test/refused/CA38R/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The cap is put on once, where direct counting begins.** CA38D proves that a second one changes nothing. Rejected: a cap inside the ordinary client. CA38D measured what that could save, and it would change CA35S.

**Two ways and not one.** CA38K found no single best way. Which one is better depends on whether the number or good limits are wanted. Rejected: to choose between them again here.

**The statements about a handoff are for any sound ledger and safe limits** (`Handed`). `Right` then puts the client before it. So they hold for other clients too, and Agda checks them in seconds.

**`Once` says what a payment is for by blocks of the family.** CA38G's entries name places in a region. Two regions could have equal places, so the proof goes through the blocks.

**No theorem says that the limits after the client are never wider with the cap.** The budget that one region saves goes to the next one, and one solve more can make the limits of a count worse (`Controls.one-more`). For one count of all blocks there is the theorem (`Handed.at-once-no-wider`).

## Left open

Whether a cap is offered to callers is Tim's. A store of joint blocks for what the client has paid would be a new design, and isn't part of this step.
