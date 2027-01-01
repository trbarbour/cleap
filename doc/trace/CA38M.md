# Step CA38M: how far the next end can be (1 January)

Source: the brief CA38M in `doc/TASK-AGDA-CA38.md` (#1701), over CA37M (#1655). Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. Report `doc/reports/REPORT-CA38M.md`. New files only: `agda/clients/CA38M/`, `agda/test/refused/CA38M/`, `agda/ca38m/`, `agda/caf3/inventory/CA38M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The largest distance to a later end for a fixed first limit, or a family without a bound | | `Gap.gap`, `gap-one`, `gap-small`, `first-later`; `Kinds.a-near-tree`; `run.py check`, parts 1 and 2 |
| R2. The role of the number of transitions seen | | `Gap.gap` (none for the bound), `gap-small`; `Controls.zero-later`; `run.py check`, part 2 |
| R3. A tight witness | `Tight.three-away` | `Tight.tight`; `Controls.seven`, `the-trees`; `run.py check`, part 3; `TwoIsEnough`, `AnyLimit` refused |
| R4. Verified against all small trees | | `run.py check`, part 1 |
| R5. Impossible, only here, both, and only later are apart | `Kind.Kind`, `kind-of` | `Kinds.is-right`; `Controls.four-kinds`; `OverHere` refused |
| R6. No decisions at the beginning | `CA37M.Places.first-moves` | `Kinds.Says` is about `CA37M.Fits.Fits`, a search from its beginning |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA38M/{Kind,Shorter,Zeros,Gap,Kinds,Tight,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA38M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA37M.Program` |
| `ca38m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA38M/*` | Refused, outside both | The core's | None |

`Kind` imports no proof.

## Manual checks

`python3 agda/ca38m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca38m/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**One number for all first limits (R1).** A bound that grows with the first limit was expected. The search of all states up to 18 transitions showed three everywhere, and that was then proved.

**A change of one transition, and not a best way (R1).** `Shorter` takes any way to the places with the nearest later end, and changes one silent transition in it: a choice that waits becomes a failure, and so does a choice that was made before; a choice that is opened becomes one that was made before. Less is left then, and never nothing where three or more were. No rule for the best way is needed.

**The kind without "nothing seen" (R5).** Before the first transition the end can be one transition away, and then not before the third. So "one first later end and all after it" is wrong there, and `kind-of` takes at least one transition. CA37M has that case.

**A family of beginnings for the witness (R3).** One example for the first limit 2 would leave open whether the bound drops for larger ones. `three-away` has one for each first limit from 2 on.

## Left open

For a fixed first limit from 2 on, whether three is still needed after any number of transitions. With the limit 2 it was not seen behind the ninth. That `three-away` is as short as possible is computed for the limits 2 to 5, and not proved.
