# Step CA33M: pages for a fixed replay credit and a longest page (29 December)

Source: the brief CA33M in `doc/TASK-AGDA-CA33.md` (#1378), over CA32M (#1335). Base `5a3df3da925f27308e7ec899c02aec2e32423e3e`. Report `doc/reports/REPORT-CA33M.md`. New files only: `agda/clients/CA33M/`, `agda/test/refused/CA33M/`, `agda/ca33m/`, `agda/caf3/inventory/CA33M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The least free reserve for a known target, from where the last page begins | `Planning.least` | `Right.comes` (enough), `needed` (necessary); `run.py check`, part 1, against all divisions into pages |
| R2. A schedule that is feasible, or a proof that there is none | `Planning.lengths`, `planned` | `Lengths.shape`; `Right.these-come`, `short-never`; `run.py check`, part 2 |
| R3. Command, room and work premises apart | `Needs.commands`, `Needs.allowance`, `Right.Room-for` | `Right.comes`; `Lengths.fewest`; `Controls.short-credit`, `short-commands`, `short-work` |
| R4. No remaining work, one page, an exact multiple, and one transition beyond | | `Controls.nothing-to-do`, `opened-only`, `one-page`, `one`, `a-multiple`, `two`, `one-beyond`, `two-and-one` |
| R5. The first replay is charged once | the credit of `least` is T and the reserve | `Right.Comes.replayed`; `run.py check`, part 5 |
| R6. What a caller without a known end can guarantee | `Planning.most`, `as-far` | `Right.goes-as-far`, `no-further`, `last-word`; `Controls.not-known`; `run.py check`, part 3 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA33M/{Planning,Lengths,Reach,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA33M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA32M.Program` |
| `ca33m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA33M/*` | Refused, outside both | The core's | None |

`Planning` imports no proof. `Right.comes` is CA32M's `goes-on` with its premises met by the plan. `Reach` goes through CA32M's desk command by command with `opening-is`, `unpaid-is`, `replay-is` and `page-is` of `CA32M.Steps`, and through all other outcomes itself.

## Manual checks

`python3 agda/ca33m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca33m/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**The short page comes first (R1, R2).** The first idea is to ask for full pages until less is left. Then the last page is the short one and begins later than it has to. With the short one first the last page is full, so it begins at the target less L. `Controls.short-one-last` has both ways.

**`needed` is about the desk, and not about lists of numbers (R2).** It says what any pages of at most L can make at any budget: with little room, few places, a budget that ends early, and requests that stop at an answer. So it isn't an artefact of how plans are written.

**The room is a premise and no number of the plan (R3).** It depends on the answers, which a caller doesn't have before. `planned` compares only the three numbers that it can know.

**`most` for whoever doesn't know the end (R6).** One list of pages is the best for all searches at once. So the end isn't needed for the choice of pages, but only for the choice of the credit.

**Rejected:** division with remainder for the lengths. The list is built from its end by taking away L, so nothing has to be proved about division, and it takes as many steps as there are pages.

## Left open

The least room. A target that depends on answers instead of transitions. How to divide a credit among several desks.
