# Step CA37L: the regions can't be divided further (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37L (PR 1637), and Tim's request of 31 December, 20:19 UTC. Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1`, which has CA36D. Report `doc/reports/REPORT-CA37L.md`. New files only, under `agda/clients/CA37L/`, `agda/test/refused/CA37L/` and `agda/ca37l/`, with their lines in `agda/caf3/inventory/CA37L.tsv`. CA36D, CA36S, shared modules, the generator, `check.sh`, CI and the pin are unchanged. Nothing of CA37D or CA37H is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Paths of pairs that haven't been proved empty | `Paths.Link`, `Path` | `from-end-to-end`; refused `AfterTheSplit` |
| Every path stays inside a component | `Paths.path-stays`, for every ledger | `connected` uses it; closed cases |
| Any two members in it are connected, or a concrete obstruction | `Paths.connected`, `undivided`, for ledgers with `Both-ways`; `Answers.both-ways-after`: the client's all are. The obstruction without it: `Controls.one-sided`, `no-path` | A planted fault that CA36D's theorems accept; refused `OneSided` |
| What a new zero can split | `Answers.empty-pair`; `NewZero.at-most-two`, `keeps-together` | `in-the-middle`, `at-the-end`, `way-round`; refused `WayRound` |
| Which other regions stay unchanged | `NewZero.untouched`, `inside-one` | `only-one-splits` |
| Unknown pairs | A pair without an answer is a link | `nothing-known`, `one-region` |
| An isolated block | | `at-the-end`, `all-alone` |
| Repeated positions | Members are positions, not blocks | `twice` |
| The empty family | | `no-member` |
| Connectivity is not semantic overlap | `Shared.share-linked`, `linked-share` | `in-one-region`, `but-not-linked` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37L/{Paths,Answers,NewZero,Shared,Controls}` | Verified core | None |
| `test/refused/CA37L/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A link needs both cells to be silent.** `separate` says of two regions that one of the two cells names the pair as empty. So this is the notion for which a path stays inside with no condition. Rejected: a link by the one cell that the partition reads. That would make the second half hold for every ledger, but a link would then depend on the order of the members.

**The condition is on the ledger, and is proved for the client.** Rejected: to change CA36D so that it reads both cells. Its results would be the same for all ledgers that exist.

**`Link` is a record.** As a pair of equations Agda couldn't tell which ledger was meant.

**The effect of an empty pair is stated for any two ledgers of which the second has just this news** (`New`), and `empty-pair` gives it for CA30R's answer. So it also serves a ledger that is written in another way.

## Left open

- Whether an untouched region is also the same list, in the same order.
