# Step CA28K: one row checked at its number (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28K (PR 1037), and Tim's request of 27 December, 03:46 UTC. Starting commit `21913562038502df851c7ddf21934cee070b20b7`, a later `main` than the brief's `6e98e1c3`. Report `doc/reports/REPORT-CA28K.md`. New files only, under `agda/clients/CA28K/`, `agda/test/refused/CA28K/` and `agda/ca28k/`, with their lines in `agda/caf3/inventory/CA28K.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged. No other CA28 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A stateless check of one row at an absolute number and fuel | `Check.check`: a function of the query, the fuel, the number and the pair | Its type; `Work.check-cost` |
| By the arithmetic line | `Check.coins-at`, from CA13D's `lowest` | `Right.good-at`, `at-good` |
| Agreement with the generated `change` at that number | `Right.Change`: `accepted` and `found` | Agda, for all inputs; 406,503 requests in `recorded.txt` |
| A feasible row at the wrong number refused | `Controls.wrong-place`; `Right.one-number` | `refl`; Agda |
| An unaffordable row refused | `Controls.too-little` | `refl` |
| A duplicate in place of its neighbour refused | `Controls.twice`; refused `TwiceInARow` | `refl`; Agda's error |
| What a whole range and the status still need | `Right.range`, `none-right`, `reply-right`, `reply-from`; `Controls.rows-are-enough`, `same-rows`, `past-the-end`; refused `RowsAreEnough` | Agda; Agda's error |
| No transport or protocol changes | New files only; CA27K isn't imported | The diff |
| An independent model | `solved`, `bought`, `said` in `run.py` | `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA28K/{Check,Right,Work,Controls}` | Verified core | None |
| `clients/CA28K/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca28k/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA28K/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Test the row itself, and not the span of all answers.** CA25M's span would do too, for up to 45 operations. The row's own price is enough, because everything before a paid row is paid for as well.

**The equation is tested by adding.** The difference `t - 2 y` stops at 0, so it would need a second test.

**A theorem about any search with these answers,** used for the generated one (`Against`, `Change`). So the coin's worth stays open.

**No new kind of reply.** The brief excludes it. `check-reply` takes plain rows and a status.

## Left open

Two coins of equal worth. A page check that computes the least number of coins once.
