# Step CA21K: CA19F's quick report, made once (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21K (PR 724). Starting commit `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`, from before CA20H landed. Report `doc/reports/REPORT-CA21K.md`. New files only, under `agda/clients/CA21K/`, `agda/test/refused/CA21K/` and `agda/ca21k/`, with their lines in `agda/caf3/inventory/CA21K.tsv`. CA15E, CA19F, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private replacement on the hinted route | `Once.quick-once`, `from-report` | `Right.same-quick` |
| And on the ordinary route | `from-outcome` | `Right.same-quick` |
| Equal answers and the precise `Told`, for every offer | | `Right.same-ask`, `same-told`; with CA19F's theorems `answers-once`, `told-once` |
| One match on the report | `from-report` | The count of reports in `recorded.txt` |
| Reports counted apart from the recursion inside CA15E | `run.py`: entries of `CA19F.Package.report-at`, and of `CA15E.Prune.prune` | `recorded.txt` demands the first; the second is in `observed.txt` |
| The test survives a change of CA15E | Three versions made on copies | `run.py check`, on trees from before and after CA20H |
| Each field, and both in both orders | Demands `a`, `s`, `b`, `r` | `run.py` |
| Refuted at the root | | `Controls.refuted-at-once`; `run.py` |
| Unknown status | | `Controls.unknown-status`; refused `SkippedForgotten`; `run.py` |
| Fallback | | `Controls.fallback`, `open-target`; refused `FallbackForgotten`; `run.py` |
| An explicit double invocation | `Controls.quick-twice` | `same-twice`; the runner demands two reports |
| The complete route as well | Way `n` | `observed.txt` |
| The smallest source repair, without an edit of CA19F | `run.py`: `PROPOSED` | Built on a copy, compared and counted; CA19F's `Right` and `Controls` accepted with it |
| Times | `run.py measure` | `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA21K/{Once,Right,Controls}` | Verified core | None |
| `clients/CA21K/Program` | Executable support | `Char`, `String` for requests |
| `ca21k/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA21K/*` | Refused | None |

## Decisions, and what was rejected

**A match in a function of its own, and a helper that keeps its call whole.** With the match alone the ordinary route still searched twice, which I found by counting. `quick-bare` keeps that version as a control. `once` is ordinary application, so every proof is `refl`.

**No opaque definition and no `NOINLINE`.** The first would stop CA19F's closed cases from computing. The second was tried in CA20H and doesn't help.

**The counts of the inner search are written down and not demanded.** They change with every repair of CA15E, and this step's claim is about reports.

**Each version is made from the text of the tree.** The runner undoes or applies CA20H's change on a copy. So it needs no import from another step's branch, and never asks for the old defect to stay.

## Left open

Adoption in CA19F. The rule by which Agda writes such calls out isn't known, so the count has to be repeated after an upgrade.
