# Step CA35T: one form for texts of version 3 (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35T (PR 1507), and Tim's request of 30 December, 04:17 UTC. Starting commit `846e85ef02c25b8d459e6995ec02a05f7ff2c82a`, which contains CA35N (PR 1535). Report `doc/reports/REPORT-CA35T.md`. New files only, under `agda/clients/CA35T/`, `agda/test/refused/CA35T/` and `agda/ca35t/`, with their lines in `agda/caf3/inventory/CA35T.tsv`. CA34T's format and reader, CA35N, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Test canonical reading of the private format | `Canonical.canonical`, `strictly` | `strictly-takes`, `strictly-only`, `strictly-after`; `run.py` |
| Characterise what round-trips byte for byte | All that decodes does, through `decode` and `encode`. Through the normaliser, just what has `Right.Canonical` | `round-trip`; `stays`, `stays-only` |
| Exhibit accepted noncanonical duplicates and unused entries | Texts by hand | `double`, `unused`, `only-unused`; also `other-order`; refused `AnyOrderIsNoForm`, `TwiceIsNotTaken` |
| A private normaliser | `Canonical.normalised` | `twice`, `one-text`, `only-one-text`, `written-stays` |
| It preserves every decoded result and miss | Every reply, refusals too, for every text and request | `same-reply`; `nowhere-stays`, `untouched`; refused `NowhereIsNoMiss`; `run.py` |
| Keep the current decoder's acceptance unchanged | CA34T's modules aren't touched. The strict reader is a second function | `same-reply`; the diff |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35T/{Canonical,Right,Controls}` | Verified core | None |
| `clients/CA35T/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca35t/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA35T/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The form is what CA34T's writer makes:** places in the order in which the references first need them. Rejected: places sorted by their keys. The writer's texts would then not have the form, and each would have to be written again.

**The normaliser needs no request.** It works on the places as they stand in the text. So it can be used before anybody knows whose text it is. Rejected: to drop places that the request doesn't have, since their numbers are answered in CA34T's way and that reply would change.

**A reference to no place leaves the text as it is.** Rejected: to make it a miss, or to renumber the others, since then the refusal would be lost or name another place.

**The strict reader compares the text with its form.** Rejected: a test of its own for `Canonical`, which would need another proof and save only the writing. The predicate stands in `Right`, and the two are proved to agree.

**Uniqueness is proved by looking places up,** and not by lists that grow at their end. Two pairs that lead to the same agree at more and more places, so no list has to be cut or joined.
