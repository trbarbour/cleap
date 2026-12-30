# Step CA35L: wishes across versions of an index (30 December)

Source: `doc/TASK-AGDA-CA35.md` (PR 1507), CA35L. Report `doc/reports/REPORT-CA35L.md`. Base `7e6261fac493e606c37f0c6597398a549b8a5fa4`, which has CA34L. New files only, under `agda/clients/CA35L/`, `agda/test/refused/CA35L/` and `agda/ca35l/`, and the step's own `agda/caf3/inventory/CA35L.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| When an old normal form can safely be reused on extension | `Stands` | `reusable`, `only-if`; as a check at run time, `no-longer-walk` |
| Prove the permitted transport, or recompute from the original wish | `noted`, which keeps what is needed of the wish | `carried`, `carried-drops`, `any-version`, `noted-later` |
| Can an undrawn key become significant under a legal extension? | `Kinds` | No: `kinds-agree`, `find-kinds`, `dropped-kinds`. With another fuel yes: `other-question` |
| A sibling release | `sibling-goes` | `more-freed`; `EndedWish` |
| A stale version | `nothing-lost`, `later-version` | `any-version`; `OldForm` |
| Places freed, eagerly and on demand | `at-once`, `when-asked` | `then-needed`; `recorded.txt` |
| Work of normalising eagerly and on demand | `walks` | `not-needed`, `marked-once`; `recorded.txt`, `times.txt` |
| Answers stay | `written` | `as-in-CA31L`, `told-the-same` |
| Independent model, compiled output, matched demand, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `Controls` | the three refused files, each with its neighbour |

## Audit of the roots

`CA35L.Noted`, `CA35L.Carry`, `CA35L.Versions`, `CA35L.Told` and `CA35L.Controls`, each at `clients/CA35L/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA35L.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca35l/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA35L/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**One noted way, not a normal form with the original beside it.** The brief offers a permitted transport or a new start from the original. Keeping both was weighed: it is plainly right, but each wish holds two ways that differ only below an unread place. The noted way is the original where nothing was read, and the normal form where something was. So it is the transport and the original at once.

**A check at each version, whether the old form still stands, was rejected for the pool.** `no-longer-walk` allows it, but the check is itself a walk in the new index, and the noted way needs no more than that.

**The transport is about two indexes that agree, not about an extension.** An extension is what the brief asks for, and `Longer` has it. But the proof uses only that both say the same of each key that both have read. This also covers clears, siblings and going back to an older version.

**A wish is asked again by CA33S's own `clear`.** A pass over the map of wishes that moves them all to the new version would be faster. But it would be a new operation, and each theorem of CA33S would need a new proof for it. As it is, a history of this pool is one of CA33S's.

**The wish of the session that looks up ends.** Its lookup says that it uses the index. This is CA33L's rule, and it is kept.

**On demand with a mark.** Without a mark, each clear would note all wishes again while the parts lie apart. With it a way is noted at most once for each version, so on demand never walks more than at once. This is checked for each history, not proved.

**Ways on demand are written back.** After an attempt the noted ways stand in the map, and they can go on to the next version just as the wishes could. With normal forms that would be wrong.

## Left open

The three statements about whole histories that are tested and not proved: equal charges at both times of noting, all compared ways noted, and `none-in-vain` for the wishes as they were asked. A pass over the map instead of one clear for each wish. What is left of a larger wish when a common part goes.
