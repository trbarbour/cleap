# Step CA35N: an index of the places that were met (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35N (PR 1507), and Tim's request of 30 December, 04:17 UTC. Starting commit `7e6261fac493e606c37f0c6597398a549b8a5fa4`. Report `doc/reports/REPORT-CA35N.md`. New files only, under `agda/clients/CA35N/`, `agda/test/refused/CA35N/` and `agda/ca35n/`, with their lines in `agda/caf3/inventory/CA35N.tsv`. CA34T, its format and its reader, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Index the first occurrences of CA34T's places | `Indexed.pass`, with CA11C's trie | `Right.pass-right`, `as-scanned` |
| Remove the quadratic writer scan | `Indexed.as-indexed`, `write-indexed` | `Right.lookup-bound`, where the number of places doesn't occur; counts in `recorded.txt` |
| Equality with the version-3 writer | The same `encode` for the same value | `Right.as-before`, `same-text`; the whole text in `run.py`; `as-by-hand` |
| Exact order of first occurrences | `Indexed.new` | `as-scanned`; `first-times`, `other-way`; refused `LastTimeIsNoFirstTime` |
| Repeated places with different ranks | Keys of places, not of row numbers | `two-ranks`; requests with two numbers for one place, and 16 numbers for each of 64 places, in `run.py` |
| Misses | `Indexed.missed` | `as-scanned`; `first-times`, `nothing-met`; refused `MissTakesNoNumber` |
| A structural key with a proved correspondence to `same-place` | `Indexed.key`, `spell`, `names` | `Right.key-tells`, `key-only`; `by-its-words`, `told-apart`; refused `NamesCanBeCut` |
| All-distinct and repeat-heavy inputs through at least 1,024 entries | `loads` in `run.py`, up to 2,048 | `recorded.txt`, `times.txt` |
| Key construction | The request `k`, and the count of `spell` | `recorded.txt`, `times.txt`; `Right.spell-length` |
| Live data | One run more with `-G1 -A64k -F0.1` | `times.txt`; `Right.index-small` |
| No new format | `CA34T.Once.encode` and its `this-version` | `Right.read-the-same`; CA34T's reader in `run.py` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35N/{Indexed,Right,Controls}` | Verified core | None |
| `clients/CA35N/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca35n/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA35N/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A key of bits and a trie.** The repository has a trie with compressed paths (CA11C), with its lookup proved for any key and any value and its size bounded. Rejected: a balanced tree. It needs an order on places, its proofs, and a comparison of whole names on each level. Rejected: a hash with buckets, because a bucket is a scan again and the hash says nothing by itself.

**The key says everything, names included.** So the correspondence holds for all places that can be written down, also those that no search has found. For places of one plan the names follow from the choices, and a key without them would do. But that needs a premise about the plan, and `as-before` has none.

**The bits first, then the choices, then the names.** Two different places of one plan differ in the first two parts. The trie looks no further than the first difference, and a lazy program makes no more of the key.

**A mark in front of each bit.** Without it, words run into each other (`NamesCanBeCut`). Rejected: the length in front, which has to be made before the first bit can be compared.

**One pass for places and references.** CA34T goes through the places three times.

**The theorem is about any type with a test and a key.** Places come in only at the end. So the order of first times is proved without a word about plans.

## Left open

Which writer a client should call. For repeats the scan is quick already, and nothing shared changes here.
