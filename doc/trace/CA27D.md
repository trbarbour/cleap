# Step CA27D: index first positions by key (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27D (PR 1016). Report `doc/reports/REPORT-CA27D.md`. Starting commit `d4b040b4e08da41f331411834f5893cb8300a5ec`. New files only, under `agda/clients/CA27D/`, `agda/test/refused/CA27D/` and `agda/ca27d/`, and `agda/caf3/inventory/CA27D.tsv`. It imports landed modules only: CA10C, CA10D, CA10E, CA11C, CA12D (support), CA13A, CA14C, CA15A, CA18D, CA19B, CA20C, CA23F (support) and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Index the positions by key in one pass | `Index.pass`, `built` | `pass-after`, `writes-exact`; `recorded.txt` |
| R2. First-position and preset queries | `Index.first-of`, `preset-of` | `first-right`, `preset-right`, `first-is`; `questions`; `LastPlace` refused |
| R3. A private list of constraints | `Index.indexed`, `solved-by-index` | `by-hand`; `ToldOnce` refused |
| R4. The lookup invariant on every prefix | `Index.after`, `prefix`, `Exact.first-in` | `every-prefix`; `at-each-prefix`; engine `i` in `recorded.txt`; `PrefixAhead` refused |
| R5. Acceptance as CA19B's `told`, with repeated decided keys | `Index.decisions`, `tell` | `same-models`, `same-rows`; `newest-first`, `presets-needed`; `PresetsForgotten` refused |
| R6. Comparisons, writes and storage, by positions and different names | `Cost` | `asking-≤`, `asking-within`, `writing-≤`, `writes-exact`, `making-≤`, `nodes-≤`, `bits-≤`; `eight`; `recorded.txt` |
| R7. All different, all identical and widely spaced names | `Controls.from`, `copies`, `spaced`; `ca27d/run.py` | `eight`, `far-apart`; `recorded.txt`, `times.txt` |
| R8. Nothing allocated in proportion to the largest name | CA11C's trie | `nodes-≤`, `bits-≤`; `far-apart` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA27D/{Index,Exact,Cost,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA27D/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca27d/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA27D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The index holds a term for each key: the decided bit, or the variable of the first position (R1, R2).** One question then answers both queries, and the condition is the same in both cases: the term equals this position's bit. Two indexes, one for decisions and one for positions, would need two questions for each position and a rule for which comes first.

**CA11C's trie with compressed paths (R6, R8).** A name is a word of bits, so the bits lead to its place, and no order on names is needed. Its laws and bounds are proved already. An array up to the largest name breaks R8. CA10D's plain trie would have a node for each bit. A list of the names seen is shorter to write, and each question may go through all of them.

**The pass gives the conditions and the finished index together (R1).** The index is wanted for later questions too. `after` is a separate definition, for the statement about prefixes only, and `pass-after` connects them.

**The equality of a key's places is proved from CA18D's test directly (R5).** One lemma, `gained`, says what knowing one more bit adds to the presets: the equalities with that position. Both cases of the pass use it, once with the index unchanged.

**Costs are counts of the definitions (R6),** bounded by the names' own lengths. The bounds hold for any names, and no assumption about how they are spread is made.
