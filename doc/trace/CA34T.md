# Step CA34T: each selected place once in one text (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34T (PR 1439), and Tim's request of 29 December, 18:35 UTC. Starting commit `d6949955981e449561bedf41a63a8f6e466423f3`, the first main with CA34N that I used. Report `doc/reports/REPORT-CA34T.md`. New files only, under `agda/clients/CA34T/`, `agda/test/refused/CA34T/` and `agda/ca34t/`, with their lines in `agda/caf3/inventory/CA34T.tsv`. CA31I, CA32I, CA33I, CA33T, CA34N, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Repeated selected places are encoded once | `Once.distinct` with `same-place`; `Once.format` | `Right.places-once`; `as-text`, `two-numbers`; the account's writer in `run.py` |
| A private CA33T variant | `Once.write-once`, with CA33T's rules and selection; version 3 | `written-by-numbers`, `same-text`; `not-several`, `not-single` |
| The faster fuel check | CA34N's `same-run` in `Once.known` | `fuels`; units compared in `recorded.txt` |
| A reference or a miss for every input position | `Once.references-of`; the result of `Once.seen` | `Right.read-places`; `come-back`, `nothing-there`; refused `MissIsNoPlace` |
| Decoded observations agree with the original | `Right.as-original`, for every function of the states | Agda; CA33T's text and places in `run.py` |
| Including first row and suffix | `Right.rows-and-rest`; `as-original` | Agda; `come-back`; 1, 3 and all answers in `run.py` |
| Dangling references are rejected | `Once.resolved`, `Refusal.dangling` | `Right.judges`, `no-dangling`, `dangling-refused`; `dangles`; refused `RepeatHasNoPlaceOfItsOwn`; changed texts in `run.py` |
| All-distinct, repeat-heavy and first-row-only demand | `run.py`, `loads` and `runs` | `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34T/{Once,Right,Controls}` | Verified core | None |
| `clients/CA34T/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca34t/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA34T/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Places are compared, not row numbers.** The first version looked for equal numbers, which is one comparison each. The compiled comparison refuted it: two numbers can have one place, when the client's keys include one that the block doesn't ask for (`two-numbers`). So "each place once" was false for it. The bits of the row and the choices are compared first, and names only if all bits agree.

**The references are in the text.** CA33T hands its list of places over beside the text. Here a process that has only the text knows what each number got. Rejected: the list beside the text, where nothing would check it.

**A wrong reference refuses the whole text,** as a wrong count does. Rejected: to take it for a miss, which would turn a damaged text into an answer.

**What is done with a state is a parameter of the reader.** So it is done once for all numbers that share the place, and one theorem covers first rows, suffixes and anything else. Rejected: a theorem for each kind of observation.

**A list for the search and for the lookup.** Both take steps in proportion to numbers times places. A balanced tree would need an order on places and its proofs. The counts and times in the report say where it would begin to matter.

**`encode` and `decode` are opaque.** With them transparent, Agda writes and reads texts with variables inside the proofs and needs more than 5 GB. A pair instead of a record for the whole text is there for the same reason.

## Left open

An index in place of the two lists, for thousands of different places.
