# Step CA38N: decoding measured, and its largest cost replaced (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38N (PR 1701), and Tim's request of 1 January 2027, 19:07 UTC. Starting commit `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. Report `doc/reports/REPORT-CA38N.md`. New files only, under `agda/clients/CA38N/`, `agda/test/refused/CA38N/` and `agda/ca38n/`, with their lines in `agda/caf3/inventory/CA38N.tsv`. CA22B's text, CA32I's codecs, CA34T's format and decoder, CA37N's readers, shared modules, the generator, `check.sh`, CI and the pin are unchanged. Version 3 stays private.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Profile the whole reader by stage, with matched forcing | `Stages`, `run.py`: each stage forces all that it made with one pass, and again with two | `times.txt` |
| Pick the largest decoder cost and replace it privately | The value's numbers aren't made again and written. `well-spelled` looks at the text, and `header-front` at the header's numbers | `Exact.header-tells`; `times.txt`, `recorded.txt` |
| The same decoded result | `decode-shared` | `Any.same-decoder` for each codec with a test that tells, `same-shared` |
| The same diagnostic priority | `seen-faster`, `strictly-faster`: what follows the decoder is as it was | `same-seen`, `same-strictly`, `as-seen`, `as-strict`; `first-of-all`; refused `NoPlaceFirst` |
| Noncanonical tables, malformed headers, oversized numbers, late misses | `spoiled`, `changes`, `others` in `run.py` | `recorded.txt`; `too-large`, `larger-size`, `late`; refused `SizeTooLarge`, `NeedlessZero` |
| End-to-end time and allocation across sizes, repeated references and invalid inputs | `loads`, `runs` in `run.py` | `times.txt`, `raw.csv` |
| Version 3 stays private | New files only | The inventory gate |
| Slow closed proofs in a leaf module | `Controls` | A changed number in a copy is refused |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA38N/{Spelled,Decoder,Exact,Quick,Right,Controls}` | Verified core | None |
| `clients/CA38N/{Program,Stages}` | Executable support, without `Agda.Builtin.Strict` | Characters and strings in `Program`, imported |
| `ca38n/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA38N/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**One pass over the symbols says if the text is spelled as the writer spells.** Rejected: to write each number lazily and compare as it goes, since the divisions stay.

**Only the header's numbers are made again and compared.** The spelling alone isn't enough: CA32I's codec reads a plan with too large a size in front. But numbers, bits, lists, pairs, places and references are read only from the numbers that are written for them (`Exact`). So the part with the plan is the only one that needs a test. Rejected:

- to make all numbers of the value again. This was the first version. It was proved, compared and timed in seven rounds, and it was no faster than CA34T's decoder (report, section 2).
- to compare only the size with the plan's. It is right, but it needs a proof that goes into how CA32I reads a position of a row, which that module keeps to itself.
- to make the codec for plans exact. That changes a shared format's reader.

**The equality of the two decoders follows from two facts that each of them has,** and not from a comparison of their steps: what is written is read, and only what is written is read (`one-reader`). So it holds for any codec.

**What follows the decoder isn't touched.** So the order of the refusals is kept by an equation, and not by a new proof about the order.

## Left open

Nothing for this brief.
