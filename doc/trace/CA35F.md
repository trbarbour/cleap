# Step CA35F: the fourth intersection from a solved triple (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35F (PR 1507), and Tim's request of 30 December, 04:17 UTC. Base `7e6261fac493e606c37f0c6597398a549b8a5fa4`. Report `doc/reports/REPORT-CA35F.md`. New files only, under `agda/clients/CA35F/`, `agda/test/refused/CA35F/` and `agda/ca35f/`, with their lines in `agda/caf3/inventory/CA35F.tsv`. CA33E, CA27F, CA24K, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Reuse the solved conditions of a triple | `Solved.solve-block`, with CA13H's store and CA24K's walk through the names | `kept-of-three` |
| Restrict the fourth block's visible constraints to it | `Solved.restricted`, `Right.restricted-shows` | `fits`, `other-bit`; `run.py` |
| Equal positions | `Solved.link`, `Right.solve-right` | `one-name`, `repeated-positions` |
| Flipped positions | The same | `kept-of-three`, `conflicting`; refused `TurnedIsNotEqual` |
| Fixed positions | The same | `kept-of-three`, `other-bit` |
| Hidden names | `Solved.if-shown` drops them, `Right.forms-free` | `two-free`, `by-hidden`; refused `HiddenAreDropped` |
| The count equals a fresh join of all four, without a restriction | `Right.fourth-right`; for the union `Union.reusing-right`, `union-right` | `planes`, `even`, `odd`; refused `OtherBlock`; `run.py` |
| Total work against CA33E's way out, with all preparation | `Fourth.reusing`, `Program`, ways `e`, `a`, `r`, `l`, `h`, `w` | `run.py`, counts and times |
| Conflicting signs, repeated positions | | `conflicting`, `repeated-positions` |
| A zero triple | `solve-block` gives `nothing` | `empty-triple`; `run.py` |
| A case where reusing the largest input is wasteful | `Fourth.Use`, `among`, `work` | `the-lightest`, `the-shortest`; `run.py`, chains in the last block only, and the last block fixes 60 bits |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35F/{Solved,Right,Fourth,Union,Controls}` | Verified core | None |
| `clients/CA35F/Program` | Executable support | Char, String |
| `ca35f/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA35F/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**What is kept is a form for each position,** a bit or a free bit, turned round or not. It has no trace of the names of the three blocks. Rejected: to keep the solved store itself. Its hidden names would stay in each later join.

**The restricted block is again a block of CA27F,** with the free bits as its positions. So its count needs no new counting theorem, and it could be joined again. Rejected: a solver of its own for the fourth block.

**The number of the triple comes from the same solve,** as a power of two of its free bits. So the interval costs no extra solve. Rejected: to count the triple and then to solve it again for keeping.

**The theorem for the union is first proved for any `Shows` relation,** and then used for blocks. Stated for blocks directly it took more than two minutes to check.
