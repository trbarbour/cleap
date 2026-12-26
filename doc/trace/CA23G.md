# Step CA23G: one solution of a block after the other (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23G (PR 813). Starting commit `ebae456899639f7dd39a180768dd92b1036548c9`. Report `doc/reports/REPORT-CA23G.md`. New files only, under `agda/clients/CA23G/`, `agda/test/refused/CA23G/` and `agda/ca23g/`, with their lines in `agda/caf3/inventory/CA23G.tsv`. CA13H, CA15A, CA19B, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private demand-driven reader for CA19B's blocks | `Cursor.first-in`, `next-in`; `Reader.seek`, `after`, `read`. Its state is one valuation | `Right`; the runner counts what is made |
| No construction of all solutions before the first | The same | `ca23g/recorded.txt`: one valuation for one answer. The landed solver does the same when compiled |
| Ordered equivalence with repeated keys, earlier decisions and contradictions | For every plan, fuel and decisions | `Right.read-search`, `read-store`, `read-on`; closed cases `repeated`, `before`, `late`, `sevens-read` |
| The full price before satisfiability | `Reader.paying` comes before `opened`; `ends` needs no solver | `Right.ends-right`; `Controls.unpaid`; refused `SolverFirst`; the runner finds no step of the solver for an unpaid block or for a status |
| The cost of a negative result | `Cost.solver-dives` | `Cost.solver-few`, `refuted`; the runner compares with GHC's count |
| Zero, one and all answers, a wide block, a late solution, none | `run.py` | `recorded.txt`, `measured.txt` |
| Detect reversal | `Controls.last-in`; way `b` | Refused `Reversed`; the runner demands that the grid tells it |
| Detect an eager conversion behind a list projection | `Controls.twice-turned`; way `e` | `nobody-sees`: no proof can tell. The runner demands that every row is made |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA23G/{Cursor,Reader,Right,Cost,Controls}` | Verified core | None |
| `clients/CA23G/Program` | Executable support | `Char`, `String` for requests |
| `ca23g/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA23G/*` | Refused | None |

## Decisions, and what was rejected

**The state is a valuation, and no rest of a list.** A lazy list would do in the compiled program, as the counts show. But then the claim rests on how GHC evaluates. The cursor makes one row for one step under any order of evaluation.

**No backtracking.** CA13H's store defines each unknown by older ones, so every choice of the open unknowns is a solution. A reader that tries rows and tests them was rejected: a late solution would cost all rows before it.

**Whole plans, and not only one block.** CA19B's outcome joins the blocks, and its compiled join prices all of them before the first answer. The reader prices a block when it gets there.

**The status is a request of its own.** It needs every price. If it came with the first answer, all blocks would be priced again.

**`Gives` is a relation between a reader and a list, by recursion on the list.** It says that the reader ends, so no fuel for reading is needed, and it serves the cursor and the whole plan.

## Left open

Adoption by a caller of CA19B. A saved place for the reader in another session.
