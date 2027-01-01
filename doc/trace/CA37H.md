# Step CA37H: delayed regional work under control (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37H (PR 1637), and Tim's request of 31 December, 20:19 UTC. Starting commit `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. Report `doc/reports/REPORT-CA37H.md`. New files only, under `agda/clients/CA37H/`, `agda/test/refused/CA37H/` and `agda/ca37h/`, with their lines in `agda/caf3/inventory/CA37H.tsv`. CA36S, CA36H, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| On CA36S's `Joining`: a strict update, periodic forcing and the lazy route | `Pacing`, with a `Pace` and an `Amount` | `recorded.txt`, letters `l s f` |
| Agreement at every requested observation | `views` | `same-views`, `same-client`, for any lawful `force`; `paced-agrees`, `paced-around` for CA27F's blocks |
| Also after a split | | `each-solve`, `in-between`; looks after a cut in `recorded.txt` |
| No additional solves | | `same-client` covers the paid questions and the credit left; both compared in `recorded.txt` |
| Observations fixed in the benchmarks | `Case.places` depends on the request only | `recorded.txt`: all ways print the same line |
| End only, every solve, geometric intervals, matched demand | `at_the_end`, `after_each`, `growing` | `recorded.txt`, `times.txt` |
| Heap trials apart from time trials | `run.py heap` | `heap.txt` |
| Strict only in executable support | `force` is a parameter of the core. `Program` gives `primForce` and its law | `gate.py inventory`; refused `DropsWork` |
| Slow closed proofs in a leaf module | `Controls` | A changed number in a copy is refused |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37H/{Paced,Right,Controls}` | Verified core | None |
| `clients/CA37H/Program` | Executable support | `Agda.Builtin.Strict`; characters and strings, imported |
| `ca37h/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA37H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Forcing is a parameter with a law.** `force x f ≡ f x` is all that the theorems use, so they hold for `primForce` by `primForceLemma` and for plain application. Rejected: a second client in executable support. Then what is proved and what runs would be two programs.

**Two amounts.** `full` works out all limits after each turn. `shape` only settles who is in which part, and leaves the limits of a part waiting. The brief asks for a strict update. `shape` is added, since a caller who doesn't look needs no limits, and what makes the backlog grow are the states behind each solve.

**The turn comes after a number of solves,** counted over all parts of the credit. Rejected: a turn at each part of the credit, which is what a look does already.

**CA36H's test isn't carried on between looks.** It keeps no old state between looks, and going on more often would read more. It is brought up to date where the caller looks.

**Finished work leaves a `Bool` behind.** The first version used a data type with one constructor. Agda's compiler erases every function into such a type, so the program did none of the work ahead of a look. All proofs and all comparisons still passed, since the answers don't depend on it. The counts showed it. `run.py` now fails unless `parts-done` and `tallied` are entered where they should be.

**All limits after each of more than 1,000 solves aren't counted,** and are timed in one run each, because they take minutes.

**The looks are the same for all ways.** Rejected: to call a turn a look and print it.

## Left open

Independent queues for the regions (CA37S).
